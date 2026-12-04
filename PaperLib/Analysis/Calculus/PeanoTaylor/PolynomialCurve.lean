module

public import PaperLib.Analysis.Calculus.PeanoTaylor.Basic
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Polynomial Curve Multinomial Expansions and Sharpness Witnesses

Multinomial expansion of symmetric multilinear maps and Peano Taylor series along polynomial
curves `t ↦ x + ∑ j : Fin N, t ^ (j + 1) • h j`, explicit low-order coefficient formulas,
and private sharpness and non-vacuity witnesses on `ℝ`.

## Main declarations

* `PaperLib.PeanoTaylor.repeatDir`, `PaperLib.PeanoTaylor.repeatDir_def`,
  `PaperLib.PeanoTaylor.repeatDir_comp_perm_of_counts`,
  `PaperLib.PeanoTaylor.ContinuousMultilinearMap.apply_comp_eq_repeatDir`.
* `PaperLib.PeanoTaylor.weightedMultiIndices`,
  `PaperLib.PeanoTaylor.mem_weightedMultiIndices_iff`,
  `PaperLib.PeanoTaylor.weightedMultiIndices_zero`,
  `PaperLib.PeanoTaylor.multiIndexDerivTerm`,
  `PaperLib.PeanoTaylor.multiIndexDerivTerm_def`,
  `PaperLib.PeanoTaylor.polynomialTaylorCoeff`,
  `PaperLib.PeanoTaylor.polynomialTaylorCoeff_def`,
  `PaperLib.PeanoTaylor.polynomialTaylorCoeff_zero`.
* `PaperLib.PeanoTaylor.multilinear_sum_smul_eq`,
  `PaperLib.PeanoTaylor.iteratedFDeriv_sum_smul_eq`,
  `PaperLib.PeanoTaylor.polynomialTaylorCoeff_le_eq`,
  `PaperLib.PeanoTaylor.polynomialTaylorCoeff_one_one`,
  `PaperLib.PeanoTaylor.polynomialTaylorCoeff_one_two`,
  `PaperLib.PeanoTaylor.polynomialTaylorCoeff_two_one`,
  `PaperLib.PeanoTaylor.polynomialTaylorCoeff_two_two`,
  `PaperLib.PeanoTaylor.polynomialTaylorCoeff_two_three`,
  `PaperLib.PeanoTaylor.IteratedDifferentiableAt.taylorSum_polynomial_curve`.

## References

* J. Dieudonné, *Foundations of Modern Analysis*, Elsevier, 1969,
  `doi:10.1016/s0079-8169(08)x6009-x`.
* L. M. Graves, *Riemann integration and Taylor's theorem in general analysis*,
  Trans. Amer. Math. Soc. **29** (1927), no. 1, 163–177,
  `doi:10.1090/s0002-9947-1927-1501382-x`.
* H. W. Oliver, *The exact Peano derivative*,
  Trans. Amer. Math. Soc. **76** (1954), no. 3, 444–456,
  `doi:10.1090/s0002-9947-1954-0062207-1`.
-/

public section

namespace PaperLib.PeanoTaylor

noncomputable section

open Asymptotics Filter Set Topology
open scoped ContDiff Nat

/-! ### 1. Repeated-direction tuples and multinomial fiber counts -/

section RepeatDirAndFiberCounts

private lemma list_count_flatten {α : Type*} [BEq α] (L : List (List α)) (a : α) :
    L.flatten.count a = (L.map (List.count a)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [List.count_append, ih]

private lemma card_fiber_maps_eq_multinomial {A : Type*} [Fintype A] [DecidableEq A]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι) (α : ι → ℕ)
    (hsum : s.sum α = Fintype.card A) :
    (Finset.univ.filter (fun u : A → ι ↦
      (∀ r : A, u r ∈ s) ∧
        ∀ i ∈ s, (Finset.univ.filter (fun r : A ↦ u r = i)).card = α i)).card =
      Nat.multinomial s α := by
  classical
  induction s using Finset.cons_induction generalizing A with
  | empty =>
    rw [Finset.sum_empty] at hsum
    have hempty : IsEmpty A := Fintype.card_eq_zero_iff.mp hsum.symm
    have huniq : (Finset.univ : Finset (A → ι)).filter (fun u : A → ι ↦
        (∀ r : A, u r ∈ (∅ : Finset ι)) ∧
          ∀ i ∈ (∅ : Finset ι), (Finset.univ.filter (fun r : A ↦ u r = i)).card = α i) =
        Finset.univ := by
      ext u
      simp [IsEmpty.forall_iff]
    rw [huniq, Finset.card_univ, Fintype.card_unique, Nat.multinomial_empty]
  | @cons a s ha ih =>
    let T : Finset (A → ι) := Finset.univ.filter (fun u : A → ι ↦
      (∀ r : A, u r ∈ Finset.cons a s ha) ∧
        ∀ i ∈ Finset.cons a s ha, (Finset.univ.filter (fun r : A ↦ u r = i)).card = α i)
    let P := (Finset.univ : Finset A).powersetCard (α a)
    let g : (A → ι) → Finset A := fun u ↦ Finset.univ.filter (fun r : A ↦ u r = a)
    have hmap : ∀ u ∈ T, g u ∈ P := fun u hu ↦ by
      rw [Finset.mem_filter] at hu
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        hu.2.2 a (Finset.mem_cons_self a s)⟩
    have hcard_sum := Finset.card_eq_sum_card_fiberwise (f := g) (s := T) (t := P) hmap
    have hfib : ∀ S ∈ P, (T.filter (fun u ↦ g u = S)).card = Nat.multinomial s α := by
      intro S hS
      obtain ⟨_, hScard⟩ := Finset.mem_powersetCard.mp hS
      let B := {r : A // r ∉ S}
      have hBcard : s.sum α = Fintype.card B := by
        rw [Finset.sum_cons] at hsum
        have hSc : Fintype.card B = Fintype.card A - S.card := by
          simp [B, Fintype.card_subtype_compl]
        rw [hScard] at hSc
        rw [hSc, ← hsum, Nat.add_sub_cancel_left]
      let T' : Finset (B → ι) := Finset.univ.filter (fun v : B → ι ↦
        (∀ r : B, v r ∈ s) ∧ ∀ i ∈ s, (Finset.univ.filter (fun r : B ↦ v r = i)).card = α i)
      rw [← ih hBcard]
      refine Finset.card_bij (s := T.filter (fun u ↦ g u = S)) (t := T')
        (fun u _ r ↦ u r.1)
        (fun u hu ↦ ?_)
        (fun u₁ hu₁ u₂ hu₂ huv ↦ ?_)
        (fun v hv ↦ ?_)
      · rw [Finset.mem_filter] at hu
        obtain ⟨huT, hgu⟩ := hu
        rw [Finset.mem_filter] at huT
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r ↦ ?_, fun i hi ↦ ?_⟩
        · rcases Finset.mem_cons.mp (huT.2.1 r.1) with hEq | hmem
          · exfalso
            have hmemS : r.1 ∈ g u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩
            rw [hgu] at hmemS
            exact r.2 hmemS
          · exact hmem
        · rw [← huT.2.2 i (Finset.mem_cons_of_mem hi)]
          refine Finset.card_bij (fun r _ ↦ r.1)
            (fun r hr ↦ by simp_all [Finset.mem_filter])
            (fun _ _ _ _ h ↦ Subtype.ext h)
            fun r hr ↦ ?_
          rw [Finset.mem_filter] at hr
          have hne : r ∉ S := fun hrS ↦ by
            rw [← hgu] at hrS
            exact ha ((Finset.mem_filter.mp hrS).2 ▸ hr.2 ▸ hi)
          exact ⟨⟨r, hne⟩, by simp [hr.2], rfl⟩
      · funext r
        by_cases hrS : r ∈ S
        · have hg1 : g u₁ = S := (Finset.mem_filter.mp hu₁).2
          have hg2 : g u₂ = S := (Finset.mem_filter.mp hu₂).2
          have hr1 := hrS
          have hr2 := hrS
          rw [← hg1] at hr1
          rw [← hg2] at hr2
          exact (Finset.mem_filter.mp hr1).2.trans (Finset.mem_filter.mp hr2).2.symm
        · exact congrFun huv ⟨r, hrS⟩
      · rw [Finset.mem_filter] at hv
        refine ⟨fun r ↦ if hr : r ∈ S then a else v ⟨r, hr⟩, ?_, ?_⟩
        · rw [Finset.mem_filter]
          have hg_eq : g (fun r ↦ if hr : r ∈ S then a else v ⟨r, hr⟩) = S := by
            ext r
            simp only [g, Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs with hr
            · simp [hr]
            · refine ⟨fun hva ↦ absurd (hva ▸ hv.2.1 ⟨r, hr⟩) ha, fun h ↦ (hr h).elim⟩
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r ↦ ?_, fun i hi ↦ ?_⟩, hg_eq⟩
          · dsimp only
            split_ifs with hr
            · exact Finset.mem_cons_self a s
            · exact Finset.mem_cons_of_mem (hv.2.1 ⟨r, hr⟩)
          · rcases Finset.mem_cons.mp hi with rfl | his
            · change (g (fun r ↦ if hr : r ∈ S then i else v ⟨r, hr⟩)).card = α i
              rw [hg_eq, hScard]
            · rw [← hv.2.2 i his]
              refine Finset.card_bij (fun r hr ↦ ⟨r, fun hrS ↦ by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrS, ↓reduceDIte] at hr
                  exact ha (hr ▸ his)⟩)
                (fun r hr ↦ by
                  have hrS : r ∉ S := fun hrS ↦ by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrS, ↓reduceDIte]
                      at hr
                    exact ha (hr ▸ his)
                  simpa only [Finset.mem_filter, Finset.mem_univ, hrS, ↓reduceDIte,
                    true_and] using hr)
                (fun r₁ _ r₂ _ h ↦ congrArg Subtype.val h)
                fun r hr ↦ ⟨r.1, by
                  simpa only [Finset.mem_filter, Finset.mem_univ, r.2, ↓reduceDIte,
                    Subtype.coe_eta, true_and] using hr, rfl⟩
        · ext r
          simp [r.2]
    rw [hcard_sum, Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, smul_eq_mul, Nat.multinomial_cons ha, ← hsum, Finset.sum_cons]

/-- Repeated-direction tuple placing `α j` consecutive copies of `h j` for `j : Fin N`. -/
def repeatDir {E : Type*} {N : ℕ} (α : Fin N → ℕ) (h : Fin N → E) :
    Fin (∑ j : Fin N, α j) → E :=
  let l : List E := (List.ofFn fun j : Fin N ↦ List.replicate (α j) (h j)).flatten
  have hl : l.length = ∑ j : Fin N, α j := by
    simp [l, List.length_flatten, List.map_ofFn, Function.comp_def, Fin.sum_ofFn]
  fun i ↦ l[i.val]'(hl.symm ▸ i.isLt)

/-- Definitional characterization of `repeatDir`. -/
theorem repeatDir_def {E : Type*} {N : ℕ} (α : Fin N → ℕ) (h : Fin N → E)
    (i : Fin (∑ j : Fin N, α j)) :
    repeatDir α h i =
      ((List.ofFn fun j : Fin N ↦ List.replicate (α j) (h j)).flatten)[i.val]'(by
        simp [List.length_flatten, List.map_ofFn, Function.comp_def, Fin.sum_ofFn]) := by rfl

private lemma repeatDir_eq_comp_id {E : Type*} {N : ℕ} (α : Fin N → ℕ) (h : Fin N → E) :
    repeatDir α h = h ∘ repeatDir α (fun j : Fin N ↦ j) := by
  ext i
  have hmap : (List.ofFn fun j : Fin N ↦ List.replicate (α j) (h j)).flatten =
      List.map h (List.ofFn fun j : Fin N ↦ List.replicate (α j) j).flatten := by
    simp [List.map_flatten, List.map_ofFn, Function.comp_def]
  simp only [repeatDir_def, Function.comp_apply]
  simp_rw [hmap]
  rw [List.getElem_map]

private lemma repeatDir_id_fiber_card {N : ℕ} (α : Fin N → ℕ) (k : Fin N) :
    (Finset.univ.filter (fun r : Fin (∑ j : Fin N, α j) ↦
      repeatDir α (fun j : Fin N ↦ j) r = k)).card = α k := by
  have hl : ((List.ofFn fun j : Fin N ↦ List.replicate (α j) j).flatten).length =
      ∑ j : Fin N, α j := by
    simp [List.length_flatten, List.map_ofFn, Function.comp_def, Fin.sum_ofFn]
  have hof : List.ofFn (repeatDir α (fun j : Fin N ↦ j)) =
      (List.ofFn fun j : Fin N ↦ List.replicate (α j) j).flatten := by
    refine List.ext_getElem (by simp [hl]) fun i hi1 hi2 ↦ ?_
    simp [repeatDir_def]
  have hc := List.count_ofFn (repeatDir α (fun j : Fin N ↦ j)) k
  rw [hof] at hc
  rw [← hc]
  simp only [list_count_flatten, List.map_ofFn, Function.comp_def, Fin.sum_ofFn]
  simp [List.count_replicate]

/-- Any index tuple `u : Fin m → Fin N` with fiber counts `α` differs from `repeatDir α h` by a
permutation of `Fin m`. -/
theorem repeatDir_comp_perm_of_counts {E : Type*} {m N : ℕ} {u : Fin m → Fin N} {α : Fin N → ℕ}
    (hα : ∀ j : Fin N, (Finset.univ.filter (fun r : Fin m ↦ u r = j)).card = α j)
    (hm : ∑ j : Fin N, α j = m) :
    ∃ σ : Equiv.Perm (Fin m), ∀ h : Fin N → E,
      h ∘ u = (repeatDir α h ∘ Fin.cast hm.symm) ∘ σ := by
  let v : Fin m → Fin N := repeatDir α (fun j : Fin N ↦ j) ∘ Fin.cast hm.symm
  have hv_count : ∀ j : Fin N, (Finset.univ.filter (fun r : Fin m ↦ v r = j)).card = α j := by
    intro j
    rw [← repeatDir_id_fiber_card α j]
    refine Finset.card_bij (fun r _ ↦ Fin.cast hm.symm r)
      (fun r hr ↦ by simpa [v] using hr)
      (fun a _ b _ hab ↦ Fin.cast_injective _ hab)
      fun s hs ↦ ⟨Fin.cast hm s, by simpa [v] using hs, by simp⟩
  have hfib : ∀ j : Fin N, Fintype.card {r : Fin m // u r = j} =
      Fintype.card {r : Fin m // v r = j} := fun j ↦ by
    simp only [Fintype.card_subtype]
    exact (hα j).trans (hv_count j).symm
  let e : ∀ j : Fin N, {r : Fin m // u r = j} ≃ {r : Fin m // v r = j} :=
    fun j ↦ Fintype.equivOfCardEq (hfib j)
  let σ : Equiv.Perm (Fin m) :=
    (Equiv.sigmaFiberEquiv u).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv v))
  refine ⟨σ, fun h ↦ funext fun r ↦ ?_⟩
  have hvu : v (σ r) = u r := (e (u r) ⟨r, rfl⟩).2
  change h (u r) = repeatDir α h (Fin.cast hm.symm (σ r))
  rw [repeatDir_eq_comp_id, Function.comp_apply, ← hvu]
  rfl

end RepeatDirAndFiberCounts

/-! ### 2. Multinomial expansion along polynomial curves -/

section PolynomialCurve

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Evaluating a symmetric continuous multilinear map on `h ∘ u` depends only on the fiber counts
`α` of `u`. -/
theorem ContinuousMultilinearMap.apply_comp_eq_repeatDir {m N : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F)
    (hsym : ∀ (σ : Equiv.Perm (Fin m)) (v : Fin m → E), L (v ∘ σ) = L v)
    {u : Fin m → Fin N} {α : Fin N → ℕ}
    (hα : ∀ j : Fin N, (Finset.univ.filter (fun r : Fin m ↦ u r = j)).card = α j)
    (hm : ∑ j : Fin N, α j = m) (h : Fin N → E) :
    L (h ∘ u) = L (repeatDir α h ∘ Fin.cast hm.symm) := by
  obtain ⟨σ, hσ⟩ := repeatDir_comp_perm_of_counts hα hm
  rw [hσ h, hsym σ _]

/-- Symmetric multilinear multinomial expansion over `Finset.piAntidiag` and `Nat.multinomial`. -/
theorem multilinear_sum_smul_eq {m N : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F)
    (hsym : ∀ (σ : Equiv.Perm (Fin m)) (v : Fin m → E), L (v ∘ σ) = L v)
    (c : Fin N → ℝ) (h : Fin N → E) :
    L (fun _ ↦ ∑ j : Fin N, c j • h j) =
      ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin N)) m,
        if hα : ∑ j : Fin N, α j = m then
          ((Nat.multinomial Finset.univ α : ℝ) * ∏ j : Fin N, c j ^ α j) •
            L (repeatDir α h ∘ Fin.cast hα.symm)
        else 0 := by
  have hexp : L (fun _ ↦ ∑ j : Fin N, c j • h j) =
      ∑ u : Fin m → Fin N, (∏ r : Fin m, c (u r)) • L (h ∘ u) := by
    change L.toMultilinearMap (fun _ ↦ ∑ j ∈ (Finset.univ : Finset (Fin N)), c j • h j) = _
    rw [L.toMultilinearMap.map_sum_finset, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    change L (fun r : Fin m ↦ c (u r) • (h ∘ u) r) = _
    rw [L.map_smul_univ (fun r : Fin m ↦ c (u r)) (h ∘ u)]
  let counts : (Fin m → Fin N) → Fin N → ℕ :=
    fun u j ↦ (Finset.univ.filter (fun r : Fin m ↦ u r = j)).card
  have hmaps : ∀ u ∈ (Finset.univ : Finset (Fin m → Fin N)),
      counts u ∈ Finset.piAntidiag (Finset.univ : Finset (Fin N)) m := by
    intro u _
    rw [Finset.mem_piAntidiag]
    refine ⟨?_, fun j _ ↦ Finset.mem_univ j⟩
    have hc := Finset.card_eq_sum_card_fiberwise (f := u) (s := Finset.univ)
      (t := Finset.univ) fun r _ ↦ Finset.mem_univ (u r)
    simpa [counts, Finset.card_univ, Fintype.card_fin] using hc.symm
  rw [hexp, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.piAntidiag (Finset.univ : Finset (Fin N)) m) (g := counts) hmaps]
  refine Finset.sum_congr rfl fun α hαmem ↦ ?_
  have hα : ∑ j : Fin N, α j = m := (Finset.mem_piAntidiag.mp hαmem).1
  rw [show (if hα' : ∑ j : Fin N, α j = m then
      ((Nat.multinomial Finset.univ α : ℝ) * ∏ j : Fin N, c j ^ α j) •
        L (repeatDir α h ∘ Fin.cast hα'.symm) else 0) =
      ((Nat.multinomial Finset.univ α : ℝ) * ∏ j : Fin N, c j ^ α j) •
        L (repeatDir α h ∘ Fin.cast hα.symm) from by split_ifs; rfl]
  have hterm : ∀ u ∈ Finset.univ.filter (fun u : Fin m → Fin N ↦ counts u = α),
      (∏ r : Fin m, c (u r)) • L (h ∘ u) =
        (∏ j : Fin N, c j ^ α j) • L (repeatDir α h ∘ Fin.cast hα.symm) := by
    intro u hu
    have hcount : ∀ j : Fin N, (Finset.univ.filter (fun r : Fin m ↦ u r = j)).card = α j :=
      fun j ↦ congrFun (Finset.mem_filter.mp hu).2 j
    have hprod : ∏ r : Fin m, c (u r) = ∏ j : Fin N, c j ^ α j := by
      rw [← Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin m)))
        (t := (Finset.univ : Finset (Fin N))) (g := u) (fun r _ ↦ Finset.mem_univ (u r))]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Finset.prod_congr rfl (fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]),
        Finset.prod_const, hcount j]
    rw [hprod, ContinuousMultilinearMap.apply_comp_eq_repeatDir L hsym hcount hα h]
  have hcard : (Finset.univ.filter (fun u : Fin m → Fin N ↦ counts u = α)).card =
      Nat.multinomial Finset.univ α := by
    have hsum' : (Finset.univ : Finset (Fin N)).sum α = Fintype.card (Fin m) := by
      simpa [Fintype.card_fin] using hα
    rw [← card_fiber_maps_eq_multinomial (A := Fin m) Finset.univ α hsum']
    congr 1
    ext u
    simp [funext_iff, counts]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

/-- Finset of multi-indices `α : Fin N → ℕ` of weighted degree `∑ j, (j + 1) * α j = s`. -/
def weightedMultiIndices (N s : ℕ) : Finset (Fin N → ℕ) :=
  (Fintype.piFinset (fun _ : Fin N ↦ Finset.range (s + 1))).filter
    (fun α ↦ ∑ j : Fin N, (j.val + 1) * α j = s)

/-- Membership characterization for `weightedMultiIndices`. -/
@[simp, grind =]
theorem mem_weightedMultiIndices_iff {N s : ℕ} {α : Fin N → ℕ} :
    α ∈ weightedMultiIndices N s ↔ ∑ j : Fin N, (j.val + 1) * α j = s := by
  simp only [weightedMultiIndices, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_range, and_iff_right_iff_imp]
  intro hsum j
  have hle : α j ≤ ∑ i : Fin N, (i.val + 1) * α i :=
    (Nat.le_mul_of_pos_left (α j) (Nat.succ_pos j.val)).trans
      (Finset.single_le_sum (f := fun i : Fin N ↦ (i.val + 1) * α i)
        (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ j))
  omega

/-- At weighted degree `0`, `weightedMultiIndices N 0` is the singleton `{0}`. -/
@[simp]
theorem weightedMultiIndices_zero (N : ℕ) : weightedMultiIndices N 0 = {0} := by
  ext α
  rw [mem_weightedMultiIndices_iff, Finset.mem_singleton, Finset.sum_eq_zero_iff]
  simp [funext_iff]

/-- Single multi-index derivative term `((∏ j, (α j)!)⁻¹) • D^{∑ α} f(x)(repeatDir α h)`. -/
noncomputable def multiIndexDerivTerm (f : E → F) (x : E) {N : ℕ} (h : Fin N → E)
    (α : Fin N → ℕ) : F :=
  ((∏ j : Fin N, ((α j)! : ℝ))⁻¹) •
    iteratedFDeriv ℝ (∑ j : Fin N, α j) f x (repeatDir α h)

/-- Definitional unfolding of `multiIndexDerivTerm`. -/
theorem multiIndexDerivTerm_def (f : E → F) (x : E) {N : ℕ} (h : Fin N → E) (α : Fin N → ℕ) :
    multiIndexDerivTerm f x h α =
      ((∏ j : Fin N, ((α j)! : ℝ))⁻¹) •
        iteratedFDeriv ℝ (∑ j : Fin N, α j) f x (repeatDir α h) := by rfl

/-- The `s`-th Taylor coefficient of `t ↦ f (x + ∑ j, t ^ (j + 1) • h j)` at `t = 0`. -/
noncomputable def polynomialTaylorCoeff (f : E → F) (x : E) {N : ℕ} (h : Fin N → E)
    (s : ℕ) : F :=
  ∑ α ∈ weightedMultiIndices N s, multiIndexDerivTerm f x h α

/-- Definitional unfolding of `polynomialTaylorCoeff`. -/
theorem polynomialTaylorCoeff_def (f : E → F) (x : E) {N : ℕ} (h : Fin N → E) (s : ℕ) :
    polynomialTaylorCoeff f x h s =
      ∑ α ∈ weightedMultiIndices N s, multiIndexDerivTerm f x h α := by rfl

private lemma iteratedFDeriv_cast {n₁ n₂ : ℕ} (hn : n₁ = n₂) (f : E → F) (x : E)
    (v : Fin n₁ → E) :
    iteratedFDeriv ℝ n₁ f x v = iteratedFDeriv ℝ n₂ f x (v ∘ Fin.cast hn.symm) := by
  subst hn
  rfl

/-- Zeroth Taylor coefficient along any polynomial curve equals `f x`. -/
@[simp, grind =]
theorem polynomialTaylorCoeff_zero (f : E → F) (x : E) {N : ℕ} (h : Fin N → E) :
    polynomialTaylorCoeff f x h 0 = f x := by
  rw [polynomialTaylorCoeff_def, weightedMultiIndices_zero, Finset.sum_singleton,
    multiIndexDerivTerm_def]
  have h0 : ∑ j : Fin N, (0 : Fin N → ℕ) j = 0 := by simp
  rw [iteratedFDeriv_cast h0]
  simp

/-- Multinomial expansion of `(m ! : ℝ)⁻¹ • iteratedFDeriv ℝ m f x (fun _ ↦ ∑ j, c j • h j)`
in terms of `multiIndexDerivTerm`. -/
theorem iteratedFDeriv_sum_smul_eq {k m N : ℕ} (hmk : m ≤ k) {f : E → F} {x : E}
    (hf : IteratedDifferentiableAt k f x) (c : Fin N → ℝ) (h : Fin N → E) :
    (m ! : ℝ)⁻¹ • iteratedFDeriv ℝ m f x (fun _ ↦ ∑ j : Fin N, c j • h j) =
      ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin N)) m,
        (∏ j : Fin N, c j ^ α j) • multiIndexDerivTerm f x h α := by
  rw [multilinear_sum_smul_eq (iteratedFDeriv ℝ m f x) (hf.iteratedFDeriv_perm_eq hmk) c h,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun α hαmem ↦ ?_
  have hα : ∑ j : Fin N, α j = m := (Finset.mem_piAntidiag.mp hαmem).1
  rw [show (if hα' : ∑ j : Fin N, α j = m then
      ((Nat.multinomial Finset.univ α : ℝ) * ∏ j : Fin N, c j ^ α j) •
        iteratedFDeriv ℝ m f x (repeatDir α h ∘ Fin.cast hα'.symm) else 0) =
      ((Nat.multinomial Finset.univ α : ℝ) * ∏ j : Fin N, c j ^ α j) •
        iteratedFDeriv ℝ m f x (repeatDir α h ∘ Fin.cast hα.symm) from by split_ifs; rfl,
    smul_smul, multiIndexDerivTerm_def, smul_smul, iteratedFDeriv_cast hα f x (repeatDir α h)]
  congr 1
  have hspec : (∏ j : Fin N, ((α j)! : ℝ)) * (Nat.multinomial Finset.univ α : ℝ) =
      (m ! : ℝ) := by
    exact_mod_cast (Nat.multinomial_spec Finset.univ α).trans (by rw [hα])
  have hprod_ne : (∏ j : Fin N, ((α j)! : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity
  have hmult_ne : (Nat.multinomial Finset.univ α : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.multinomial_pos Finset.univ α).ne'
  rw [← hspec]
  field_simp [hprod_ne, hmult_ne]

private lemma list_ofFn_split {α : Type*} {s N : ℕ} (hsN : s ≤ N) (g : Fin N → α) :
    List.ofFn g =
      List.ofFn (fun i : Fin s ↦ g (Fin.castLE hsN i)) ++
        List.ofFn (fun i : Fin (N - s) ↦ g ⟨s + i.val, by omega⟩) := by
  refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
  simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn] at *
  split_ifs with his
  · rfl
  · congr 1
    apply Fin.ext
    dsimp
    omega

private lemma repeatDirList_castLE_eq {α' : Type*} {N s : ℕ} (hsN : s ≤ N) (h : Fin N → α')
    {α : Fin N → ℕ} (hzero : ∀ j : Fin N, s ≤ j.val → α j = 0) :
    (List.ofFn fun j : Fin N ↦ List.replicate (α j) (h j)).flatten =
      (List.ofFn fun i : Fin s ↦
        List.replicate (α (Fin.castLE hsN i)) (h (Fin.castLE hsN i))).flatten := by
  rw [list_ofFn_split hsN (fun j : Fin N ↦ List.replicate (α j) (h j)), List.flatten_append]
  have hnil : (List.ofFn fun i : Fin (N - s) ↦
      List.replicate (α ⟨s + i.val, by omega⟩) (h ⟨s + i.val, by omega⟩)).flatten = [] := by
    rw [List.flatten_eq_nil_iff]
    intro l hl
    rw [List.mem_ofFn] at hl
    obtain ⟨i, rfl⟩ := hl
    simp [hzero ⟨s + i.val, by omega⟩ (by simp)]
  rw [hnil, List.append_nil]

/-- For `s ≤ N`, `polynomialTaylorCoeff f x h s` depends only on the prefix `Fin s` of `h`. -/
theorem polynomialTaylorCoeff_le_eq (f : E → F) (x : E) {s N : ℕ} (hsN : s ≤ N) (h : Fin N → E) :
    polynomialTaylorCoeff f x h s =
      polynomialTaylorCoeff f x (fun i : Fin s ↦ h (Fin.castLE hsN i)) s := by
  rw [polynomialTaylorCoeff_def, polynomialTaylorCoeff_def]
  let extIdx : (Fin s → ℕ) → (Fin N → ℕ) :=
    fun β j ↦ if hj : j.val < s then β ⟨j.val, hj⟩ else 0
  refine Finset.sum_bij'
    (fun α _ i ↦ α (Fin.castLE hsN i))
    (fun β _ ↦ extIdx β)
    (fun α hα ↦ ?_)
    (fun β hβ ↦ ?_)
    (fun α hα ↦ ?_)
    (fun β hβ ↦ ?_)
    (fun α hα ↦ ?_)
  · rw [mem_weightedMultiIndices_iff] at hα ⊢
    have hzero : ∀ j : Fin N, s ≤ j.val → α j = 0 := fun j hj ↦ by
      by_contra hne
      have hpos : 0 < α j := Nat.pos_of_ne_zero hne
      have h1 : s + 1 ≤ (j.val + 1) * α j := by nlinarith
      have h2 : (j.val + 1) * α j ≤ ∑ i : Fin N, (i.val + 1) * α i :=
        Finset.single_le_sum (f := fun i : Fin N ↦ (i.val + 1) * α i)
          (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      omega
    have hsplit : ∑ j : Fin N, (j.val + 1) * α j =
        ∑ i : Fin s, (i.val + 1) * α (Fin.castLE hsN i) := by
      rw [← Fin.sum_ofFn, list_ofFn_split hsN, List.sum_append]
      have htail : (List.ofFn fun i : Fin (N - s) ↦
          (s + i.val + 1) * α ⟨s + i.val, by omega⟩).sum = 0 := by
        rw [List.sum_eq_zero_iff]
        intro a ha
        rw [List.mem_ofFn] at ha
        obtain ⟨i, rfl⟩ := ha
        simp [hzero ⟨s + i.val, by omega⟩ (by simp)]
      rw [htail, add_zero, Fin.sum_ofFn]
      rfl
    rw [← hsplit, hα]
  · rw [mem_weightedMultiIndices_iff] at hβ ⊢
    have hsplit : ∑ j : Fin N, (j.val + 1) * extIdx β j =
        ∑ i : Fin s, (i.val + 1) * β i := by
      rw [← Fin.sum_ofFn, list_ofFn_split hsN, List.sum_append]
      have hhead : (List.ofFn fun i : Fin s ↦
          ((Fin.castLE hsN i).val + 1) * extIdx β (Fin.castLE hsN i)).sum =
          ∑ i : Fin s, (i.val + 1) * β i := by
        rw [Fin.sum_ofFn]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [extIdx, i.isLt]
      have htail : (List.ofFn fun i : Fin (N - s) ↦
          (s + i.val + 1) * extIdx β ⟨s + i.val, by omega⟩).sum = 0 := by
        rw [List.sum_eq_zero_iff]
        intro a ha
        rw [List.mem_ofFn] at ha
        obtain ⟨i, rfl⟩ := ha
        simp [extIdx]
      rw [hhead, htail, add_zero]
    rw [hsplit, hβ]
  · ext j
    by_cases hj : j.val < s
    · simp [extIdx, hj]
    · have hαsum := mem_weightedMultiIndices_iff.mp hα
      have hle : (j.val + 1) * α j ≤ s :=
        hαsum ▸ Finset.single_le_sum (f := fun i : Fin N ↦ (i.val + 1) * α i)
          (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      have hjge : s ≤ j.val := Nat.le_of_not_lt hj
      have hα0 : α j = 0 := by nlinarith
      simp [extIdx, hj, hα0]
  · ext i
    simp [extIdx, i.isLt]
  · have hzero : ∀ j : Fin N, s ≤ j.val → α j = 0 := fun j hj ↦ by
      have hle : (j.val + 1) * α j ≤ s :=
        (mem_weightedMultiIndices_iff.mp hα) ▸
          Finset.single_le_sum (f := fun i : Fin N ↦ (i.val + 1) * α i)
            (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      nlinarith
    have hsum_eq : ∑ j : Fin N, α j = ∑ i : Fin s, α (Fin.castLE hsN i) := by
      rw [← Fin.sum_ofFn, list_ofFn_split hsN, List.sum_append]
      have htail : (List.ofFn fun i : Fin (N - s) ↦ α ⟨s + i.val, by omega⟩).sum = 0 := by
        rw [List.sum_eq_zero_iff]
        intro a ha
        rw [List.mem_ofFn] at ha
        obtain ⟨i, rfl⟩ := ha
        exact hzero ⟨s + i.val, by omega⟩ (by simp)
      rw [htail, add_zero, Fin.sum_ofFn]
    have hprod_eq : ∏ j : Fin N, ((α j)! : ℝ) =
        ∏ i : Fin s, ((α (Fin.castLE hsN i))! : ℝ) := by
      rw [← Fin.prod_ofFn, list_ofFn_split hsN (fun j : Fin N ↦ ((α j)! : ℝ)), List.prod_append]
      have htail : (List.ofFn fun i : Fin (N - s) ↦
          ((α ⟨s + i.val, by omega⟩)! : ℝ)).prod = 1 := by
        rw [List.prod_eq_one]
        intro a ha
        rw [List.mem_ofFn] at ha
        obtain ⟨i, rfl⟩ := ha
        simp [hzero ⟨s + i.val, by omega⟩ (by simp)]
      rw [htail, mul_one, Fin.prod_ofFn]
    have hlist := repeatDirList_castLE_eq hsN h hzero
    have hdir : repeatDir α h ∘ Fin.cast hsum_eq.symm =
        repeatDir (fun i : Fin s ↦ α (Fin.castLE hsN i))
          (fun i : Fin s ↦ h (Fin.castLE hsN i)) := by
      ext r
      simp [repeatDir_def, hlist]
    rw [multiIndexDerivTerm_def, multiIndexDerivTerm_def, hprod_eq,
      iteratedFDeriv_cast hsum_eq f x (repeatDir α h), hdir]

/-- Explicit evaluation of `polynomialTaylorCoeff` for `N = 1`, `s = 1`. -/
theorem polynomialTaylorCoeff_one_one (f : E → F) (x : E) (h : Fin 1 → E) :
    polynomialTaylorCoeff f x h 1 = fderiv ℝ f x (h 0) := by
  have hw : weightedMultiIndices 1 1 = {fun _ ↦ 1} := by
    ext α
    rw [mem_weightedMultiIndices_iff, Finset.mem_singleton, Fin.sum_univ_one]
    simp [funext_iff, Fin.forall_fin_one]
  rw [polynomialTaylorCoeff_def, hw, Finset.sum_singleton, multiIndexDerivTerm_def]
  have hs : ∑ _ : Fin 1, (1 : ℕ) = 1 := by simp
  rw [iteratedFDeriv_cast hs, iteratedFDeriv_one_apply]
  simp [repeatDir_def]

/-- Explicit evaluation of `polynomialTaylorCoeff` for `N = 1`, `s = 2`. -/
theorem polynomialTaylorCoeff_one_two (f : E → F) (x : E) (h : Fin 1 → E) :
    polynomialTaylorCoeff f x h 2 =
      (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ f) x (h 0) (h 0) := by
  have hw : weightedMultiIndices 1 2 = {fun _ ↦ 2} := by
    ext α
    rw [mem_weightedMultiIndices_iff, Finset.mem_singleton, Fin.sum_univ_one]
    simp [funext_iff, Fin.forall_fin_one]
  rw [polynomialTaylorCoeff_def, hw, Finset.sum_singleton, multiIndexDerivTerm_def]
  have hs : ∑ _ : Fin 1, (2 : ℕ) = 2 := by simp
  rw [iteratedFDeriv_cast hs, iteratedFDeriv_two_apply]
  simp [repeatDir_def, Nat.factorial_two]

/-- Explicit evaluation of `polynomialTaylorCoeff` for `N = 2`, `s = 1`. -/
theorem polynomialTaylorCoeff_two_one (f : E → F) (x : E) (h : Fin 2 → E) :
    polynomialTaylorCoeff f x h 1 = fderiv ℝ f x (h 0) := by
  have heq := polynomialTaylorCoeff_le_eq f x (s := 1) (N := 2) (by omega) h
  simpa using heq.trans (polynomialTaylorCoeff_one_one f x _)

/-- Explicit evaluation of `polynomialTaylorCoeff` for `N = 2`, `s = 2`. -/
theorem polynomialTaylorCoeff_two_two (f : E → F) (x : E) (h : Fin 2 → E) :
    polynomialTaylorCoeff f x h 2 =
      (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ f) x (h 0) (h 0) + fderiv ℝ f x (h 1) := by
  have hw : weightedMultiIndices 2 2 = {![2, 0], ![0, 1]} := by
    ext α
    rw [mem_weightedMultiIndices_iff, Fin.sum_univ_two, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hsum
      rcases (by omega : α 1 = 0 ∨ α 1 = 1) with h1 | h1
      · left; ext i; fin_cases i <;> simp <;> omega
      · right; ext i; fin_cases i <;> simp <;> omega
    · rintro (rfl | rfl) <;> norm_num
  have hne : (![2, 0] : Fin 2 → ℕ) ≠ ![0, 1] := by
    intro heq
    have := congrFun heq 0
    simp at this
  rw [polynomialTaylorCoeff_def, hw, Finset.sum_pair hne, multiIndexDerivTerm_def,
    multiIndexDerivTerm_def]
  have hs1 : ∑ j : Fin 2, (![2, 0] : Fin 2 → ℕ) j = 2 := by simp [Fin.sum_univ_two]
  have hs2 : ∑ j : Fin 2, (![0, 1] : Fin 2 → ℕ) j = 1 := by simp [Fin.sum_univ_two]
  have hp1 : ∏ j : Fin 2, (((![2, 0] : Fin 2 → ℕ) j)! : ℝ) = 2 := by
    simp [Fin.prod_univ_two, Nat.factorial_two]
  have hp2 : ∏ j : Fin 2, (((![0, 1] : Fin 2 → ℕ) j)! : ℝ) = 1 := by
    simp [Fin.prod_univ_two]
  rw [hp1, hp2, inv_one, one_smul,
    iteratedFDeriv_cast hs1 f x (repeatDir ![2, 0] h),
    iteratedFDeriv_cast hs2 f x (repeatDir ![0, 1] h),
    iteratedFDeriv_two_apply, iteratedFDeriv_one_apply]
  simp [repeatDir_def]

/-- Explicit evaluation of `polynomialTaylorCoeff` for `N = 2`, `s = 3`. -/
theorem polynomialTaylorCoeff_two_three (f : E → F) (x : E) (h : Fin 2 → E) :
    polynomialTaylorCoeff f x h 3 =
      (6 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x (h 0) (h 0) (h 0) +
        fderiv ℝ (fderiv ℝ f) x (h 0) (h 1) := by
  have hw : weightedMultiIndices 2 3 = {![3, 0], ![1, 1]} := by
    ext α
    rw [mem_weightedMultiIndices_iff, Fin.sum_univ_two, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hsum
      rcases (by omega : α 1 = 0 ∨ α 1 = 1) with h1 | h1
      · left; ext i; fin_cases i <;> simp <;> omega
      · right; ext i; fin_cases i <;> simp <;> omega
    · rintro (rfl | rfl) <;> norm_num
  have hne : (![3, 0] : Fin 2 → ℕ) ≠ ![1, 1] := by
    intro heq
    have := congrFun heq 0
    simp at this
  rw [polynomialTaylorCoeff_def, hw, Finset.sum_pair hne, multiIndexDerivTerm_def,
    multiIndexDerivTerm_def]
  have hs1 : ∑ j : Fin 2, (![3, 0] : Fin 2 → ℕ) j = 3 := by simp [Fin.sum_univ_two]
  have hs2 : ∑ j : Fin 2, (![1, 1] : Fin 2 → ℕ) j = 2 := by simp [Fin.sum_univ_two]
  have hp1 : ∏ j : Fin 2, (((![3, 0] : Fin 2 → ℕ) j)! : ℝ) = 6 := by
    simp [Fin.prod_univ_two]
    norm_num [Nat.factorial]
  have hp2 : ∏ j : Fin 2, (((![1, 1] : Fin 2 → ℕ) j)! : ℝ) = 1 := by
    simp [Fin.prod_univ_two]
  rw [hp1, hp2, inv_one, one_smul,
    iteratedFDeriv_cast hs1 f x (repeatDir ![3, 0] h),
    iteratedFDeriv_cast hs2 f x (repeatDir ![1, 1] h),
    iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  simp [repeatDir_def, Fin.init]

/-- **Peano's Taylor theorem along polynomial curves**: if `1 ≤ k` and
`IteratedDifferentiableAt k f x`, then for any `N : ℕ` and directions `h : Fin N → E`,
`f (x + ∑ j, t ^ (j + 1) • h j) - f x - ∑ s ∈ Icc 1 k, t ^ s • polynomialTaylorCoeff f x h s`
is `o(t ^ k)` as `t → 0`. -/
theorem IteratedDifferentiableAt.taylorSum_polynomial_curve {k : ℕ} (hk : 1 ≤ k)
    {f : E → F} {x : E} (hf : IteratedDifferentiableAt k f x) (N : ℕ) (h : Fin N → E) :
    (fun t : ℝ ↦ f (x + ∑ j : Fin N, t ^ (j.val + 1) • h j) - f x -
        ∑ s ∈ Finset.Icc 1 k, t ^ s • polynomialTaylorCoeff f x h s) =o[𝓝 (0 : ℝ)]
      (fun t ↦ t ^ k) := by
  let Δ : ℝ → E := fun t ↦ ∑ j : Fin N, t ^ (j.val + 1) • h j
  have hΔ_cont : Continuous Δ := by fun_prop
  have hΔ_0 : Δ 0 = 0 := by simp [Δ]
  have hxΔ : Tendsto (fun t ↦ x + Δ t) (𝓝 (0 : ℝ)) (𝓝 x) := by
    have ht : ContinuousAt (fun t ↦ x + Δ t) 0 := continuousAt_const.add hΔ_cont.continuousAt
    simpa [ContinuousAt, hΔ_0] using ht
  have h_peano : (fun t : ℝ ↦ f (x + Δ t) - peanoTaylorPoly f k x (x + Δ t)) =o[𝓝 (0 : ℝ)]
      (fun t ↦ ‖Δ t‖ ^ k) :=
    ((hf.taylor_isLittleO hk).comp_tendsto hxΔ).congr'
      (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun _ ↦ by simp)
  have h_Δ_bigO : (fun t : ℝ ↦ ‖Δ t‖ ^ k) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ k) := by
    rw [isBigO_iff]
    refine ⟨(∑ j : Fin N, ‖h j‖) ^ k, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have hnorm : ‖Δ t‖ ≤ (∑ j : Fin N, ‖h j‖) * |t| := by
      calc ‖Δ t‖
          ≤ ∑ j : Fin N, ‖t ^ (j.val + 1) • h j‖ := norm_sum_le _ _
        _ = ∑ j : Fin N, |t| ^ (j.val + 1) * ‖h j‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs, abs_pow]
        _ ≤ ∑ j : Fin N, |t| * ‖h j‖ := Finset.sum_le_sum fun j _ ↦ by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            rw [pow_succ']
            exact mul_le_of_le_one_right (abs_nonneg t) (pow_le_one₀ (abs_nonneg t) ht.le)
        _ = (∑ j : Fin N, ‖h j‖) * |t| := by rw [← Finset.mul_sum, mul_comm]
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k), Real.norm_eq_abs, abs_pow, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm k
  have h_part1 := h_peano.trans_isBigO h_Δ_bigO
  let A : Finset (Σ m : ℕ, Fin N → ℕ) :=
    (Finset.Icc 1 k).sigma (fun m ↦ Finset.piAntidiag (Finset.univ : Finset (Fin N)) m)
  let weight : (Fin N → ℕ) → ℕ := fun α ↦ ∑ j : Fin N, (j.val + 1) * α j
  have hpoly_eq : ∀ t : ℝ,
      peanoTaylorPoly f k x (x + Δ t) - f x =
        ∑ p ∈ A, t ^ weight p.2 • multiIndexDerivTerm f x h p.2 := fun t ↦ by
    rw [peanoTaylorPoly_eq_add_sum_Icc, add_sub_cancel_left]
    simp only [A, add_sub_cancel_left]
    conv_rhs => rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
    rw [iteratedFDeriv_sum_smul_eq hmk hf (fun j ↦ t ^ (j.val + 1)) h]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    congr 1
    dsimp only [weight]
    simp_rw [← pow_mul, Finset.prod_pow_eq_pow_sum]
  let A_le := A.filter (fun p ↦ weight p.2 ≤ k)
  let A_gt := A.filter (fun p ↦ k < weight p.2)
  have h_le_eq : ∀ t : ℝ,
      (∑ p ∈ A_le, t ^ weight p.2 • multiIndexDerivTerm f x h p.2) =
        ∑ s ∈ Finset.Icc 1 k, t ^ s • polynomialTaylorCoeff f x h s := fun t ↦ by
    have hrhs : (∑ s ∈ Finset.Icc 1 k, t ^ s • polynomialTaylorCoeff f x h s) =
        ∑ q ∈ (Finset.Icc 1 k).sigma (weightedMultiIndices N),
          t ^ weight q.2 • multiIndexDerivTerm f x h q.2 := by
      conv_rhs => rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [polynomialTaylorCoeff_def, Finset.smul_sum]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      dsimp only [weight]
      rw [mem_weightedMultiIndices_iff.mp hα]
    rw [hrhs]
    refine Finset.sum_bij'
      (fun p _ ↦ ⟨weight p.2, p.2⟩)
      (fun q _ ↦ ⟨∑ j : Fin N, q.2 j, q.2⟩)
      (fun p hp ↦ ?_)
      (fun q hq ↦ ?_)
      (fun p hp ↦ ?_)
      (fun q hq ↦ ?_)
      (fun _ _ ↦ rfl)
    · rw [Finset.mem_filter] at hp
      obtain ⟨hpA, hle⟩ := hp
      obtain ⟨hm, hαm⟩ := Finset.mem_sigma.mp hpA
      have hα_sum : ∑ j : Fin N, p.2 j = p.1 := (Finset.mem_piAntidiag.mp hαm).1
      have hm1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hm).1
      have h1w : 1 ≤ weight p.2 := hα_sum ▸ hm1.trans <|
        Finset.sum_le_sum fun j _ ↦ Nat.le_mul_of_pos_left _ (Nat.succ_pos j.val)
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨h1w, hle⟩,
        mem_weightedMultiIndices_iff.mpr rfl⟩
    · obtain ⟨hs, hαs⟩ := Finset.mem_sigma.mp hq
      have hsw : weight q.2 = q.1 := mem_weightedMultiIndices_iff.mp hαs
      have hle_sum : ∑ j : Fin N, q.2 j ≤ weight q.2 :=
        Finset.sum_le_sum fun j _ ↦ Nat.le_mul_of_pos_left _ (Nat.succ_pos j.val)
      have h1_sum : 1 ≤ ∑ j : Fin N, q.2 j := by
        by_contra h0
        have hsum0 : ∑ j : Fin N, q.2 j = 0 := by omega
        have hq0 : ∀ j : Fin N, q.2 j = 0 := fun j ↦
          Finset.sum_eq_zero_iff.mp hsum0 j (Finset.mem_univ j)
        have hw0 : weight q.2 = 0 := Finset.sum_eq_zero fun j _ ↦ by simp [hq0 j]
        have hs1 := (Finset.mem_Icc.mp hs).1
        omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
        ⟨Finset.mem_Icc.mpr ⟨h1_sum, hsw ▸ hle_sum |>.trans (Finset.mem_Icc.mp hs).2⟩,
          Finset.mem_piAntidiag.mpr ⟨rfl, fun j _ ↦ Finset.mem_univ j⟩⟩,
        hsw ▸ (Finset.mem_Icc.mp hs).2⟩
    · obtain ⟨_, hαm⟩ := Finset.mem_sigma.mp (Finset.mem_filter.mp hp).1
      ext
      · exact (Finset.mem_piAntidiag.mp hαm).1
      · rfl
    · obtain ⟨_, hαs⟩ := Finset.mem_sigma.mp hq
      ext
      · exact mem_weightedMultiIndices_iff.mp hαs
      · rfl
  have hterm_o : ∀ p ∈ A_gt,
      (fun t : ℝ ↦ t ^ weight p.2 • multiIndexDerivTerm f x h p.2) =o[𝓝 (0 : ℝ)]
        (fun t : ℝ ↦ t ^ k) := fun p hp ↦ by
    have hlt : k < weight p.2 := (Finset.mem_filter.mp hp).2
    rw [isLittleO_iff]
    intro c hc
    let M : ℝ := ‖multiIndexDerivTerm f x h p.2‖ + 1
    have hM : 0 < M := by positivity
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min one_pos (div_pos hc hM))] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have ht1 : |t| < 1 := ht.trans_le (min_le_left _ _)
    have htc : |t| < c / M := ht.trans_le (min_le_right _ _)
    rw [norm_smul, Real.norm_eq_abs, abs_pow, Real.norm_eq_abs, abs_pow]
    calc |t| ^ weight p.2 * ‖multiIndexDerivTerm f x h p.2‖
        ≤ |t| ^ (k + 1) * M :=
          mul_le_mul (pow_le_pow_of_le_one (abs_nonneg t) ht1.le hlt)
            (by simp [M]) (norm_nonneg _) (by positivity)
      _ = (|t| * M) * |t| ^ k := by rw [pow_succ']; ring
      _ ≤ c * |t| ^ k := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (abs_nonneg t) k)
          exact (mul_le_mul_of_nonneg_right htc.le hM.le).trans_eq (div_mul_cancel₀ c hM.ne')
  have h_gt_o : (fun t : ℝ ↦ ∑ p ∈ A_gt, t ^ weight p.2 • multiIndexDerivTerm f x h p.2) =o[𝓝 0]
      (fun t : ℝ ↦ t ^ k) := by
    suffices hgen : ∀ S : Finset (Σ m : ℕ, Fin N → ℕ), (∀ p ∈ S, p ∈ A_gt) →
        (fun t : ℝ ↦ ∑ p ∈ S, t ^ weight p.2 • multiIndexDerivTerm f x h p.2) =o[𝓝 0]
          (fun t : ℝ ↦ t ^ k) from hgen A_gt fun _ hp ↦ hp
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hp ih =>
      simp_rw [Finset.sum_insert hp]
      exact (hterm_o p (hS p (Finset.mem_insert_self p S))).add
        (ih fun q hq ↦ hS q (Finset.mem_insert_of_mem hq))
  have hsplit_sum : ∀ t : ℝ,
      (∑ p ∈ A, t ^ weight p.2 • multiIndexDerivTerm f x h p.2) =
        (∑ p ∈ A_le, t ^ weight p.2 • multiIndexDerivTerm f x h p.2) +
          (∑ p ∈ A_gt, t ^ weight p.2 • multiIndexDerivTerm f x h p.2) := fun t ↦ by
    simpa only [A_le, A_gt, not_le] using
      (Finset.sum_filter_add_sum_filter_not A (fun p ↦ weight p.2 ≤ k)
        (fun p ↦ t ^ weight p.2 • multiIndexDerivTerm f x h p.2)).symm
  have hcomb : (fun t : ℝ ↦ f (x + Δ t) - f x -
      ∑ s ∈ Finset.Icc 1 k, t ^ s • polynomialTaylorCoeff f x h s) =
      fun t : ℝ ↦ (f (x + Δ t) - peanoTaylorPoly f k x (x + Δ t)) +
        ∑ p ∈ A_gt, t ^ weight p.2 • multiIndexDerivTerm f x h p.2 := by
    ext t
    rw [← h_le_eq t, show f (x + Δ t) - f x =
      (f (x + Δ t) - peanoTaylorPoly f k x (x + Δ t)) +
        (peanoTaylorPoly f k x (x + Δ t) - f x) from by abel,
      hpoly_eq t, hsplit_sum t]
    abel
  rw [hcomb]
  exact h_part1.add h_gt_o

end PolynomialCurve

/-! ### 3. Sharpness and non-vacuity witnesses -/

section Witnesses

private lemma sinInvQuartic_deriv (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ if y = 0 then 0 else y ^ 4 * Real.sin (y⁻¹))
      (if x = 0 then 0 else 4 * x ^ 3 * Real.sin (x⁻¹) - x ^ 2 * Real.cos (x⁻¹)) x := by
  by_cases hx : x = 0
  · subst hx
    simp only [↓reduceIte]
    refine hasDerivAt_iff_isLittleO_nhds_zero.mpr ?_
    rw [isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min one_pos hc)] with y hy
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
    have hy1 : |y| < 1 := hy.trans_le (min_le_left _ _)
    have hyc : |y| < c := hy.trans_le (min_le_right _ _)
    by_cases hy0 : y = 0
    · subst hy0; simp
    · simp only [hy0, ↓reduceIte, zero_add, sub_zero, smul_zero, Real.norm_eq_abs]
      have hy4 : |y| ^ 4 ≤ |y| * |y| := by
        calc |y| ^ 4 = |y| * |y| * (|y| * |y|) := by ring
          _ ≤ |y| * |y| * (1 * 1) := by gcongr
          _ = |y| * |y| := by ring
      calc |y ^ 4 * Real.sin (y⁻¹)|
          = |y| ^ 4 * |Real.sin (y⁻¹)| := by rw [abs_mul, abs_pow]
        _ ≤ |y| ^ 4 * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
        _ ≤ |y| * |y| := by linarith
        _ ≤ c * |y| := mul_le_mul_of_nonneg_right hyc.le (abs_nonneg y)
  · simp only [hx, ↓reduceIte]
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 4 * Real.sin (y⁻¹))
        (4 * x ^ 3 * Real.sin (x⁻¹) - x ^ 2 * Real.cos (x⁻¹)) x := by
      have hp : HasDerivAt (fun y : ℝ ↦ y ^ 4) (4 * x ^ 3) x := by
        simpa using hasDerivAt_pow 4 x
      have hs : HasDerivAt (fun y : ℝ ↦ Real.sin (y⁻¹))
          (Real.cos (x⁻¹) * (-(x ^ 2)⁻¹)) x :=
        (Real.hasDerivAt_sin (x⁻¹)).comp x (hasDerivAt_inv hx)
      convert hp.mul hs using 1
      field_simp [hx]
      ring
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hx] with y hy
    simp [hy]

private lemma sinInvQuartic_deriv2_at_nonzero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ if y = 0 then 0 else
        4 * y ^ 3 * Real.sin (y⁻¹) - y ^ 2 * Real.cos (y⁻¹))
      ((12 * x ^ 2 - 1) * Real.sin (x⁻¹) - 6 * x * Real.cos (x⁻¹)) x := by
  have hA : HasDerivAt (fun y : ℝ ↦ 4 * y ^ 3 * Real.sin (y⁻¹))
      (12 * x ^ 2 * Real.sin (x⁻¹) - 4 * x * Real.cos (x⁻¹)) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ 4 * y ^ 3) (12 * x ^ 2) x := by
      convert (hasDerivAt_pow 3 x).const_mul 4 using 1; ring
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.sin (y⁻¹))
        (Real.cos (x⁻¹) * (-(x ^ 2)⁻¹)) x :=
      (Real.hasDerivAt_sin (x⁻¹)).comp x (hasDerivAt_inv hx)
    convert h1.mul h2 using 1
    field_simp [hx]
    ring
  have hB : HasDerivAt (fun y : ℝ ↦ y ^ 2 * Real.cos (y⁻¹))
      (2 * x * Real.cos (x⁻¹) + Real.sin (x⁻¹)) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.cos (y⁻¹))
        (-Real.sin (x⁻¹) * (-(x ^ 2)⁻¹)) x :=
      (Real.hasDerivAt_cos (x⁻¹)).comp x (hasDerivAt_inv hx)
    convert h1.mul h2 using 1
    field_simp [hx]
  have hC : HasDerivAt (fun y : ℝ ↦ 4 * y ^ 3 * Real.sin (y⁻¹) - y ^ 2 * Real.cos (y⁻¹))
      ((12 * x ^ 2 - 1) * Real.sin (x⁻¹) - 6 * x * Real.cos (x⁻¹)) x := by
    convert hA.sub hB using 1
    ring
  refine hC.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hx] with y hy
  simp [hy]

/-- **Sharpness witness separating `IteratedDifferentiableAt 2` from `ContDiffAt ℝ 2`**:
`g x = if x = 0 then 0 else x ^ 4 * Real.sin (x⁻¹)` is twice pointwise Fréchet differentiable at
`0` yet fails to be `C^2` at `0`. -/
private theorem iteratedDifferentiableAt_two_not_contDiffAt_two_witness :
    let g : ℝ → ℝ := fun x ↦ if x = 0 then 0 else x ^ 4 * Real.sin (x⁻¹)
    IteratedDifferentiableAt 2 g 0 ∧ ¬ ContDiffAt ℝ 2 g 0 := by
  intro g
  let g' : ℝ → ℝ :=
    fun y ↦ if y = 0 then 0 else 4 * y ^ 3 * Real.sin (y⁻¹) - y ^ 2 * Real.cos (y⁻¹)
  have hg'_eq : deriv g = g' := funext fun y ↦ (sinInvQuartic_deriv y).deriv
  have hg_diff : ∀ y : ℝ, DifferentiableAt ℝ g y := fun y ↦ (sinInvQuartic_deriv y).differentiableAt
  have hg'_zero : HasDerivAt g' 0 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ)
      (lt_min one_pos (div_pos hc (by norm_num : (0 : ℝ) < 5)))] with y hy
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
    have hy1 : |y| < 1 := hy.trans_le (min_le_left _ _)
    have hyc : |y| < c / 5 := hy.trans_le (min_le_right _ _)
    by_cases hy0 : y = 0
    · subst hy0; simp [g']
    · simp only [g', hy0, ↓reduceIte, zero_add, sub_zero, smul_zero, Real.norm_eq_abs]
      have hy3 : |y| ^ 3 ≤ |y| ^ 2 := by
        calc |y| ^ 3 = |y| ^ 2 * |y| := by ring
          _ ≤ |y| ^ 2 * 1 := by gcongr
          _ = |y| ^ 2 := mul_one _
      calc |4 * y ^ 3 * Real.sin (y⁻¹) - y ^ 2 * Real.cos (y⁻¹)|
          ≤ |4 * y ^ 3 * Real.sin (y⁻¹)| + |y ^ 2 * Real.cos (y⁻¹)| := abs_sub _ _
        _ = 4 * |y| ^ 3 * |Real.sin (y⁻¹)| + |y| ^ 2 * |Real.cos (y⁻¹)| := by
            simp [abs_mul, abs_pow]
        _ ≤ 4 * |y| ^ 3 * 1 + |y| ^ 2 * 1 := by
            gcongr <;> [exact Real.abs_sin_le_one _; exact Real.abs_cos_le_one _]
        _ ≤ 4 * |y| ^ 2 + |y| ^ 2 := by linarith
        _ = 5 * |y| * |y| := by rw [sq]; ring
        _ ≤ c * |y| := by
            have h5 : 5 * |y| ≤ c := by linarith
            exact mul_le_mul_of_nonneg_right h5 (abs_nonneg y)
  have hiter2 : IteratedDifferentiableAt 2 g 0 := by
    rw [iteratedDifferentiableAt_two_iff]
    refine ⟨Eventually.of_forall hg_diff, ?_⟩
    have hfderiv : fderiv ℝ g = fun y ↦ g' y • ContinuousLinearMap.id ℝ ℝ := by
      ext y
      rw [← hg'_eq, fderiv_eq_smul_deriv, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        smul_eq_mul, mul_comm]
    rw [hfderiv]
    exact hg'_zero.differentiableAt.smul_const (ContinuousLinearMap.id ℝ ℝ)
  refine ⟨hiter2, fun hcd ↦ ?_⟩
  have hcont2 : ContinuousAt (fun y : ℝ ↦ fderiv ℝ (fderiv ℝ g) y 1 1) 0 := by
    have hfcont : ContinuousAt (fderiv ℝ (fderiv ℝ g)) 0 :=
      ((hcd.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt.comp
      ((ContinuousLinearMap.apply ℝ (ℝ →L[ℝ] ℝ) (1 : ℝ)).continuous.continuousAt.comp hfcont)
  have hev_diff : ∀ᶠ y in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fderiv ℝ g) y :=
    ((hcd.fderiv_right (m := 1) (by norm_num)).eventually (by simp)).mono fun y hy ↦
      hy.differentiableAt one_ne_zero
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont2 (1 / 4) (by norm_num)
  obtain ⟨r, hr, hr_ball⟩ := Metric.eventually_nhds_iff.mp hev_diff
  let δ' : ℝ := min δ r
  have hδ' : 0 < δ' := lt_min hδ hr
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / δ') 10)
  have hδn : 1 / δ' < (n : ℝ) := (le_max_left _ _).trans_lt hn
  have h10n : (10 : ℝ) < (n : ℝ) := (le_max_right _ _).trans_lt hn
  let x : ℝ := (2 * (n : ℝ) * Real.pi + Real.pi / 2)⁻¹
  have hden_pos : 0 < 2 * (n : ℝ) * Real.pi + Real.pi / 2 := by positivity
  have hx_pos : 0 < x := inv_pos.mpr hden_pos
  have hx_lt_δ' : x < δ' := by
    have h1 : (n : ℝ) < 2 * (n : ℝ) * Real.pi + Real.pi / 2 := by
      nlinarith [Real.two_le_pi]
    have h2 : 1 / δ' < 2 * (n : ℝ) * Real.pi + Real.pi / 2 := hδn.trans h1
    rw [div_lt_iff₀ hδ'] at h2
    calc x = 1 * (2 * (n : ℝ) * Real.pi + Real.pi / 2)⁻¹ := by ring
      _ < δ' := by rwa [inv_eq_one_div, mul_one_div, div_lt_iff₀ hden_pos, mul_comm]
  have hx_lt_inv10 : x < 1 / 10 := by
    have h1 : (10 : ℝ) < 2 * (n : ℝ) * Real.pi + Real.pi / 2 := by
      nlinarith [Real.two_le_pi]
    calc x = 1 / (2 * (n : ℝ) * Real.pi + Real.pi / 2) := inv_eq_one_div _
      _ < 1 / 10 := one_div_lt_one_div_of_lt (by positivity) h1
  have hdx' : dist x 0 < δ' := by simpa [Real.dist_eq, abs_of_pos hx_pos] using hx_lt_δ'
  have hdx : dist x 0 < δ := hdx'.trans_le (min_le_left _ _)
  have hrx : dist x 0 < r := hdx'.trans_le (min_le_right _ _)
  have hclose := hδ_ball hdx
  have hdiff_x : DifferentiableAt ℝ (fderiv ℝ g) x := hr_ball hrx
  have hdiff_0 : DifferentiableAt ℝ (fderiv ℝ g) 0 := hr_ball (by simp [hr])
  have h_at_0 : fderiv ℝ (fderiv ℝ g) 0 1 1 = 0 := by
    have hd : HasDerivAt (fun y : ℝ ↦ fderiv ℝ g y 1) (fderiv ℝ (fderiv ℝ g) 0 1 1) 0 := by
      have hcomp := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp 0 hdiff_0.hasFDerivAt
      simpa [Function.comp_def] using hcomp.hasDerivAt
    have heq1 : (fun y : ℝ ↦ fderiv ℝ g y 1) = g' := funext fun y ↦ by
      change deriv g y = g' y
      rw [hg'_eq]
    rw [heq1] at hd
    exact hd.unique hg'_zero
  have h_at_x : fderiv ℝ (fderiv ℝ g) x 1 1 =
      (12 * x ^ 2 - 1) * Real.sin (x⁻¹) - 6 * x * Real.cos (x⁻¹) := by
    have hd : HasDerivAt (fun y : ℝ ↦ fderiv ℝ g y 1) (fderiv ℝ (fderiv ℝ g) x 1 1) x := by
      have hcomp := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp x hdiff_x.hasFDerivAt
      simpa [Function.comp_def] using hcomp.hasDerivAt
    have heq1 : (fun y : ℝ ↦ fderiv ℝ g y 1) = g' := funext fun y ↦ by
      change deriv g y = g' y
      rw [hg'_eq]
    rw [heq1] at hd
    exact hd.unique (sinInvQuartic_deriv2_at_nonzero hx_pos.ne')
  rw [h_at_0, h_at_x, Real.dist_eq, sub_zero] at hclose
  have hpow1 : (-1 : ℝ) ^ (2 * (n : ℤ)) = 1 := by
    rw [zpow_mul]; norm_num
  have hinv_sin : Real.sin (x⁻¹) = 1 := by
    simp only [x, inv_inv]
    rw [Real.sin_add, show 2 * (n : ℝ) * Real.pi = (((2 * (n : ℤ)) : ℤ) : ℝ) * Real.pi by
      push_cast; ring, Real.sin_int_mul_pi, Real.cos_int_mul_pi, hpow1]
    simp
  have hinv_cos : Real.cos (x⁻¹) = 0 := by
    simp only [x, inv_inv]
    rw [Real.cos_add, show 2 * (n : ℝ) * Real.pi = (((2 * (n : ℤ)) : ℤ) : ℝ) * Real.pi by
      push_cast; ring, Real.sin_int_mul_pi, Real.cos_int_mul_pi, hpow1]
    simp
  rw [hinv_sin, hinv_cos] at hclose
  norm_num at hclose
  have hx2 : 12 * x ^ 2 < 1 / 4 := by nlinarith
  have habs : 1 / 2 < |12 * x ^ 2 - 1| := by
    rw [abs_of_neg (by linarith)]
    linarith
  linarith

/-- **Nontrivial `IteratedDifferentiableAt 3` witness**: `Real.exp` at `0` satisfies
`IteratedDifferentiableAt 3`, the cubic Peano Taylor remainder `o(‖y‖ ^ 3)`, explicit
evaluations of `polynomialTaylorCoeff Real.exp 0 ![1, 2]` for orders `1, 2, 3`, and
`taylorSum_polynomial_curve`. -/
private theorem iteratedDifferentiableAt_three_exp_witness :
    IteratedDifferentiableAt 3 Real.exp (0 : ℝ) ∧
      ((fun y : ℝ ↦ Real.exp y - peanoTaylorPoly Real.exp 3 0 y) =o[𝓝 (0 : ℝ)]
        fun y ↦ ‖y - 0‖ ^ 3) ∧
      polynomialTaylorCoeff Real.exp 0 ![1, 2] 1 = 1 ∧
      polynomialTaylorCoeff Real.exp 0 ![1, 2] 2 = 5 / 2 ∧
      polynomialTaylorCoeff Real.exp 0 ![1, 2] 3 = 13 / 6 ∧
      ((fun t : ℝ ↦ Real.exp (0 + ∑ j : Fin 2, t ^ (j.val + 1) • (![1, 2] j)) -
        Real.exp 0 - ∑ s ∈ Finset.Icc 1 3,
          t ^ s • polynomialTaylorCoeff Real.exp 0 ![1, 2] s) =o[𝓝 (0 : ℝ)]
        fun t ↦ t ^ 3) := by
  have h3 : IteratedDifferentiableAt 3 Real.exp (0 : ℝ) :=
    ContDiffAt.iteratedDifferentiableAt (Real.contDiff_exp.contDiffAt (x := 0)) le_top
  have h1 : fderiv ℝ Real.exp = fun y : ℝ ↦ Real.exp y • ContinuousLinearMap.id ℝ ℝ := by
    ext y
    simp [fderiv_eq_smul_deriv]
  have h2 : fderiv ℝ (fderiv ℝ Real.exp) =
      fun y : ℝ ↦ Real.exp y •
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)) := by
    ext y
    have hd : HasFDerivAt (fderiv ℝ Real.exp)
        (Real.exp y • ((ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ))) y := by
      rw [h1]
      have h_id := (Real.hasDerivAt_exp y).hasFDerivAt.smul_const (ContinuousLinearMap.id ℝ ℝ)
      convert h_id using 1
      ext
      simp
    rw [hd.fderiv]
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)
  have h3d : fderiv ℝ (fderiv ℝ (fderiv ℝ Real.exp)) 0 =
      (ContinuousLinearMap.id ℝ ℝ).smulRight B := by
    have hd : HasFDerivAt (fderiv ℝ (fderiv ℝ Real.exp))
        ((ContinuousLinearMap.id ℝ ℝ).smulRight B) 0 := by
      rw [h2]
      have h_id :=
        HasFDerivAt.smul_const (F := ℝ →L[ℝ] ℝ →L[ℝ] ℝ) (Real.hasDerivAt_exp 0).hasFDerivAt B
      convert h_id using 1
      ext
      simp
    exact hd.fderiv
  refine ⟨h3, h3.taylor_isLittleO (by omega), ?_, ?_, ?_,
    h3.taylorSum_polynomial_curve (by omega) 2 ![1, 2]⟩
  · rw [polynomialTaylorCoeff_two_one, h1]
    simp
  · rw [polynomialTaylorCoeff_two_two, h2, h1]
    norm_num
  · rw [polynomialTaylorCoeff_two_three, h3d, h2]
    simp only [B, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      Real.exp_zero, smul_eq_mul, one_smul]
    norm_num

end Witnesses

end

end PaperLib.PeanoTaylor
