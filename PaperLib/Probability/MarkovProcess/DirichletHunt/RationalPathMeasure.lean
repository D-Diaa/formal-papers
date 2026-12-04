module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.Order.LiminfLimsup

import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
import Mathlib.Probability.Kernel.Composition.CompMap
import Mathlib.Probability.Kernel.Composition.CompProd
import Mathlib.Probability.Kernel.Composition.KernelLemmas
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Martingale.Upcrossing

/-!
# Rational-Time Markov Path Measures and Doob Regularity Estimates

This module constructs the canonical Kolmogorov path measure on `ℚ≥0 → S` associated with a
Markov transition semigroup `p : {q : ℚ // 0 < q} → Kernel S S` on a standard Borel space `S`,
establishes its finite-dimensional Markov property, invariance preservation, discrete-grid
supermartingale property for `(p, α)`-supermedian functions, Doob maximal and post-stopping
maximal inequalities, and almost-sure existence of right and left limits along `ℚ≥0`.

All results are proved under standard Lean axioms with zero external axioms.
-/

public section

open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace PaperLib.ProbabilityTheory

universe u

section FiniteDimensional

variable {S : Type u} [MeasurableSpace S]

/-- One-step transition kernel from time `t₀` to time `t₁` in `ℚ≥0`, using `Kernel.id` when
`t₁ ≤ t₀`. -/
private noncomputable def stepKernel (p : {q : ℚ // 0 < q} → Kernel S S)
    (t₀ t₁ : ℚ≥0) : Kernel S S :=
  if h : t₀ < t₁ then p ⟨(t₁ : ℚ) - (t₀ : ℚ), sub_pos.mpr (by exact_mod_cast h)⟩ else Kernel.id

private instance instIsMarkovKernel_stepKernel (p : {q : ℚ // 0 < q} → Kernel S S)
    [∀ q, IsMarkovKernel (p q)] (t₀ t₁ : ℚ≥0) : IsMarkovKernel (stepKernel p t₀ t₁) := by
  unfold stepKernel; split_ifs <;> infer_instance

private lemma stepKernel_self (p : {q : ℚ // 0 < q} → Kernel S S) (t : ℚ≥0) :
    stepKernel p t t = Kernel.id := by simp [stepKernel]

private lemma stepKernel_of_lt (p : {q : ℚ // 0 < q} → Kernel S S) {t₀ t₁ : ℚ≥0}
    (h : t₀ < t₁) :
    stepKernel p t₀ t₁ = p ⟨(t₁ : ℚ) - (t₀ : ℚ), sub_pos.mpr (by exact_mod_cast h)⟩ := by
  simp [stepKernel, h]

private lemma stepKernel_comp {p : {q : ℚ // 0 < q} → Kernel S S}
    (hp_ck : ∀ q₁ q₂ : {q : ℚ // 0 < q},
      p q₁ ∘ₖ p q₂ = p ⟨q₁.1 + q₂.1, add_pos q₁.2 q₂.2⟩)
    {t₀ t₁ t₂ : ℚ≥0} (h01 : t₀ ≤ t₁) (h12 : t₁ ≤ t₂) :
    stepKernel p t₁ t₂ ∘ₖ stepKernel p t₀ t₁ = stepKernel p t₀ t₂ := by
  rcases h01.eq_or_lt with rfl | h01'
  · rw [stepKernel_self, Kernel.comp_id]
  · rcases h12.eq_or_lt with rfl | h12'
    · rw [stepKernel_self, Kernel.id_comp]
    · rw [stepKernel_of_lt p h12', stepKernel_of_lt p h01',
        stepKernel_of_lt p (h01'.trans h12'), hp_ck]
      congr 1; ext; dsimp; ring

/-- Joint Markov kernel for the finite tuple of states at times listed in `l`, starting from
state `x` at time `t₀`. -/
private noncomputable def tupleKernel (p : {q : ℚ // 0 < q} → Kernel S S)
    (t₀ : ℚ≥0) : (l : List ℚ≥0) → Kernel S (Fin l.length → S)
  | [] => Kernel.deterministic (fun _ ↦ Fin.elim0) measurable_const
  | t :: ts =>
    ((stepKernel p t₀ t) ⊗ₖ Kernel.prodMkLeft S (tupleKernel p t ts)).map
      (fun z ↦ Fin.cons (α := fun _ ↦ S) z.1 z.2)

private lemma measurable_finCons {n : ℕ} :
    Measurable (fun z : S × (Fin n → S) ↦ Fin.cons (α := fun _ ↦ S) z.1 z.2) :=
  Measurable.of_eval fun i ↦
    Fin.cases measurable_fst (fun j ↦ (measurable_pi_apply j).comp measurable_snd) i

private instance instIsMarkovKernel_tupleKernel (p : {q : ℚ // 0 < q} → Kernel S S)
    [∀ q, IsMarkovKernel (p q)] (t₀ : ℚ≥0) :
    ∀ l : List ℚ≥0, IsMarkovKernel (tupleKernel p t₀ l)
  | [] => by unfold tupleKernel; infer_instance
  | t :: ts => by
    have := instIsMarkovKernel_tupleKernel p t ts
    unfold tupleKernel; exact Kernel.IsMarkovKernel.map _ measurable_finCons

private lemma tupleKernel_comp_stepKernel {p : {q : ℚ // 0 < q} → Kernel S S}
    [∀ q, IsMarkovKernel (p q)]
    (hp_ck : ∀ q₁ q₂ : {q : ℚ // 0 < q},
      p q₁ ∘ₖ p q₂ = p ⟨q₁.1 + q₂.1, add_pos q₁.2 q₂.2⟩)
    {t₀ t₁ : ℚ≥0} (h01 : t₀ ≤ t₁) :
    ∀ l : List ℚ≥0, (∀ s ∈ l, t₁ ≤ s) →
      tupleKernel p t₁ l ∘ₖ stepKernel p t₀ t₁ = tupleKernel p t₀ l
  | [], _ => by
    ext x A hA; rw [Kernel.comp_apply' _ _ _ hA]
    simp only [tupleKernel, Kernel.deterministic_apply' _ _ hA, lintegral_const, measure_univ,
      mul_one]
  | t :: ts, hl => by
    simp only [tupleKernel]; rw [← Kernel.map_comp]; congr 1
    rw [Kernel.compProd_prodMkLeft_eq_comp, Kernel.compProd_prodMkLeft_eq_comp,
      Kernel.comp_assoc, stepKernel_comp hp_ck h01 (hl t (by simp))]

/-- Coordinate projection along a list inclusion `l₁ ⊆ l₂`, defined via `List.idxOf`. -/
private def idxProj {l₁ l₂ : List ℚ≥0} (hsub : l₁ ⊆ l₂)
    (f : Fin l₂.length → S) : Fin l₁.length → S :=
  fun i ↦ f ⟨l₂.idxOf l₁[i], List.idxOf_lt_length_iff.mpr (hsub (List.getElem_mem i.2))⟩

private lemma measurable_idxProj {l₁ l₂ : List ℚ≥0} (hsub : l₁ ⊆ l₂) :
    Measurable (idxProj (S := S) hsub) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

private lemma map_compProd_prodMkLeft_snd {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (κ : Kernel α β) [IsSFiniteKernel κ] (η : Kernel β γ) [IsSFiniteKernel η]
    {g : γ → δ} (hg : Measurable g) :
    (κ ⊗ₖ Kernel.prodMkLeft α η).map (Prod.map id g) =
      κ ⊗ₖ Kernel.prodMkLeft α (η.map g) := by
  ext a s hs
  rw [Kernel.map_apply' _ (measurable_id.prodMap hg) _ hs,
    Kernel.compProd_apply ((measurable_id.prodMap hg) hs), Kernel.compProd_apply hs]
  congr 1 with b
  simp only [Kernel.prodMkLeft_apply, Kernel.map_apply' _ hg _ (measurable_prodMk_left hs)]; rfl

private lemma tupleKernel_map_idxProj {p : {q : ℚ // 0 < q} → Kernel S S}
    [∀ q, IsMarkovKernel (p q)]
    (hp_ck : ∀ q₁ q₂ : {q : ℚ // 0 < q},
      p q₁ ∘ₖ p q₂ = p ⟨q₁.1 + q₂.1, add_pos q₁.2 q₂.2⟩) :
    ∀ {l₁ l₂ : List ℚ≥0} (h : l₁.Sublist l₂) (t₀ : ℚ≥0),
      (∀ s ∈ l₂, t₀ ≤ s) → l₂.Pairwise (· < ·) →
      (tupleKernel p t₀ l₂).map (idxProj h.subset) = tupleKernel p t₀ l₁
  | _, _, .slnil, t₀, _, _ => by
    ext x A hA; rw [Kernel.map_apply' _ (measurable_idxProj _) _ hA]
    have hpre : idxProj (S := S) (List.Sublist.slnil.subset) ⁻¹' A = A := by
      ext f; have hf : idxProj (S := S) (List.Sublist.slnil.subset) f = f := by
        ext i; exact Fin.elim0 i
      simp [hf]
    rw [hpre]
  | l₁, t :: ts, .cons _ h, t₀, ht₀, hpair => by
    obtain ⟨hts_gt, hts_pair⟩ := List.pairwise_cons.mp hpair
    have hts_ge : ∀ s ∈ ts, t ≤ s := fun s hs ↦ (hts_gt s hs).le
    have hcomp : idxProj (S := S) (List.Sublist.cons t h).subset ∘
        (fun z : S × (Fin ts.length → S) ↦ Fin.cons (α := fun _ ↦ S) z.1 z.2) =
        idxProj h.subset ∘ Prod.snd := by
      ext z i
      have hne : t ≠ l₁[i] := (hts_gt _ (h.subset (List.getElem_mem i.2))).ne
      simp only [Function.comp_apply, idxProj, List.idxOf_cons_ne _ hne]; rfl
    simp only [tupleKernel]
    rw [← Kernel.map_comp_right _ measurable_finCons (measurable_idxProj _), hcomp,
      Kernel.map_comp_right _ measurable_snd (measurable_idxProj _), ← Kernel.snd_eq,
      Kernel.snd_compProd_prodMkLeft, Kernel.map_comp,
      tupleKernel_map_idxProj hp_ck h t hts_ge hts_pair,
      tupleKernel_comp_stepKernel hp_ck (ht₀ t (by simp)) l₁ (fun s hs ↦ hts_ge s (h.subset hs))]
  | _ :: l₁, t :: ts, .cons_cons _ h, t₀, _, hpair => by
    obtain ⟨hts_gt, hts_pair⟩ := List.pairwise_cons.mp hpair
    have hcomp : idxProj (S := S) (List.Sublist.cons_cons t h).subset ∘
        (fun z : S × (Fin ts.length → S) ↦ Fin.cons (α := fun _ ↦ S) z.1 z.2) =
        (fun z : S × (Fin l₁.length → S) ↦ Fin.cons (α := fun _ ↦ S) z.1 z.2) ∘
          Prod.map id (idxProj h.subset) := by
      ext z i; refine Fin.cases (by simp [idxProj]) (fun j ↦ ?_) i
      have hne : t ≠ l₁[j] := (hts_gt _ (h.subset (List.getElem_mem j.2))).ne
      have hidx : (t :: ts).idxOf (t :: l₁)[j.succ] = ts.idxOf l₁[j] + 1 :=
        List.idxOf_cons_ne _ hne
      have hfin : (⟨(t :: ts).idxOf (t :: l₁)[j.succ],
          List.idxOf_lt_length_iff.mpr
            ((List.Sublist.cons_cons t h).subset (List.getElem_mem j.succ.2))⟩ :
          Fin (t :: ts).length) =
          (⟨ts.idxOf l₁[j], List.idxOf_lt_length_iff.mpr
            (h.subset (List.getElem_mem j.2))⟩ : Fin ts.length).succ := Fin.ext hidx
      simp only [Function.comp_apply, idxProj, Fin.cons_succ]; rw [hfin, Fin.cons_succ]; rfl
    simp only [tupleKernel]
    rw [← Kernel.map_comp_right _ measurable_finCons (measurable_idxProj _), hcomp,
      Kernel.map_comp_right _ (measurable_id.prodMap (measurable_idxProj _)) measurable_finCons,
      map_compProd_prodMkLeft_snd _ _ (measurable_idxProj _),
      tupleKernel_map_idxProj hp_ck h t (fun s hs ↦ (hts_gt s hs).le) hts_pair]

private lemma sublist_of_pairwise_lt {l₁ l₂ : List ℚ≥0}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·)) (hsub : ∀ a ∈ l₁, a ∈ l₂) :
    l₁.Sublist l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact List.nil_sublist l₂
  | cons a t ih =>
    induction l₂ with
    | nil => exact absurd (hsub a (by simp)) List.not_mem_nil
    | cons b s ih₂ =>
      obtain ⟨hat, ht⟩ := List.pairwise_cons.mp h₁
      obtain ⟨hbs, hs⟩ := List.pairwise_cons.mp h₂
      rcases List.mem_cons.mp (hsub a (by simp)) with rfl | ha_s
      · refine List.Sublist.cons_cons a (ih ht hs fun x hx ↦ ?_)
        rcases List.mem_cons.mp (hsub x (List.mem_cons_of_mem a hx)) with rfl | hx_s
        · exact absurd (hat x hx) (lt_irrefl _)
        · exact hx_s
      · refine List.Sublist.cons b (ih₂ hs fun x hx ↦ ?_)
        have hba : b < a := hbs a ha_s
        rcases List.mem_cons.mp (hsub x hx) with rfl | hx_s
        · rcases List.mem_cons.mp hx with rfl | hx_t
          · exact absurd hba (lt_irrefl _)
          · exact absurd (hba.trans (hat x hx_t)) (lt_irrefl _)
        · exact hx_s

private lemma pairwise_lt_sort (I : Finset ℚ≥0) : (I.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((I.pairwise_sort (· ≤ ·)).and (I.sort_nodup (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.1 h.2

/-- Map a tuple indexed by `Fin (I.sort (· ≤ ·)).length` to a dependent function `∀ _ : I, S`. -/
private def tupleToFinset (I : Finset ℚ≥0) (f : Fin (I.sort (· ≤ ·)).length → S) :
    ∀ _ : I, S :=
  fun q ↦ f ⟨(I.sort (· ≤ ·)).idxOf q.1,
    List.idxOf_lt_length_iff.mpr ((I.mem_sort (· ≤ ·)).mpr q.2)⟩

private lemma measurable_tupleToFinset (I : Finset ℚ≥0) :
    Measurable (tupleToFinset (S := S) I) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

/-- Finite-dimensional Markov kernel for the law of a rational-time Markov process on a finite
set of times `I : Finset ℚ≥0`. -/
private noncomputable def rationalFinsetKernel (p : {q : ℚ // 0 < q} → Kernel S S)
    (I : Finset ℚ≥0) : Kernel S (∀ _ : I, S) :=
  (tupleKernel p 0 (I.sort (· ≤ ·))).map (tupleToFinset I)

private instance instIsMarkovKernel_rationalFinsetKernel
    (p : {q : ℚ // 0 < q} → Kernel S S) [∀ q, IsMarkovKernel (p q)] (I : Finset ℚ≥0) :
    IsMarkovKernel (rationalFinsetKernel p I) :=
  Kernel.IsMarkovKernel.map _ (measurable_tupleToFinset I)

/-- The finite-dimensional distribution at times `I : Finset ℚ≥0` of the rational-time Markov
process with transition semigroup `p` started at `x : S`. -/
noncomputable def rationalFinsetLaw (p : {q : ℚ // 0 < q} → Kernel S S)
    (x : S) (I : Finset ℚ≥0) : Measure (∀ _ : I, S) :=
  rationalFinsetKernel p I x

/-- Every finite-dimensional marginal `rationalFinsetLaw p x I` is a probability measure. -/
instance isProbabilityMeasure_rationalFinsetLaw (p : {q : ℚ // 0 < q} → Kernel S S)
    [∀ q, IsMarkovKernel (p q)] (x : S) (I : Finset ℚ≥0) :
    IsProbabilityMeasure (rationalFinsetLaw p x I) := by
  unfold rationalFinsetLaw; infer_instance

/-- The finite-dimensional laws `rationalFinsetLaw p x` form a projective family of measures
whenever `p` satisfies the Chapman–Kolmogorov semigroup identity. -/
theorem isProjectiveMeasureFamily_rationalFinsetLaw {p : {q : ℚ // 0 < q} → Kernel S S}
    [∀ q, IsMarkovKernel (p q)]
    (hp_ck : ∀ q₁ q₂ : {q : ℚ // 0 < q},
      p q₁ ∘ₖ p q₂ = p ⟨q₁.1 + q₂.1, add_pos q₁.2 q₂.2⟩)
    (x : S) : IsProjectiveMeasureFamily (α := fun _ : ℚ≥0 ↦ S) (rationalFinsetLaw p x) := by
  intro I J hIJ
  have hsub : (J.sort (· ≤ ·)).Sublist (I.sort (· ≤ ·)) :=
    sublist_of_pairwise_lt (pairwise_lt_sort J) (pairwise_lt_sort I) fun a ha ↦
      (I.mem_sort (· ≤ ·)).mpr (hIJ ((J.mem_sort (· ≤ ·)).mp ha))
  have hcomm : Finset.restrict₂ (π := fun _ : ℚ≥0 ↦ S) hIJ ∘ tupleToFinset (S := S) I =
      tupleToFinset J ∘ idxProj hsub.subset := by
    ext f q; simp only [Function.comp_apply, Finset.restrict₂_def, tupleToFinset, idxProj]
    exact congrArg f (Fin.ext (by simp [List.getElem_idxOf]))
  have hmap : (rationalFinsetKernel p I).map (Finset.restrict₂ (π := fun _ : ℚ≥0 ↦ S) hIJ) =
      rationalFinsetKernel p J := by
    simp only [rationalFinsetKernel]
    rw [← Kernel.map_comp_right _ (measurable_tupleToFinset I) (Finset.measurable_restrict₂ hIJ),
      hcomm, Kernel.map_comp_right _ (measurable_idxProj _) (measurable_tupleToFinset J),
      tupleKernel_map_idxProj hp_ck hsub 0 (fun _ _ ↦ bot_le) (pairwise_lt_sort I)]
  have hmeas : Measurable (Finset.restrict₂ (π := fun _ : ℚ≥0 ↦ S) hIJ) :=
    Finset.measurable_restrict₂ hIJ
  change (rationalFinsetKernel p J) x =
    ((rationalFinsetKernel p I) x).map (Finset.restrict₂ (π := fun _ : ℚ≥0 ↦ S) hIJ)
  rw [← Kernel.map_apply _ hmeas, hmap]

/-- For every finite time set `I` and measurable event `A`, the finite-dimensional probability
`x ↦ rationalFinsetLaw p x I A` is measurable. -/
theorem measurable_rationalFinsetLaw_apply (p : {q : ℚ // 0 < q} → Kernel S S)
    (I : Finset ℚ≥0) {A : Set (∀ _ : I, S)} (hA : MeasurableSet A) :
    Measurable (fun x ↦ rationalFinsetLaw p x I A) :=
  Kernel.measurable_coe (rationalFinsetKernel p I) hA

/-- The natural σ-algebra on `ℚ≥0 → S` generated by coordinates at rational times `s ≤ q`. -/
@[instance_reducible]
def ratPastFilt (q : ℚ≥0) : MeasurableSpace (ℚ≥0 → S) :=
  ⨆ (s : ℚ≥0) (_ : s ≤ q), MeasurableSpace.comap (fun ω : ℚ≥0 → S ↦ ω s) ‹MeasurableSpace S›

/-- The past filtration `ratPastFilt` is monotone in `q : ℚ≥0`. -/
theorem ratPastFilt_mono : Monotone (ratPastFilt (S := S)) :=
  fun _ _ hq ↦ iSup₂_mono' fun s hs ↦ ⟨s, hs.trans hq, le_rfl⟩

/-- Every σ-algebra `ratPastFilt q` is contained in the product σ-algebra on `ℚ≥0 → S`. -/
theorem ratPastFilt_le (q : ℚ≥0) :
    ratPastFilt (S := S) q ≤ (inferInstance : MeasurableSpace (ℚ≥0 → S)) :=
  iSup₂_le fun s _ ↦ (measurable_pi_apply s).comap_le

/-- At time `0`, `ratPastFilt 0` is generated by the initial coordinate `ω ↦ ω 0`. -/
@[simp]
theorem ratPastFilt_zero :
    ratPastFilt (S := S) 0 =
      MeasurableSpace.comap (fun ω : ℚ≥0 → S ↦ ω 0) ‹MeasurableSpace S› :=
  le_antisymm (iSup₂_le fun _ hs ↦ (le_antisymm hs bot_le) ▸ le_rfl)
    (le_iSup₂_of_le 0 le_rfl le_rfl)

/-- Append one coordinate at the end of a tuple indexed by `Fin l.length`. -/
private def snocList {l : List ℚ≥0} {u : ℚ≥0} (f : Fin l.length → S) (y : S) :
    Fin (l ++ [u]).length → S :=
  fun i ↦ if h : i.1 < l.length then f ⟨i.1, h⟩ else y

private lemma measurable_snocList {l : List ℚ≥0} {u : ℚ≥0} :
    Measurable (fun z : (Fin l.length → S) × S ↦ snocList (u := u) z.1 z.2) := by
  refine Measurable.of_eval fun i ↦ ?_
  dsimp [snocList]; split_ifs with h
  · exact (measurable_pi_apply (⟨i.1, h⟩ : Fin l.length)).comp measurable_fst
  · exact measurable_snd

omit [MeasurableSpace S] in
private lemma snocList_finCons {t u : ℚ≥0} {ts : List ℚ≥0} (y : S) (f : Fin ts.length → S)
    (z : S) :
    snocList (l := t :: ts) (u := u) (Fin.cons (α := fun _ ↦ S) y f) z =
      Fin.cons (α := fun _ ↦ S) y (snocList (l := ts) (u := u) f z) := by
  ext i; refine Fin.cases (by simp [snocList]) (fun j ↦ ?_) i
  simp only [snocList, List.length_cons, Fin.val_succ, Nat.add_lt_add_iff_right, Fin.cons_succ]
  split_ifs with h <;> rfl

/-- Appending one future time `u` to a nonempty list `l` extends `tupleKernel` by one
Markov transition from the last time in `l` to `u`. -/
private lemma tupleKernel_append_singleton (p : {q : ℚ // 0 < q} → Kernel S S)
    [∀ q, IsMarkovKernel (p q)] (t₀ u : ℚ≥0) :
    ∀ (l : List ℚ≥0) (hl : l ≠ []),
      tupleKernel p t₀ (l ++ [u]) =
        (tupleKernel p t₀ l ⊗ₖ
          Kernel.prodMkLeft S
            ((stepKernel p (l.getLast hl) u).comap
              (fun f : Fin l.length → S ↦
                f ⟨l.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hl) one_pos⟩)
              (measurable_pi_apply _))).map (fun z ↦ snocList z.1 z.2)
  | [], hl => absurd rfl hl
  | [t], _ => by
    ext x A hA
    rw [Kernel.map_apply' _ measurable_snocList _ hA,
      Kernel.compProd_apply (measurable_snocList hA)]
    simp only [List.singleton_append, List.getLast_singleton] at hA ⊢
    change ((tupleKernel p t₀ [t, u]) x) A = _
    simp only [tupleKernel]
    erw [Kernel.map_apply' _ measurable_finCons _ hA, Kernel.compProd_apply (measurable_finCons hA)]
    have hmeas_int : Measurable (fun f : Fin 1 → S ↦ stepKernel p t u (f ⟨0, by simp⟩)
        (Prod.mk f ⁻¹' (fun z ↦ snocList (l := [t]) (u := u) z.1 z.2) ⁻¹' A)) := by
      simpa [Kernel.comap_apply] using Kernel.measurable_kernel_prodMk_left
        (κ := (stepKernel p t u).comap (fun g : Fin 1 → S ↦ g ⟨0, by simp⟩) (measurable_pi_apply _))
        (measurable_snocList hA)
    simp only [Kernel.prodMkLeft_apply, Kernel.comap_apply, List.length_singleton, Nat.sub_self]
    rw [Kernel.map_apply _ measurable_finCons]
    erw [lintegral_map hmeas_int measurable_finCons]
    rw [Kernel.compProd_apply_eq_compProd_sectR]
    erw [Measure.lintegral_compProd (hmeas_int.comp measurable_finCons)]
    congr 1 with y
    simp only [Kernel.sectR_prodMkLeft, Kernel.deterministic_apply, lintegral_dirac]
    erw [Kernel.map_apply' _ measurable_finCons _ (measurable_prodMk_left (measurable_finCons hA)),
      Kernel.compProd_apply (measurable_finCons (measurable_prodMk_left (measurable_finCons hA)))]
    have hpre_eq : ∀ z : S,
        (Fin.elim0 : Fin 0 → S) ∈
          Prod.mk z ⁻¹' (fun w : S × (Fin 0 → S) ↦ Fin.cons (α := fun _ ↦ S) w.1 w.2) ⁻¹'
            (Prod.mk y ⁻¹' (fun w : S × (Fin 1 → S) ↦ Fin.cons (α := fun _ ↦ S) w.1 w.2) ⁻¹' A) ↔
        z ∈ Prod.mk (Fin.cons (α := fun _ ↦ S) y Fin.elim0) ⁻¹'
          (fun w ↦ snocList (l := [t]) (u := u) w.1 w.2) ⁻¹' A := fun z ↦ by
      have heq : Fin.cons (α := fun _ ↦ S) y (Fin.cons (α := fun _ ↦ S) z Fin.elim0) =
          snocList (l := [t]) (u := u) (Fin.cons (α := fun _ ↦ S) y Fin.elim0) z := by
        ext i; fin_cases i <;> simp [snocList]
      simp [Set.mem_preimage, heq]
    simp only [Kernel.prodMkLeft_apply, Kernel.deterministic_apply,
      Measure.dirac_apply' _ (measurable_prodMk_left
        (measurable_finCons (measurable_prodMk_left (measurable_finCons hA))))]
    trans (∫⁻ b, (Prod.mk (Fin.cons (α := fun _ ↦ S) y Fin.elim0) ⁻¹'
        (fun w ↦ snocList (l := [t]) (u := u) w.1 w.2) ⁻¹' A).indicator 1 b ∂(stepKernel p t u y))
    · congr 1 with b; simp only [Set.indicator, Pi.one_apply]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ((hpre_eq b).mp h1) h2
      · exact absurd ((hpre_eq b).mpr h2) h1
      · rfl
    · erw [lintegral_indicator_one (measurable_prodMk_left (measurable_snocList hA))]; rfl
  | t :: t' :: ts, hl => by
    have hl' : t' :: ts ≠ [] := List.cons_ne_nil t' ts
    have ih := tupleKernel_append_singleton p t u (t' :: ts) hl'
    ext x A hA
    rw [Kernel.map_apply' _ measurable_snocList _ hA,
      Kernel.compProd_apply (measurable_snocList hA)]
    have hA' : MeasurableSet (A : Set (Fin (t :: ((t' :: ts) ++ [u])).length → S)) := hA
    conv_lhs =>
      change ((tupleKernel p t₀ (t :: ((t' :: ts) ++ [u]))) x) A
      simp only [tupleKernel]
      erw [Kernel.map_apply' _ measurable_finCons _ hA',
        Kernel.compProd_apply (measurable_finCons hA')]
    have hmeas_outer : Measurable (fun f : Fin (t :: t' :: ts).length → S ↦
        stepKernel p ((t :: t' :: ts).getLast hl) u
          (f ⟨(t :: t' :: ts).length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hl) one_pos⟩)
          (Prod.mk f ⁻¹' (fun z ↦ snocList z.1 z.2) ⁻¹' A)) := by
      simpa [Kernel.comap_apply] using Kernel.measurable_kernel_prodMk_left
        (κ := (stepKernel p ((t :: t' :: ts).getLast hl) u).comap
          (fun g : Fin (t :: t' :: ts).length → S ↦
            g ⟨(t :: t' :: ts).length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hl) one_pos⟩)
          (measurable_pi_apply _)) (measurable_snocList hA)
    conv_rhs => simp only [tupleKernel, Kernel.prodMkLeft_apply, Kernel.comap_apply]
    rw [Kernel.map_apply _ measurable_finCons, lintegral_map hmeas_outer measurable_finCons,
      Kernel.compProd_apply_eq_compProd_sectR]
    erw [Measure.lintegral_compProd (hmeas_outer.comp measurable_finCons)]
    congr 1 with y
    simp only [Kernel.prodMkLeft_apply, Kernel.sectR_prodMkLeft]
    have hA_y : MeasurableSet (Prod.mk y ⁻¹' (fun w : S × (Fin ((t' :: ts) ++ [u]).length → S) ↦
        Fin.cons (α := fun _ ↦ S) w.1 w.2) ⁻¹' A) := measurable_prodMk_left (measurable_finCons hA')
    rw [ih]
    erw [Kernel.map_apply' _ measurable_snocList _ hA_y,
      Kernel.compProd_apply (measurable_snocList hA_y)]
    congr 1 with f
    simp only [Kernel.prodMkLeft_apply, Kernel.comap_apply, Function.comp_apply,
      List.getLast_cons hl']
    have hidx : (⟨(t :: t' :: ts).length - 1,
        Nat.sub_lt (List.length_pos_of_ne_nil hl) one_pos⟩ : Fin (t :: t' :: ts).length) =
        (⟨(t' :: ts).length - 1,
          Nat.sub_lt (List.length_pos_of_ne_nil hl') one_pos⟩ : Fin (t' :: ts).length).succ := by
      ext; simp
    rw [hidx, Fin.cons_succ]
    congr 1; ext z; simp only [Set.mem_preimage, snocList_finCons]

private lemma tupleKernel_congr (p : {q : ℚ // 0 < q} → Kernel S S)
    (t₀ : ℚ≥0) {l₁ l₂ : List ℚ≥0} (h : l₁ = l₂) (x : S) (A : Set (Fin l₁.length → S)) :
    tupleKernel p t₀ l₁ x A =
      tupleKernel p t₀ l₂ x
        ((fun f : Fin l₂.length → S ↦ f ∘ Fin.cast (congrArg List.length h)) ⁻¹' A) := by
  subst h; rfl

end FiniteDimensional

section PathMeasure

variable {S : Type u} [MeasurableSpace S] [StandardBorelSpace S]
  (p : {q : ℚ // 0 < q} → Kernel S S) [∀ q, IsMarkovKernel (p q)]
  (hp_ck : ∀ q₁ q₂ : {q : ℚ // 0 < q},
    p q₁ ∘ₖ p q₂ = p ⟨q₁.1 + q₂.1, add_pos q₁.2 q₂.2⟩)

/-- The Kolmogorov path measure on `ℚ≥0 → S` associated with a Markov transition semigroup `p`
started at `x : S`. -/
noncomputable def rationalPathMeasure (x : S) : Measure (ℚ≥0 → S) :=
  let _ : TopologicalSpace S := StandardBorelSpace.polish.choose
  have : BorelSpace S := StandardBorelSpace.polish.choose_spec.1
  have : PolishSpace S := StandardBorelSpace.polish.choose_spec.2
  MeasureTheory.projectiveLimit (rationalFinsetLaw p x)
    (isProjectiveMeasureFamily_rationalFinsetLaw hp_ck x)

/-- `rationalPathMeasure p hp_ck x` is a probability measure on `ℚ≥0 → S`. -/
instance isProbabilityMeasure_rationalPathMeasure (x : S) :
    IsProbabilityMeasure (rationalPathMeasure p hp_ck x) := by
  let _ : TopologicalSpace S := StandardBorelSpace.polish.choose
  have : BorelSpace S := StandardBorelSpace.polish.choose_spec.1
  have : PolishSpace S := StandardBorelSpace.polish.choose_spec.2
  unfold rationalPathMeasure; infer_instance

/-- `rationalPathMeasure p hp_ck x` is the projective limit of `rationalFinsetLaw p x`. -/
theorem isProjectiveLimit_rationalPathMeasure (x : S) :
    IsProjectiveLimit (rationalPathMeasure p hp_ck x) (rationalFinsetLaw p x) := by
  let _ : TopologicalSpace S := StandardBorelSpace.polish.choose
  have : BorelSpace S := StandardBorelSpace.polish.choose_spec.1
  have : PolishSpace S := StandardBorelSpace.polish.choose_spec.2
  exact MeasureTheory.isProjectiveLimit_projectiveLimit
    (isProjectiveMeasureFamily_rationalFinsetLaw hp_ck x)

/-- Restricting `rationalPathMeasure p hp_ck x` to a finite time set `I` recovers
`rationalFinsetLaw p x I`. -/
@[simp]
theorem rationalPathMeasure_map_restrict (x : S) (I : Finset ℚ≥0) :
    (rationalPathMeasure p hp_ck x).map (Finset.restrict (π := fun _ : ℚ≥0 ↦ S) I) =
      rationalFinsetLaw p x I :=
  isProjectiveLimit_rationalPathMeasure p hp_ck x I

/-- For every measurable path event `A`, the map `x ↦ rationalPathMeasure p hp_ck x A` is
measurable. -/
theorem measurable_rationalPathMeasure_apply {A : Set (ℚ≥0 → S)} (hA : MeasurableSet A) :
    Measurable (fun x ↦ rationalPathMeasure p hp_ck x A) := by
  induction A, hA using MeasurableSpace.induction_on_inter
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders with
  | empty => simp [measurable_const]
  | basic s hs =>
    obtain ⟨I, E, hE, rfl⟩ := (mem_measurableCylinders s).mp hs
    have heq : (fun x ↦ rationalPathMeasure p hp_ck x (cylinder I E)) =
        fun x ↦ rationalFinsetLaw p x I E :=
      funext fun x ↦ (isProjectiveLimit_rationalPathMeasure p hp_ck x).measure_cylinder I hE
    rw [heq]; exact measurable_rationalFinsetLaw_apply p I hE
  | compl s hs ih =>
    have heq : (fun x ↦ rationalPathMeasure p hp_ck x sᶜ) =
        fun x ↦ 1 - rationalPathMeasure p hp_ck x s :=
      funext fun x ↦ by rw [measure_compl hs (measure_ne_top _ _), measure_univ]
    rw [heq]; exact measurable_const.sub ih
  | iUnion f hdisj hf ih =>
    have heq : (fun x ↦ rationalPathMeasure p hp_ck x (⋃ n, f n)) =
        fun x ↦ ⨆ N : ℕ, ∑ i ∈ Finset.range N, rationalPathMeasure p hp_ck x (f i) :=
      funext fun x ↦ by rw [measure_iUnion hdisj hf, ENNReal.tsum_eq_iSup_nat]
    rw [heq]; exact Measurable.iSup fun N ↦ Finset.measurable_fun_sum _ fun i _ ↦ ih i

private lemma rationalPathMeasure_map_eval_nnrat (x : S) (q : ℚ≥0) :
    (rationalPathMeasure p hp_ck x).map (fun ω ↦ ω q) = stepKernel p 0 q x := by
  have hmap : ((rationalPathMeasure p hp_ck x).map (Finset.restrict (π := fun _ : ℚ≥0 ↦ S) {q})).map
      (fun f : ∀ _ : ({q} : Finset ℚ≥0), S ↦ f ⟨q, Finset.mem_singleton_self q⟩) =
      (rationalPathMeasure p hp_ck x).map (fun ω ↦ ω q) :=
    Measure.map_map (measurable_pi_apply _) (Finset.measurable_restrict {q})
  rw [← hmap, isProjectiveLimit_rationalPathMeasure p hp_ck x {q}]
  change ((rationalFinsetKernel p {q}) x).map _ = stepKernel p 0 q x
  rw [← Kernel.map_apply _ (measurable_pi_apply _)]
  have hker : (rationalFinsetKernel p {q}).map
      (fun f : ∀ _ : ({q} : Finset ℚ≥0), S ↦ f ⟨q, Finset.mem_singleton_self q⟩) =
      stepKernel p 0 q := by
    ext y A hA
    have hsort : ({q} : Finset ℚ≥0).sort (· ≤ ·) = [q] := Finset.sort_singleton (· ≤ ·) q
    simp only [rationalFinsetKernel]
    rw [Kernel.map_apply' _ (measurable_pi_apply _) _ hA,
      Kernel.map_apply' _ (measurable_tupleToFinset {q}) _ (measurable_pi_apply _ hA),
      tupleKernel_congr p 0 hsort]
    have hpre_eq : (fun f : Fin [q].length → S ↦ f ∘ Fin.cast (congrArg List.length hsort)) ⁻¹'
        (tupleToFinset {q} ⁻¹'
          ((fun f : ∀ _ : ({q} : Finset ℚ≥0), S ↦ f ⟨q, Finset.mem_singleton_self q⟩) ⁻¹' A)) =
        (fun f : Fin [q].length → S ↦ f 0) ⁻¹' A := by
      ext f; simp only [Set.mem_preimage, tupleToFinset, Function.comp_apply]
      rw [show Fin.cast (congrArg List.length hsort)
          ⟨(({q} : Finset ℚ≥0).sort (· ≤ ·)).idxOf q,
            List.idxOf_lt_length_iff.mpr ((({q} : Finset ℚ≥0).mem_sort (· ≤ ·)).mpr
              (Finset.mem_singleton_self q))⟩ = (0 : Fin [q].length) from Fin.ext (by simp [hsort])]
    rw [hpre_eq]; simp only [tupleKernel]
    erw [Kernel.map_apply' _ measurable_finCons _ (measurable_pi_apply 0 hA),
      Kernel.compProd_apply (measurable_finCons (measurable_pi_apply 0 hA))]
    simp only [Kernel.prodMkLeft_apply, Kernel.deterministic_apply]
    trans (∫⁻ b, A.indicator 1 b ∂(stepKernel p 0 q y))
    · congr 1 with b
      erw [Measure.dirac_apply' _ (measurable_prodMk_left
        (measurable_finCons (measurable_pi_apply 0 hA)))]
      simp only [Set.indicator, Set.mem_preimage, Pi.one_apply, Fin.cons_zero]; rfl
    · exact lintegral_indicator_one hA
  rw [hker]

/-- Under `rationalPathMeasure p hp_ck x`, the path starts at `x` almost surely. -/
theorem rationalPathMeasure_eval_zero_ae (x : S) :
    ∀ᵐ ω ∂(rationalPathMeasure p hp_ck x), ω 0 = x := by
  rw [ae_iff]
  have hmeas : MeasurableSet ({x}ᶜ : Set S) := (measurableSet_singleton x).compl
  change rationalPathMeasure p hp_ck x ((fun ω : ℚ≥0 → S ↦ ω 0) ⁻¹' {x}ᶜ) = 0
  rw [← Measure.map_apply (measurable_pi_apply 0) hmeas,
    rationalPathMeasure_map_eval_nnrat p hp_ck x 0, stepKernel_self, Kernel.id_apply,
    Measure.dirac_apply' _ hmeas]
  simp

/-- For every positive rational time `q`, the marginal of `rationalPathMeasure p hp_ck x` at `q`
equals `p q x`. -/
theorem rationalPathMeasure_map_eval (x : S) (q : {q : ℚ // 0 < q}) :
    (rationalPathMeasure p hp_ck x).map (fun ω ↦ ω ⟨q.1, q.2.le⟩) = p q x := by
  rw [rationalPathMeasure_map_eval_nnrat p hp_ck x ⟨q.1, q.2.le⟩,
    stepKernel_of_lt p (show (0 : ℚ≥0) < ⟨q.1, q.2.le⟩ from q.2)]
  congr 2; ext; simp

private lemma sort_insert_of_lt {J : Finset ℚ≥0} {u : ℚ≥0} (hu : ∀ s ∈ J, s < u) :
    (insert u J).sort (· ≤ ·) = J.sort (· ≤ ·) ++ [u] := by
  have h2 : (J.sort (· ≤ ·) ++ [u]).Pairwise (· < ·) := List.pairwise_append.mpr
    ⟨pairwise_lt_sort J, List.pairwise_singleton _ _, fun a ha b hb ↦ by
      rcases List.mem_singleton.mp hb with rfl; exact hu a ((J.mem_sort (· ≤ ·)).mp ha)⟩
  have hmem : ∀ a, a ∈ (insert u J).sort (· ≤ ·) ↔ a ∈ J.sort (· ≤ ·) ++ [u] := fun a ↦ by
    simp [Finset.mem_sort, or_comm]
  exact List.Sublist.antisymm
    (sublist_of_pairwise_lt (pairwise_lt_sort _) h2 fun a ha ↦ (hmem a).mp ha)
    (sublist_of_pairwise_lt h2 (pairwise_lt_sort _) fun a ha ↦ (hmem a).mpr ha)

private lemma getLast_sort_eq {J : Finset ℚ≥0} {q : ℚ≥0} (hq : q ∈ J) (hmax : ∀ s ∈ J, s ≤ q)
    (hl : J.sort (· ≤ ·) ≠ []) : (J.sort (· ≤ ·)).getLast hl = q := by
  refine le_antisymm (hmax _ ((J.mem_sort (· ≤ ·)).mp (List.getLast_mem hl))) ?_
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ((J.mem_sort (· ≤ ·)).mpr hq)
  rw [List.getLast_eq_getElem hl, ← hget]
  rcases (Nat.le_sub_one_of_lt hi).eq_or_lt with heq | hlt
  · simp [heq]
  · exact List.pairwise_iff_getElem.mp (J.pairwise_sort (· ≤ ·)) i ((J.sort (· ≤ ·)).length - 1)
      hi (Nat.sub_lt (List.length_pos_of_ne_nil hl) one_pos) hlt

private lemma rationalPathMeasure_markov_cylinder (x : S) (q : ℚ≥0) (r : {r : ℚ // 0 < r})
    (I : Finset ℚ≥0) (hI : ∀ s ∈ I, s ≤ q) {E : Set (∀ _ : I, S)} (hE : MeasurableSet E)
    {A : Set S} (hA : MeasurableSet A) :
    rationalPathMeasure p hp_ck x (cylinder I E ∩ {ω | ω (q + ⟨r.1, r.2.le⟩) ∈ A}) =
      ∫⁻ ω in cylinder I E, p r (ω q) A ∂(rationalPathMeasure p hp_ck x) := by
  let r' : ℚ≥0 := ⟨r.1, r.2.le⟩
  let u : ℚ≥0 := q + r'
  have hqu : q < u := lt_add_of_pos_right q (show (0 : ℚ≥0) < r' from r.2)
  let J : Finset ℚ≥0 := insert q I
  have hJ_le : ∀ s ∈ J, s ≤ q := fun s hs ↦
    (Finset.mem_insert.mp hs).elim (fun h ↦ h ▸ le_rfl) (hI s)
  have hJ_lt : ∀ s ∈ J, s < u := fun s hs ↦ (hJ_le s hs).trans_lt hqu
  have hIJ : I ⊆ J := Finset.subset_insert q I
  let E' : Set (∀ _ : J, S) := Finset.restrict₂ (π := fun _ : ℚ≥0 ↦ S) hIJ ⁻¹' E
  have hE' : MeasurableSet E' := Finset.measurable_restrict₂ hIJ hE
  have hcyl_eq : cylinder (α := fun _ : ℚ≥0 ↦ S) I E = cylinder (α := fun _ : ℚ≥0 ↦ S) J E' := rfl
  let K : Finset ℚ≥0 := insert u J
  have hJK : J ⊆ K := Finset.subset_insert u J
  let D : Set (∀ _ : K, S) :=
    Finset.restrict₂ (π := fun _ : ℚ≥0 ↦ S) hJK ⁻¹' E' ∩ {g | g ⟨u, Finset.mem_insert_self u J⟩ ∈ A}
  have hD : MeasurableSet D :=
    (Finset.measurable_restrict₂ hJK hE').inter (measurable_pi_apply _ hA)
  have hLHS_set : cylinder (α := fun _ : ℚ≥0 ↦ S) I E ∩ {ω | ω u ∈ A} =
      cylinder (α := fun _ : ℚ≥0 ↦ S) K D := by rw [hcyl_eq]; rfl
  rw [hLHS_set, hcyl_eq, (isProjectiveLimit_rationalPathMeasure p hp_ck x).measure_cylinder K hD]
  have hRHS : ∫⁻ ω in cylinder (α := fun _ : ℚ≥0 ↦ S) J E',
        p r (ω q) A ∂(rationalPathMeasure p hp_ck x) =
      ∫⁻ f in E', p r (f ⟨q, Finset.mem_insert_self q I⟩) A ∂(rationalFinsetLaw p x J) := by
    have hmeas_g : Measurable (fun f : ∀ _ : J, S ↦ p r (f ⟨q, Finset.mem_insert_self q I⟩) A) :=
      (Kernel.measurable_coe (p r) hA).comp (measurable_pi_apply _)
    rw [← isProjectiveLimit_rationalPathMeasure p hp_ck x J,
      setLIntegral_map hE' hmeas_g (Finset.measurable_restrict J)]; rfl
  rw [hRHS]
  have hl_ne : J.sort (· ≤ ·) ≠ [] := fun hnil ↦ by
    have hmem : q ∈ J.sort (· ≤ ·) := (J.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_self q I)
    simp [hnil] at hmem
  have hsortK : K.sort (· ≤ ·) = J.sort (· ≤ ·) ++ [u] := sort_insert_of_lt hJ_lt
  have hlast : (J.sort (· ≤ ·)).getLast hl_ne = q :=
    getLast_sort_eq (Finset.mem_insert_self q I) hJ_le hl_ne
  have hstep : stepKernel p ((J.sort (· ≤ ·)).getLast hl_ne) u = p r := by
    rw [hlast, stepKernel_of_lt p hqu]; congr 1; ext; change (q : ℚ) + r.1 - (q : ℚ) = r.1; ring
  have hidx_q : (J.sort (· ≤ ·)).idxOf q = (J.sort (· ≤ ·)).length - 1 := by
    have hlen : (J.sort (· ≤ ·)).length - 1 < (J.sort (· ≤ ·)).length :=
      Nat.sub_lt (List.length_pos_of_ne_nil hl_ne) one_pos
    rw [show q = (J.sort (· ≤ ·))[(J.sort (· ≤ ·)).length - 1] by
      rw [← List.getLast_eq_getElem hl_ne, hlast]]
    exact (J.sort_nodup (· ≤ ·)).idxOf_getElem _ hlen
  have hres_eq : ∀ (f : Fin (J.sort (· ≤ ·)).length → S) (z : S),
      Finset.restrict₂ (π := fun _ : ℚ≥0 ↦ S) hJK
        (tupleToFinset K (snocList (u := u) f z ∘ Fin.cast (congrArg List.length hsortK))) =
        tupleToFinset J f := fun f z ↦ by
    ext s; simp only [Finset.restrict₂_def, tupleToFinset, Function.comp_apply, snocList,
      Fin.val_cast]
    have hs_mem : s.1 ∈ J.sort (· ≤ ·) := (J.mem_sort (· ≤ ·)).mpr s.2
    have hidx_eq : (K.sort (· ≤ ·)).idxOf s.1 = (J.sort (· ≤ ·)).idxOf s.1 := by
      rw [hsortK, List.idxOf_append_of_mem hs_mem]
    have hlt : (K.sort (· ≤ ·)).idxOf s.1 < (J.sort (· ≤ ·)).length :=
      hidx_eq ▸ List.idxOf_lt_length_iff.mpr hs_mem
    simp only [hlt, ↓reduceDIte]; exact congrArg f (Fin.ext hidx_eq)
  have heval_u : ∀ (f : Fin (J.sort (· ≤ ·)).length → S) (z : S),
      tupleToFinset K (snocList (u := u) f z ∘ Fin.cast (congrArg List.length hsortK))
        ⟨u, Finset.mem_insert_self u J⟩ = z := fun f z ↦ by
    simp only [tupleToFinset, Function.comp_apply, snocList, Fin.val_cast]
    have hu_not_mem : u ∉ J.sort (· ≤ ·) := fun hm ↦ (hJ_lt u ((J.mem_sort (· ≤ ·)).mp hm)).false
    have hnotlt : ¬(K.sort (· ≤ ·)).idxOf u < (J.sort (· ≤ ·)).length := by
      rw [hsortK, List.idxOf_append_of_notMem hu_not_mem]; simp
    simp only [hnotlt, ↓reduceDIte]
  have hD_pre : ∀ (f : Fin (J.sort (· ≤ ·)).length → S) (z : S),
      tupleToFinset K (snocList (u := u) f z ∘ Fin.cast (congrArg List.length hsortK)) ∈ D ↔
        tupleToFinset J f ∈ E' ∧ z ∈ A := fun f z ↦ by
    simp only [D, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, hres_eq, heval_u]
  change (rationalFinsetKernel p K x) D =
    ∫⁻ f in E', p r (f ⟨q, Finset.mem_insert_self q I⟩) A ∂(rationalFinsetKernel p J x)
  simp only [rationalFinsetKernel]
  rw [Kernel.map_apply' _ (measurable_tupleToFinset K) _ hD, tupleKernel_congr p 0 hsortK,
    tupleKernel_append_singleton p 0 u (J.sort (· ≤ ·)) hl_ne]
  have hD_pre_meas : MeasurableSet ((fun h : Fin (J.sort (· ≤ ·) ++ [u]).length → S ↦
      h ∘ Fin.cast (congrArg List.length hsortK)) ⁻¹' (tupleToFinset K ⁻¹' D)) :=
    (Measurable.of_eval fun _ ↦ measurable_pi_apply _) (measurable_tupleToFinset K hD)
  rw [Kernel.map_apply' _ measurable_snocList _ hD_pre_meas,
    Kernel.compProd_apply (measurable_snocList hD_pre_meas)]
  have hRHS_rew : ∫⁻ f in E', p r (f ⟨q, Finset.mem_insert_self q I⟩) A ∂
      ((tupleKernel p 0 (J.sort (· ≤ ·))).map (tupleToFinset J) x) =
      ∫⁻ f, (tupleToFinset J ⁻¹' E').indicator
        (fun g ↦ p r (tupleToFinset J g ⟨q, Finset.mem_insert_self q I⟩) A) f ∂
        (tupleKernel p 0 (J.sort (· ≤ ·)) x) := by
    have hmeas_int : Measurable (fun f : ∀ _ : J, S ↦ p r (f ⟨q, Finset.mem_insert_self q I⟩) A) :=
      (Kernel.measurable_coe (p r) hA).comp (measurable_pi_apply _)
    rw [Kernel.map_apply _ (measurable_tupleToFinset J),
      setLIntegral_map hE' hmeas_int (measurable_tupleToFinset J),
      ← lintegral_indicator (measurable_tupleToFinset J hE')]
  rw [hRHS_rew]; congr 1 with f
  simp only [Kernel.prodMkLeft_apply, Kernel.comap_apply, hstep]
  by_cases hf : tupleToFinset J f ∈ E'
  · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hf), show Prod.mk f ⁻¹'
        (fun z ↦ snocList (u := u) z.1 z.2) ⁻¹'
        ((fun h ↦ h ∘ Fin.cast (congrArg List.length hsortK)) ⁻¹' (tupleToFinset K ⁻¹' D)) = A
        from Set.ext fun z ↦ by simp only [Set.mem_preimage, hD_pre, hf, true_and]]
    congr 2; exact congrArg f (Fin.ext hidx_q.symm)
  · rw [Set.indicator_of_notMem (show f ∉ tupleToFinset J ⁻¹' E' from hf), show Prod.mk f ⁻¹'
        (fun z ↦ snocList (u := u) z.1 z.2) ⁻¹'
        ((fun h ↦ h ∘ Fin.cast (congrArg List.length hsortK)) ⁻¹' (tupleToFinset K ⁻¹' D)) = ∅
        from Set.ext fun z ↦ by
          simp only [Set.mem_preimage, hD_pre, hf, false_and, Set.mem_empty_iff_false],
      measure_empty]

/-- Finite-time Markov property of `rationalPathMeasure p hp_ck x` with respect to `ratPastFilt`. -/
theorem rationalPathMeasure_markov (x : S) (q : ℚ≥0) (r : {r : ℚ // 0 < r})
    {B : Set (ℚ≥0 → S)} (hB : MeasurableSet[ratPastFilt q] B)
    {A : Set S} (hA : MeasurableSet A) :
    rationalPathMeasure p hp_ck x (B ∩ {ω | ω (q + ⟨r.1, r.2.le⟩) ∈ A}) =
      ∫⁻ ω in B, p r (ω q) A ∂(rationalPathMeasure p hp_ck x) := by
  let μ := rationalPathMeasure p hp_ck x
  let u : ℚ≥0 := q + ⟨r.1, r.2.le⟩
  let C : Set (Set (ℚ≥0 → S)) :=
    {s | ∃ (I : Finset ℚ≥0) (E : Set (∀ _ : I, S)),
      (∀ t ∈ I, t ≤ q) ∧ MeasurableSet E ∧ s = cylinder I E}
  have hgen : ratPastFilt (S := S) q = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · refine iSup₂_le fun s hs ↦ ?_
      rintro _ ⟨U, hU, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨{s}, (fun f : ∀ _ : ({s} : Finset ℚ≥0), S ↦ f ⟨s, Finset.mem_singleton_self s⟩) ⁻¹' U,
          fun t ht ↦ (Finset.mem_singleton.mp ht) ▸ hs, measurable_pi_apply _ hU, rfl⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨I, E, hI, hE, rfl⟩
      exact (@Measurable.of_eval _ _ _ (ratPastFilt q) _ _ fun s ↦
        Measurable.mono (comap_measurable _) (le_iSup₂_of_le s.1 (hI s.1 s.2) le_rfl) le_rfl) hE
  have hpi : IsPiSystem C := by
    rintro _ ⟨I₁, E₁, hI₁, hE₁, rfl⟩ _ ⟨I₂, E₂, hI₂, hE₂, rfl⟩ _
    classical
    exact ⟨I₁ ∪ I₂,
      Finset.restrict₂ (π := fun _ : ℚ≥0 ↦ S) Finset.subset_union_left ⁻¹' E₁ ∩
        Finset.restrict₂ (π := fun _ : ℚ≥0 ↦ S) Finset.subset_union_right ⁻¹' E₂,
      fun t ht ↦ (Finset.mem_union.mp ht).elim (hI₁ t) (hI₂ t),
      (Finset.measurable_restrict₂ _ hE₁).inter (Finset.measurable_restrict₂ _ hE₂), rfl⟩
  have huniv_eq : μ (Set.univ ∩ {ω | ω u ∈ A}) = ∫⁻ ω in Set.univ, p r (ω q) A ∂μ := by
    simpa [cylinder_univ] using rationalPathMeasure_markov_cylinder p hp_ck x q r ∅
      (fun _ h ↦ absurd h (Finset.notMem_empty _)) MeasurableSet.univ hA
  have hA_meas : MeasurableSet {ω : ℚ≥0 → S | ω u ∈ A} := measurable_pi_apply _ hA
  induction B, hB using MeasurableSpace.induction_on_inter hgen hpi with
  | empty => simp
  | basic s hs =>
    obtain ⟨I, E, hI, hE, rfl⟩ := hs
    exact rationalPathMeasure_markov_cylinder p hp_ck x q r I hI hE hA
  | compl s hs ih =>
    have hs' : MeasurableSet s := ratPastFilt_le q s hs
    have hLHS_add : μ (sᶜ ∩ {ω | ω u ∈ A}) + μ (s ∩ {ω | ω u ∈ A}) =
        μ (Set.univ ∩ {ω | ω u ∈ A}) := by
      rw [← measure_union (Disjoint.mono Set.inter_subset_left Set.inter_subset_left
        disjoint_compl_left) (hs'.inter hA_meas),
        ← Set.union_inter_distrib_right, Set.compl_union_self]
    have hRHS_add : (∫⁻ ω in sᶜ, p r (ω q) A ∂μ) + (∫⁻ ω in s, p r (ω q) A ∂μ) =
        ∫⁻ ω in Set.univ, p r (ω q) A ∂μ := by
      rw [← lintegral_union hs' disjoint_compl_left, Set.compl_union_self]
    rw [← huniv_eq, ← hLHS_add, ih] at hRHS_add
    exact (ENNReal.add_left_inj (ih ▸ measure_ne_top μ _)).mp hRHS_add.symm
  | iUnion f hdisj hf ih =>
    have hf' : ∀ n, MeasurableSet (f n) := fun n ↦ ratPastFilt_le q (f n) (hf n)
    rw [Set.iUnion_inter, measure_iUnion (fun i j hij ↦
        (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left)
        (fun n ↦ (hf' n).inter hA_meas), lintegral_iUnion hf' hdisj]
    exact tsum_congr ih

private lemma rationalPathMeasure_markov_lintegral (x : S) (q : ℚ≥0) (r : {r : ℚ // 0 < r})
    {B : Set (ℚ≥0 → S)} (hB : MeasurableSet[ratPastFilt q] B)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in B, f (ω (q + ⟨r.1, r.2.le⟩)) ∂(rationalPathMeasure p hp_ck x) =
      ∫⁻ ω in B, (∫⁻ z, f z ∂(p r (ω q))) ∂(rationalPathMeasure p hp_ck x) := by
  let μ := rationalPathMeasure p hp_ck x
  let u : ℚ≥0 := q + ⟨r.1, r.2.le⟩
  refine Measurable.ennreal_induction
    (motive := fun g ↦ ∫⁻ ω in B, g (ω u) ∂μ = ∫⁻ ω in B, (∫⁻ z, g z ∂(p r (ω q))) ∂μ)
    ?_ ?_ ?_ hf
  · intro c A hA
    have hAu : MeasurableSet ((fun ω : ℚ≥0 → S ↦ ω u) ⁻¹' A) := measurable_pi_apply u hA
    have hset : (fun ω : ℚ≥0 → S ↦ A.indicator (fun _ ↦ c) (ω u)) =
        ((fun ω : ℚ≥0 → S ↦ ω u) ⁻¹' A).indicator (fun _ ↦ c) :=
      funext fun ω ↦ by by_cases h : ω u ∈ A <;> simp [h]
    have hL : ∫⁻ ω in B, A.indicator (fun _ ↦ c) (ω u) ∂μ = c * μ (B ∩ {ω | ω u ∈ A}) := by
      rw [hset, lintegral_indicator hAu, lintegral_const, Measure.restrict_restrict hAu,
        Measure.restrict_apply_univ, Set.inter_comm]; rfl
    have hR : ∀ ω : ℚ≥0 → S, ∫⁻ z, A.indicator (fun _ ↦ c) z ∂(p r (ω q)) = c * p r (ω q) A :=
      fun ω ↦ by rw [lintegral_indicator hA, lintegral_const, Measure.restrict_apply_univ]
    have hpr : Measurable (fun ω : ℚ≥0 → S ↦ p r (ω q) A) :=
      (Kernel.measurable_coe (p r) hA).comp (measurable_pi_apply q)
    simp_rw [hR]
    rw [hL, lintegral_const_mul _ hpr, rationalPathMeasure_markov p hp_ck x q r hB hA]
  · intro f₁ f₂ _ hf₁ _ ih₁ ih₂
    have hf₁u : Measurable (fun ω : ℚ≥0 → S ↦ f₁ (ω u)) := hf₁.comp (measurable_pi_apply u)
    have hf₁q : Measurable (fun ω : ℚ≥0 → S ↦ ∫⁻ z, f₁ z ∂(p r (ω q))) :=
      (hf₁.lintegral_kernel (κ := p r)).comp (measurable_pi_apply q)
    simp only [Pi.add_apply]
    rw [lintegral_add_left hf₁u]; simp_rw [lintegral_add_left hf₁]
    rw [lintegral_add_left hf₁q, ih₁, ih₂]
  · intro f hf hmono ih
    have hfu : ∀ n, Measurable (fun ω : ℚ≥0 → S ↦ f n (ω u)) := fun n ↦
      (hf n).comp (measurable_pi_apply u)
    have hfq : ∀ n, Measurable (fun ω : ℚ≥0 → S ↦ ∫⁻ z, f n z ∂(p r (ω q))) := fun n ↦
      ((hf n).lintegral_kernel (κ := p r)).comp (measurable_pi_apply q)
    rw [lintegral_iSup hfu (fun _ _ h ω ↦ hmono h _)]; simp_rw [lintegral_iSup hf hmono]
    rw [lintegral_iSup hfq (fun _ _ h ω ↦ lintegral_mono fun z ↦ hmono h z)]
    exact iSup_congr ih

end PathMeasure

section InvariantAndDoob

variable {S : Type u} [MeasurableSpace S] [StandardBorelSpace S]

private lemma countable_nnrat : Countable ℚ≥0 := Function.Injective.countable fun _ _ ↦ NNRat.ext

/-- If `S₀` is measurable and `p`-invariant and `x ∈ S₀`, then almost every path under
`rationalPathMeasure p hp_ck x` stays in `S₀` at every nonnegative rational time. -/
theorem rationalPathMeasure_mem_invariant_ae (p : {q : ℚ // 0 < q} → Kernel S S)
    [∀ q, IsMarkovKernel (p q)]
    (hp_ck : ∀ q₁ q₂ : {q : ℚ // 0 < q},
      p q₁ ∘ₖ p q₂ = p ⟨q₁.1 + q₂.1, add_pos q₁.2 q₂.2⟩)
    {S₀ : Set S} (hS₀ : MeasurableSet S₀)
    (hinv : ∀ (q : {q : ℚ // 0 < q}), ∀ y ∈ S₀, p q y S₀ᶜ = 0)
    {x : S} (hx : x ∈ S₀) :
    ∀ᵐ ω ∂(rationalPathMeasure p hp_ck x), ∀ q : ℚ≥0, ω q ∈ S₀ := by
  have : Countable ℚ≥0 := countable_nnrat
  rw [ae_all_iff]; intro q
  rcases eq_or_ne q 0 with rfl | hq
  · exact (rationalPathMeasure_eval_zero_ae p hp_ck x).mono fun _ hω ↦ hω.symm ▸ hx
  · let q' : {r : ℚ // 0 < r} := ⟨q.1, lt_of_le_of_ne q.2 fun h0 ↦ hq (Subtype.ext h0.symm)⟩
    rw [ae_iff]
    change rationalPathMeasure p hp_ck x ((fun ω : ℚ≥0 → S ↦ ω q) ⁻¹' S₀ᶜ) = 0
    rw [← Measure.map_apply (measurable_pi_apply q) hS₀.compl,
      show q = ⟨q'.1, q'.2.le⟩ from rfl, rationalPathMeasure_map_eval p hp_ck x q', hinv q' x hx]

/-- First hitting time of a family of events `A : ℕ → Set Ω` up to horizon `N`. -/
private noncomputable def firstHit {Ω : Type*} (A : ℕ → Set Ω) (N : ℕ) (ω : Ω) : ℕ := by
  classical exact if h : ∃ k ≤ N, ω ∈ A k then Nat.find h else N

private lemma firstHit_le {Ω : Type*} (A : ℕ → Set Ω) (N : ℕ) (ω : Ω) : firstHit A N ω ≤ N := by
  classical
  unfold firstHit; split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

private lemma firstHit_mem_of_exists {Ω : Type*} {A : ℕ → Set Ω} {N : ℕ} {ω : Ω}
    (h : ∃ k ≤ N, ω ∈ A k) : ω ∈ A (firstHit A N ω) := by
  classical unfold firstHit; simp only [h, ↓reduceDIte]; exact (Nat.find_spec h).2

private lemma firstHit_le_of_mem {Ω : Type*} {A : ℕ → Set Ω} {N k : ℕ} {ω : Ω}
    (hk : k ≤ N) (hA : ω ∈ A k) : firstHit A N ω ≤ k := by
  classical
  have h : ∃ m ≤ N, ω ∈ A m := ⟨k, hk, hA⟩
  unfold firstHit; simp only [h, ↓reduceDIte]; exact Nat.find_min' h ⟨hk, hA⟩

private lemma firstHit_eq_of_not_exists {Ω : Type*} {A : ℕ → Set Ω} {N : ℕ} {ω : Ω}
    (h : ¬∃ k ≤ N, ω ∈ A k) : firstHit A N ω = N := by
  classical unfold firstHit; simp only [h, ↓reduceDIte]

private lemma isStoppingTime_firstHit {Ω : Type*} {m0 : MeasurableSpace Ω}
    {𝒢 : Filtration ℕ m0} {A : ℕ → Set Ω} (hA : ∀ k, MeasurableSet[𝒢 k] (A k)) (N : ℕ) :
    IsStoppingTime 𝒢 (fun ω ↦ (firstHit A N ω : WithTop ℕ)) := fun i ↦ by
  change MeasurableSet[𝒢 i] {ω | (firstHit A N ω : WithTop ℕ) ≤ (i : WithTop ℕ)}
  by_cases hi : N ≤ i
  · convert MeasurableSet.univ using 1
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact Nat.cast_le.mpr ((firstHit_le A N ω).trans hi)
  · have hi_lt : i < N := lt_of_not_ge hi
    have hset : {ω | (firstHit A N ω : WithTop ℕ) ≤ (i : WithTop ℕ)} = ⋃ k ≤ i, A k := by
      ext ω; simp only [Set.mem_ofPred_eq, Nat.cast_le, Set.mem_iUnion, exists_prop]
      refine ⟨fun hle ↦ ?_, fun ⟨k, hki, hkA⟩ ↦
        (firstHit_le_of_mem (hki.trans hi_lt.le) hkA).trans hki⟩
      by_cases hex : ∃ k ≤ N, ω ∈ A k
      · exact ⟨firstHit A N ω, hle, firstHit_mem_of_exists hex⟩
      · rw [firstHit_eq_of_not_exists hex] at hle; omega
    rw [hset]; exact MeasurableSet.biUnion (Set.to_countable _) fun k hk ↦ 𝒢.mono hk _ (hA k)

private lemma supermartingale_expected_stoppedValue_anti {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} (hX : Supermartingale X 𝒢 μ)
    {σ τ : Ω → WithTop ℕ} (hσ : IsStoppingTime 𝒢 σ) (hτ : IsStoppingTime 𝒢 τ)
    (hle : σ ≤ τ) {N : ℕ} (hbdd : ∀ ω, τ ω ≤ N) :
    ∫ ω, stoppedValue X τ ω ∂μ ≤ ∫ ω, stoppedValue X σ ω ∂μ := by
  have hmono := hX.neg.expected_stoppedValue_mono hσ hτ hle hbdd
  have hneg : ∀ ρ : Ω → WithTop ℕ, stoppedValue (-X) ρ = fun ω ↦ -stoppedValue X ρ ω := fun ρ ↦
    funext fun ω ↦ by simp [stoppedValue]
  rwa [hneg σ, hneg τ, integral_neg, integral_neg, neg_le_neg_iff] at hmono

private lemma integrable_stoppedValue_of_supermartingale {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} {𝒢 : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} (hX : Supermartingale X 𝒢 μ) {ρ : Ω → WithTop ℕ}
    (hρ : IsStoppingTime 𝒢 ρ) {N : ℕ} (hbdd : ∀ ω, ρ ω ≤ N) :
    Integrable (stoppedValue X ρ) μ := by
  have h := (hX.neg.integrable_stoppedValue hρ hbdd).neg
  rwa [show -stoppedValue (-X) ρ = stoppedValue X ρ from funext fun ω ↦ by simp [stoppedValue]] at h

private lemma supermartingale_doob_maximal_fin {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} (hX : Supermartingale X 𝒢 μ) (hX_nonneg : ∀ n ω, 0 ≤ X n ω)
    {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    μ {ω | ∃ k ≤ N, lam < X k ω} ≤ ENNReal.ofReal ((∫ ω, X 0 ω ∂μ) / lam) := by
  let A : ℕ → Set Ω := fun k ↦ {ω | lam < X k ω}
  have hA : ∀ k, MeasurableSet[𝒢 k] (A k) := fun k ↦
    (hX.stronglyAdapted k).measurable measurableSet_Ioi
  let τ : Ω → WithTop ℕ := fun ω ↦ (firstHit A N ω : WithTop ℕ)
  have hτ := isStoppingTime_firstHit hA N
  have hbdd : ∀ ω, τ ω ≤ N := fun ω ↦ Nat.cast_le.mpr (firstHit_le A N ω)
  have hopt := supermartingale_expected_stoppedValue_anti hX
    (isStoppingTime_const 𝒢 0) hτ (fun _ ↦ Nat.cast_le.mpr (Nat.zero_le _)) hbdd
  rw [stoppedValue_const] at hopt
  let E : Set Ω := {ω | ∃ k ≤ N, lam < X k ω}
  have hE : MeasurableSet E := by
    rw [show E = ⋃ k ≤ N, A k from Set.ext fun ω ↦ by simp [E, A]]
    exact MeasurableSet.biUnion (Set.to_countable _) fun k _ ↦ 𝒢.le k _ (hA k)
  have hint_τ := integrable_stoppedValue_of_supermartingale hX hτ hbdd
  have hle_int : lam * μ.real E ≤ ∫ ω, X 0 ω ∂μ :=
    calc lam * μ.real E
        = ∫ _ in E, lam ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in E, stoppedValue X τ ω ∂μ :=
          setIntegral_mono_on (integrable_const lam).integrableOn hint_τ.integrableOn hE
            fun ω hω ↦ le_of_lt (firstHit_mem_of_exists (A := A) hω)
      _ ≤ ∫ ω, stoppedValue X τ ω ∂μ :=
          setIntegral_le_integral hint_τ (Eventually.of_forall fun ω ↦ hX_nonneg _ ω)
      _ ≤ ∫ ω, X 0 ω ∂μ := hopt
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ E)]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' hlam).mpr hle_int)

private lemma supermartingale_doob_post_stopping_fin {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} (hX : Supermartingale X 𝒢 μ) (hX_nonneg : ∀ n ω, 0 ≤ X n ω)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (N : ℕ) :
    μ {ω | ∃ k₁ ≤ N, ∃ k₂ ≤ N, k₁ ≤ k₂ ∧ X k₁ ω < ε ∧ δ < X k₂ ω} ≤
      ENNReal.ofReal (ε / δ) := by
  let A₁ : ℕ → Set Ω := fun k ↦ {ω | X k ω < ε}
  have hA₁ : ∀ k, MeasurableSet[𝒢 k] (A₁ k) := fun k ↦
    (hX.stronglyAdapted k).measurable measurableSet_Iio
  let σ : Ω → WithTop ℕ := fun ω ↦ (firstHit A₁ N ω : WithTop ℕ)
  have hσ := isStoppingTime_firstHit hA₁ N
  let A₂ : ℕ → Set Ω := fun k ↦ {ω | (firstHit A₁ N ω : WithTop ℕ) ≤ k ∧ δ < X k ω}
  have hA₂ : ∀ k, MeasurableSet[𝒢 k] (A₂ k) := fun k ↦
    (hσ k).inter ((hX.stronglyAdapted k).measurable measurableSet_Ioi)
  let τ : Ω → WithTop ℕ := fun ω ↦ (firstHit A₂ N ω : WithTop ℕ)
  have hτ := isStoppingTime_firstHit hA₂ N
  have hστ : σ ≤ τ := fun ω ↦ by
    by_cases h : ∃ k ≤ N, ω ∈ A₂ k
    · exact (firstHit_mem_of_exists (A := A₂) h).1
    · rw [show τ ω = (N : WithTop ℕ) by simp [τ, firstHit_eq_of_not_exists h]]
      exact Nat.cast_le.mpr (firstHit_le A₁ N ω)
  have hbdd_τ : ∀ ω, τ ω ≤ N := fun ω ↦ Nat.cast_le.mpr (firstHit_le A₂ N ω)
  have hbdd_σ : ∀ ω, σ ω ≤ N := fun ω ↦ Nat.cast_le.mpr (firstHit_le A₁ N ω)
  have hopt := supermartingale_expected_stoppedValue_anti hX hσ hτ hστ hbdd_τ
  have hint_σ := integrable_stoppedValue_of_supermartingale hX hσ hbdd_σ
  have hint_τ := integrable_stoppedValue_of_supermartingale hX hτ hbdd_τ
  let E₁ : Set Ω := {ω | ∃ k ≤ N, X k ω < ε}
  have hE₁ : MeasurableSet E₁ := by
    rw [show E₁ = ⋃ k ≤ N, A₁ k from Set.ext fun ω ↦ by simp [E₁, A₁]]
    exact MeasurableSet.biUnion (Set.to_countable _) fun k _ ↦ 𝒢.le k _ (hA₁ k)
  let E : Set Ω := {ω | ∃ k₁ ≤ N, ∃ k₂ ≤ N, k₁ ≤ k₂ ∧ X k₁ ω < ε ∧ δ < X k₂ ω}
  have hE : MeasurableSet E := by
    rw [show E = ⋃ k₁ ≤ N, ⋃ k₂ ≤ N, ⋃ (_ : k₁ ≤ k₂), (A₁ k₁ ∩ {ω | δ < X k₂ ω}) from
      Set.ext fun ω ↦ by simp only [E, A₁, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
        exists_prop]]
    exact MeasurableSet.biUnion (Set.to_countable _) fun k₁ _ ↦
      MeasurableSet.biUnion (Set.to_countable _) fun k₂ _ ↦ MeasurableSet.iUnion fun _ ↦
        (𝒢.le k₁ _ (hA₁ k₁)).inter
          (𝒢.le k₂ _ ((hX.stronglyAdapted k₂).measurable measurableSet_Ioi))
  have hcompl_eq : ∫ ω in E₁ᶜ, stoppedValue X τ ω ∂μ = ∫ ω in E₁ᶜ, stoppedValue X σ ω ∂μ :=
    setIntegral_congr_fun hE₁.compl fun ω hω ↦ by
      have hσN : firstHit A₁ N ω = N := firstHit_eq_of_not_exists hω
      have hleN : firstHit A₁ N ω ≤ firstHit A₂ N ω := Nat.cast_le.mp (hστ ω)
      rw [hσN] at hleN
      have hτN : firstHit A₂ N ω = N := le_antisymm (firstHit_le A₂ N ω) hleN
      change X (firstHit A₂ N ω) ω = X (firstHit A₁ N ω) ω; rw [hσN, hτN]
  have hE₁_le : ∫ ω in E₁, stoppedValue X τ ω ∂μ ≤ ∫ ω in E₁, stoppedValue X σ ω ∂μ := by
    rw [← integral_add_compl hE₁ hint_τ, ← integral_add_compl hE₁ hint_σ, hcompl_eq] at hopt
    linarith
  have hle_int : δ * μ.real E ≤ ε :=
    calc δ * μ.real E
        = ∫ _ in E, δ ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in E, stoppedValue X τ ω ∂μ :=
          setIntegral_mono_on (integrable_const δ).integrableOn hint_τ.integrableOn hE
            fun ω ⟨k₁, hk₁, k₂, hk₂, h12, hlt₁, hgt₂⟩ ↦ le_of_lt (firstHit_mem_of_exists (A := A₂)
              ⟨k₂, hk₂, Nat.cast_le.mpr ((firstHit_le_of_mem (A := A₁) hk₁ hlt₁).trans h12),
                hgt₂⟩).2
      _ ≤ ∫ ω in E₁, stoppedValue X τ ω ∂μ :=
          setIntegral_mono_set hint_τ.integrableOn (Eventually.of_forall fun ω ↦ hX_nonneg _ ω)
            (ae_of_all μ fun _ ⟨k₁, hk₁, _, _, _, hlt, _⟩ ↦ ⟨k₁, hk₁, hlt⟩)
      _ ≤ ∫ ω in E₁, stoppedValue X σ ω ∂μ := hE₁_le
      _ ≤ ∫ _ in E₁, ε ∂μ :=
          setIntegral_mono_on hint_σ.integrableOn (integrable_const ε).integrableOn hE₁
            fun ω hω ↦ le_of_lt (firstHit_mem_of_exists (A := A₁) hω)
      _ = ε * μ.real E₁ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left (by
          rw [Measure.real, ← ENNReal.toReal_one]
          exact ENNReal.toReal_mono ENNReal.one_ne_top
            ((measure_mono (Set.subset_univ E₁)).trans (by rw [measure_univ]))) hε.le
      _ = ε := mul_one ε
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ E)]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' hδ).mpr hle_int)

/-- Increasing finite grid exhaustion of `{q : ℚ≥0 | q ≤ T}` containing `0`. -/
private noncomputable def ratGrid (T : ℚ≥0) (n : ℕ) : Finset ℚ≥0 :=
  have : Countable ℚ≥0 := countable_nnrat
  let e : ℕ → ℚ≥0 := (exists_surjective_nat ℚ≥0).choose
  insert 0 (((Finset.range (n + 1)).image e).filter (· ≤ T))

private lemma zero_mem_ratGrid (T : ℚ≥0) (n : ℕ) : (0 : ℚ≥0) ∈ ratGrid T n :=
  Finset.mem_insert_self 0 _

private lemma ratGrid_le (T : ℚ≥0) (n : ℕ) {q : ℚ≥0} (hq : q ∈ ratGrid T n) : q ≤ T :=
  (Finset.mem_insert.mp hq).elim (fun h ↦ h ▸ bot_le) fun h ↦ (Finset.mem_filter.mp h).2

private lemma ratGrid_mono (T : ℚ≥0) : Monotone (ratGrid T) := fun _ n hmn _ hq ↦
  (Finset.mem_insert.mp hq).elim (fun h ↦ h ▸ zero_mem_ratGrid T n) fun h ↦
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hmn 1))
        (Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2⟩)

private lemma exists_mem_ratGrid (T : ℚ≥0) {q : ℚ≥0} (hq : q ≤ T) : ∃ n, q ∈ ratGrid T n := by
  have : Countable ℚ≥0 := countable_nnrat
  obtain ⟨k, hk⟩ := (exists_surjective_nat ℚ≥0).choose_spec q
  exact ⟨k, Finset.mem_insert_of_mem (Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), hk⟩, hq⟩)⟩

/-- Monotone sequence enumerating a finite set `F : Finset ℚ≥0` containing `0`. -/
private def finGridSeq (F : Finset ℚ≥0) (h0 : (0 : ℚ≥0) ∈ F) (k : ℕ) : ℚ≥0 :=
  if hk : k < (F.sort (· ≤ ·)).length then (F.sort (· ≤ ·))[k] else F.max' ⟨0, h0⟩

private lemma finGridSeq_zero (F : Finset ℚ≥0) (h0 : (0 : ℚ≥0) ∈ F) :
    finGridSeq F h0 0 = 0 := by
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ((F.mem_sort (· ≤ ·)).mpr h0)
  have hpos : 0 < (F.sort (· ≤ ·)).length := Nat.zero_lt_of_lt hi
  simp only [finGridSeq, hpos, ↓reduceDIte]
  refine le_antisymm ?_ bot_le
  change (F.sort (· ≤ ·))[0] ≤ (0 : ℚ≥0); rw [← hget]
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp (F.pairwise_sort (· ≤ ·)) 0 i hpos hi hipos

private lemma finGridSeq_mono (F : Finset ℚ≥0) (h0 : (0 : ℚ≥0) ∈ F) :
    Monotone (finGridSeq F h0) := fun i j hij ↦ by
  dsimp [finGridSeq]; split_ifs with hi hj hj
  · rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp (F.pairwise_sort (· ≤ ·)) i j hi hj hlt
  · exact Finset.le_max' F _ ((F.mem_sort (· ≤ ·)).mp (List.getElem_mem hi))
  · exact absurd (lt_of_le_of_lt hij hj) hi
  · exact le_rfl

private lemma exists_finGridSeq_eq (F : Finset ℚ≥0) (h0 : (0 : ℚ≥0) ∈ F) {q : ℚ≥0}
    (hq : q ∈ F) : ∃ k < (F.sort (· ≤ ·)).length, finGridSeq F h0 k = q := by
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem ((F.mem_sort (· ≤ ·)).mpr hq)
  exact ⟨k, hk, by simp only [finGridSeq, hk, ↓reduceDIte, hget]⟩

private lemma finGridSeq_strictMonoOn (F : Finset ℚ≥0) (h0 : (0 : ℚ≥0) ∈ F)
    {i j : ℕ} (hi : i < (F.sort (· ≤ ·)).length) (hj : j < (F.sort (· ≤ ·)).length)
    (hij : i < j) : finGridSeq F h0 i < finGridSeq F h0 j := by
  simp only [finGridSeq, hi, hj, ↓reduceDIte]
  exact List.pairwise_iff_getElem.mp (pairwise_lt_sort F) i j hi hj hij

private lemma le_upcrossingsBefore_of_alt {Ω : Type*} {f : ℕ → Ω → ℝ} {a' b' : ℝ}
    (hab : a' < b') {ω : Ω} :
    ∀ (k N : ℕ) (idx : Fin (2 * k) → ℕ), StrictMono idx → (∀ i, idx i < N) →
      (∀ j : Fin k, f (idx ⟨2 * j.1, by omega⟩) ω < a' ∧
        b' < f (idx ⟨2 * j.1 + 1, by omega⟩) ω) →
      k ≤ upcrossingsBefore a' b' f N ω
  | 0, _, _, _, _, _ => Nat.zero_le _
  | k + 1, N, idx, hmono, hlt, halt => by
    let idx' : Fin (2 * k) → ℕ := fun i ↦ idx ⟨i.1, by omega⟩
    let N' : ℕ := idx ⟨2 * k, by omega⟩
    have ih := le_upcrossingsBefore_of_alt hab k N' idx'
      (fun i j hij ↦ hmono (show (⟨i.1, _⟩ : Fin _) < ⟨j.1, _⟩ from hij))
      (fun i ↦ hmono (show (⟨i.1, _⟩ : Fin _) < ⟨2 * k, by omega⟩ from i.2))
      (fun j ↦ halt ⟨j.1, by omega⟩)
    have hlast := halt ⟨k, Nat.lt_succ_self k⟩
    have hstep : upcrossingsBefore a' b' f N' ω <
        upcrossingsBefore a' b' f (idx ⟨2 * k + 1, by omega⟩ + 1) ω :=
      upcrossingsBefore_lt_of_exists_upcrossing hab (N := N') le_rfl hlast.1
        (hmono (show (⟨2 * k, by omega⟩ : Fin _) < ⟨2 * k + 1, by omega⟩ from
          Nat.lt_succ_self _)).le hlast.2
    have hfin : upcrossingsBefore a' b' f (idx ⟨2 * k + 1, by omega⟩ + 1) ω ≤
        upcrossingsBefore a' b' f N ω :=
      upcrossingsBefore_mono hab (Nat.succ_le_of_lt (hlt ⟨2 * k + 1, by omega⟩)) ω
    omega

/-- Build `k` strictly ordered alternating pairs along a transitive relation `R` inside `Bnd`. -/
private lemma exists_alt_chain {R : ℚ≥0 → ℚ≥0 → Prop} (hR : ∀ {x y z}, R x y → R y z → R x z)
    {Bnd P₁ P₂ : ℚ≥0 → Prop} (hinit : ∃ q, P₁ q ∧ Bnd q)
    (hstep₁ : ∀ s, Bnd s → ∃ q, P₁ q ∧ Bnd q ∧ R s q)
    (hstep₂ : ∀ s, Bnd s → ∃ q, P₂ q ∧ Bnd q ∧ R s q) (k : ℕ) :
    ∃ q : Fin (2 * k) → ℚ≥0, (∀ {i j}, i < j → R (q i) (q j)) ∧ (∀ i, Bnd (q i)) ∧
      ∀ j : Fin k, P₁ (q ⟨2 * j.1, by omega⟩) ∧ P₂ (q ⟨2 * j.1 + 1, by omega⟩) := by
  induction k with
  | zero => exact ⟨Fin.elim0, fun {i} ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
  | succ k ih =>
    obtain ⟨q, hq_rel, hq_bnd, hq_alt⟩ := ih
    have hq₁_ex : ∃ q₁, P₁ q₁ ∧ Bnd q₁ ∧ ∀ i : Fin (2 * k), R (q i) q₁ := by
      rcases eq_or_ne k 0 with rfl | hk
      · obtain ⟨q₁, h1, hb⟩ := hinit; exact ⟨q₁, h1, hb, fun i ↦ Fin.elim0 i⟩
      · let last : Fin (2 * k) := ⟨2 * k - 1, by omega⟩
        obtain ⟨q₁, h1, hb, hrel⟩ := hstep₁ (q last) (hq_bnd last)
        refine ⟨q₁, h1, hb, fun i ↦ (Nat.le_sub_one_of_lt i.2).eq_or_lt.elim
          (fun heq ↦ (show i = last from Fin.ext heq) ▸ hrel)
          (fun hlt ↦ hR (hq_rel (show i < last from hlt)) hrel)⟩
    obtain ⟨q₁, hq₁, hq₁b, hq₁rel⟩ := hq₁_ex
    obtain ⟨q₂, hq₂, hq₂b, hq₁₂⟩ := hstep₂ q₁ hq₁b
    let q' : Fin (2 * (k + 1)) → ℚ≥0 := fun i ↦
      if hi : i.1 < 2 * k then q ⟨i.1, hi⟩ else if i.1 = 2 * k then q₁ else q₂
    refine ⟨q', fun {i j} hij ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · dsimp [q']
      by_cases hi : i.1 < 2 * k <;> by_cases hj : j.1 < 2 * k
      · simp only [hi, hj, ↓reduceDIte]; exact hq_rel hij
      · simp only [hi, hj, ↓reduceDIte]; split_ifs
        · exact hq₁rel ⟨i.1, hi⟩
        · exact hR (hq₁rel ⟨i.1, hi⟩) hq₁₂
      · exfalso; have := hij; omega
      · simp only [hi, hj, ↓reduceDIte]
        simp only [show i.1 = 2 * k by have := hij; have := j.2; omega,
          show j.1 ≠ 2 * k by have := hij; omega, ↓reduceIte]; exact hq₁₂
    · dsimp [q']; split_ifs
      · exact hq_bnd _
      · exact hq₁b
      · exact hq₂b
    · by_cases hj : j.1 < k
      · simpa [q', show 2 * j.1 < 2 * k by omega, show 2 * j.1 + 1 < 2 * k by omega] using
          hq_alt ⟨j.1, hj⟩
      · simpa [q', show ¬2 * j.1 < 2 * k by omega, show 2 * j.1 = 2 * k by omega,
          show ¬2 * j.1 + 1 < 2 * k by omega, show 2 * j.1 + 1 ≠ 2 * k by omega] using
          And.intro hq₁ hq₂

private lemma exists_alt_in_Iio {g : ℚ≥0 → ℝ} {a b : ℝ} {t : ℝ≥0} (ht : 0 < t)
    (hfa : ∃ᶠ q in Filter.comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[Set.Iio t] t), g q < a)
    (hfb : ∃ᶠ q in Filter.comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[Set.Iio t] t), b < g q) (k : ℕ) :
    ∃ q : Fin (2 * k) → ℚ≥0, StrictMono q ∧ (∀ i, (q i : ℝ≥0) < t) ∧
      ∀ j : Fin k, b < g (q ⟨2 * j.1, by omega⟩) ∧ g (q ⟨2 * j.1 + 1, by omega⟩) < a := by
  have pick : ∀ {P : ℚ≥0 → Prop},
      (∃ᶠ q in Filter.comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[Set.Iio t] t), P q) →
      ∀ {l : ℝ≥0}, l < t → ∃ q : ℚ≥0, P q ∧ l < (q : ℝ≥0) ∧ (q : ℝ≥0) < t := fun hP l hl ↦ by
    have hev : ∀ᶠ (q : ℚ≥0) in Filter.comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[Set.Iio t] t),
        (q : ℝ≥0) ∈ Set.Ioo l t := Filter.preimage_mem_comap (m := fun q : ℚ≥0 ↦ (q : ℝ≥0))
      (Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hl)) self_mem_nhdsWithin)
    obtain ⟨q, hPq, hql, hqt⟩ := (hP.and_eventually hev).exists
    exact ⟨q, hPq, hql, hqt⟩
  exact exists_alt_chain (R := (· < ·)) (Bnd := fun q : ℚ≥0 ↦ (q : ℝ≥0) < t)
    (fun h1 h2 ↦ h1.trans h2)
    (let ⟨q, hq, _, hqt⟩ := pick hfb ht; ⟨q, hq, hqt⟩)
    (fun s hs ↦ let ⟨q, hq, hsq, hqt⟩ := pick hfb hs; ⟨q, hq, hqt, by exact_mod_cast hsq⟩)
    (fun s hs ↦ let ⟨q, hq, hsq, hqt⟩ := pick hfa hs; ⟨q, hq, hqt, by exact_mod_cast hsq⟩) k

private lemma exists_alt_in_Ioi {g : ℚ≥0 → ℝ} {a b : ℝ} {t T : ℝ≥0} (htT : t < T)
    (hfa : ∃ᶠ q in Filter.comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[Set.Ioi t] t), g q < a)
    (hfb : ∃ᶠ q in Filter.comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[Set.Ioi t] t), b < g q) (k : ℕ) :
    ∃ q : Fin (2 * k) → ℚ≥0, StrictMono q ∧ (∀ i, (q i : ℝ≥0) < T) ∧
      ∀ j : Fin k, b < g (q ⟨2 * j.1, by omega⟩) ∧ g (q ⟨2 * j.1 + 1, by omega⟩) < a := by
  have pick : ∀ {P : ℚ≥0 → Prop},
      (∃ᶠ q in Filter.comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[Set.Ioi t] t), P q) →
      ∀ {r : ℝ≥0}, t < r → ∃ q : ℚ≥0, P q ∧ t < (q : ℝ≥0) ∧ (q : ℝ≥0) < r := fun hP r hr ↦ by
    have hev : ∀ᶠ (q : ℚ≥0) in Filter.comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[Set.Ioi t] t),
        (q : ℝ≥0) ∈ Set.Ioo t r := Filter.preimage_mem_comap (m := fun q : ℚ≥0 ↦ (q : ℝ≥0))
      (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hr)))
    obtain ⟨q, hPq, htq, hqr⟩ := (hP.and_eventually hev).exists
    exact ⟨q, hPq, htq, hqr⟩
  obtain ⟨d, hd_anti, hd_bnd, hd_alt⟩ :=
    exists_alt_chain (R := (· > ·)) (Bnd := fun q : ℚ≥0 ↦ t < (q : ℝ≥0) ∧ (q : ℝ≥0) < T)
      (fun h1 h2 ↦ h2.trans h1)
      (let ⟨q, hq, htq, hqT⟩ := pick hfa htT; ⟨q, hq, htq, hqT⟩)
      (fun s hs ↦ let ⟨q, hq, htq, hqs⟩ := pick hfa hs.1
        ⟨q, hq, ⟨htq, hqs.trans hs.2⟩, by exact_mod_cast hqs⟩)
      (fun s hs ↦ let ⟨q, hq, htq, hqs⟩ := pick hfb hs.1
        ⟨q, hq, ⟨htq, hqs.trans hs.2⟩, by exact_mod_cast hqs⟩) k
  let q : Fin (2 * k) → ℚ≥0 := fun i ↦ d ⟨2 * k - 1 - i.1, by omega⟩
  refine ⟨q, fun i j hij ↦ hd_anti (show (⟨2 * k - 1 - j.1, by omega⟩ : Fin (2 * k)) <
      ⟨2 * k - 1 - i.1, by omega⟩ from by simp only [Fin.mk_lt_mk]; omega),
    fun i ↦ (hd_bnd _).2, fun j ↦ ?_⟩
  have hspec := hd_alt ⟨k - 1 - j.1, by omega⟩
  have h1 : (⟨2 * k - 1 - 2 * j.1, by omega⟩ : Fin (2 * k)) =
      ⟨2 * (k - 1 - j.1) + 1, by omega⟩ := by ext; simp; omega
  have h2 : (⟨2 * k - 1 - (2 * j.1 + 1), by omega⟩ : Fin (2 * k)) =
      ⟨2 * (k - 1 - j.1), by omega⟩ := by ext; simp; omega
  exact ⟨by simpa [q, h1] using hspec.2, by simpa [q, h2] using hspec.1⟩

section Supermedian

variable (p : {q : ℚ // 0 < q} → Kernel S S) [∀ q, IsMarkovKernel (p q)]
  (hp_ck : ∀ q₁ q₂ : {q : ℚ // 0 < q},
    p q₁ ∘ₖ p q₂ = p ⟨q₁.1 + q₂.1, add_pos q₁.2 q₂.2⟩)
  {S₀ : Set S} (hS₀ : MeasurableSet S₀)
  (hinv : ∀ (q : {q : ℚ // 0 < q}), ∀ y ∈ S₀, p q y S₀ᶜ = 0)
  {x : S} (hx : x ∈ S₀)
  {α M : ℝ} (hα : 0 ≤ α)
  {u : S → ℝ} (hu_meas : Measurable u) (hu_bounds : ∀ y, 0 ≤ u y ∧ u y ≤ M)
  (hsuper : ∀ (q : {q : ℚ // 0 < q}), ∀ y ∈ S₀,
    ∫ z, u z ∂(p q y) ≤ Real.exp (α * (q.1 : ℝ)) * u y)

include hS₀ hinv hx hα hu_meas hu_bounds hsuper

/-- For a bounded nonnegative `(p, α)`-supermedian function `u` on a `p`-invariant set `S₀`,
the discounted process `n ↦ exp(-α t_n) u(ω(t_n))` along any monotone sequence `t : ℕ → ℚ≥0`
is a supermartingale with respect to `n ↦ ratPastFilt (t n)`. -/
theorem rationalPathMeasure_supermartingale_of_monotone {t : ℕ → ℚ≥0} (ht : Monotone t) :
    Supermartingale (fun n ω ↦ Real.exp (-α * (t n : ℝ)) * u (ω (t n)))
      (Filtration.mk (fun n ↦ ratPastFilt (t n))
        (fun _ _ h ↦ ratPastFilt_mono (ht h)) (fun n ↦ ratPastFilt_le (t n)))
      (rationalPathMeasure p hp_ck x) := by
  let μ := rationalPathMeasure p hp_ck x
  let 𝒢 : Filtration ℕ (inferInstance : MeasurableSpace (ℚ≥0 → S)) :=
    Filtration.mk (fun n ↦ ratPastFilt (t n))
      (fun _ _ h ↦ ratPastFilt_mono (ht h)) (fun n ↦ ratPastFilt_le (t n))
  have hadp : StronglyAdapted 𝒢 (fun n ω ↦ Real.exp (-α * (t n : ℝ)) * u (ω (t n))) := fun n ↦ by
    have hcoord : Measurable[𝒢 n] (fun ω : ℚ≥0 → S ↦ ω (t n)) :=
      Measurable.mono (comap_measurable _) (le_iSup₂_of_le (t n) le_rfl le_rfl) le_rfl
    exact (measurable_const.mul (hu_meas.comp hcoord)).stronglyMeasurable
  have hint : ∀ n, Integrable (fun ω ↦ Real.exp (-α * (t n : ℝ)) * u (ω (t n))) μ := fun n ↦
    Integrable.of_bound ((hadp n).mono (𝒢.le n)).aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ by
        have h1 : 0 ≤ Real.exp (-α * (t n : ℝ)) * u (ω (t n)) :=
          mul_nonneg (Real.exp_pos _).le (hu_bounds _).1
        have hexp_le : Real.exp (-α * (t n : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (NNRat.cast_nonneg _))
        rw [Real.norm_eq_abs, abs_of_nonneg h1]
        exact (mul_le_mul hexp_le (hu_bounds _).2 (hu_bounds _).1 zero_le_one).trans (one_mul M).le)
  refine supermartingale_of_setIntegral_succ_le hadp hint fun n B hB ↦ ?_
  rcases (ht (Nat.le_succ n)).eq_or_lt with heq | hlt
  · simp [heq]
  · let r : {q : ℚ // 0 < q} := ⟨(t (n + 1) : ℚ) - (t n : ℚ), sub_pos.mpr (by exact_mod_cast hlt)⟩
    let r' : ℚ≥0 := ⟨r.1, r.2.le⟩
    have ht_eq : t (n + 1) = t n + r' := by
      ext; change (t (n + 1) : ℚ) = (t n : ℚ) + ((t (n + 1) : ℚ) - (t n : ℚ)); ring
    have hnn₁ : 0 ≤ ∫ ω in B, Real.exp (-α * (t n : ℝ)) * u (ω (t n)) ∂μ :=
      setIntegral_nonneg (𝒢.le n B hB) fun ω _ ↦ mul_nonneg (Real.exp_pos _).le (hu_bounds _).1
    rw [← ENNReal.ofReal_le_ofReal_iff hnn₁,
      ofReal_integral_eq_lintegral_ofReal (hint (n + 1)).integrableOn
        (Eventually.of_forall fun ω ↦ mul_nonneg (Real.exp_pos _).le (hu_bounds _).1),
      ofReal_integral_eq_lintegral_ofReal (hint n).integrableOn
        (Eventually.of_forall fun ω ↦ mul_nonneg (Real.exp_pos _).le (hu_bounds _).1)]
    simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hmk : ∫⁻ ω in B, ENNReal.ofReal (u (ω (t n + r'))) ∂μ =
        ∫⁻ ω in B, (∫⁻ z, ENNReal.ofReal (u z) ∂(p r (ω (t n)))) ∂μ :=
      rationalPathMeasure_markov_lintegral p hp_ck x (t n) r hB
        (ENNReal.measurable_ofReal.comp hu_meas)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ht_eq, hmk,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hinv_ae : ∀ᵐ ω ∂(μ.restrict B), ω (t n) ∈ S₀ :=
      ae_restrict_of_ae ((rationalPathMeasure_mem_invariant_ae p hp_ck hS₀ hinv hx).mono
        fun _ hω ↦ hω (t n))
    refine lintegral_mono_ae (hinv_ae.mono fun ω hωS₀ ↦ ?_)
    have hu_int : Integrable u (p r (ω (t n))) :=
      Integrable.of_bound hu_meas.aestronglyMeasurable M (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hu_bounds z).1]; exact (hu_bounds z).2)
    rw [← ofReal_integral_eq_lintegral_ofReal hu_int (Eventually.of_forall fun z ↦ (hu_bounds z).1),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc Real.exp (-α * ((t n + r' : ℚ≥0) : ℝ)) * ∫ z, u z ∂(p r (ω (t n)))
        ≤ Real.exp (-α * ((t n + r' : ℚ≥0) : ℝ)) *
            (Real.exp (α * (r.1 : ℝ)) * u (ω (t n))) :=
          mul_le_mul_of_nonneg_left (hsuper r (ω (t n)) hωS₀) (Real.exp_pos _).le
      _ = Real.exp (-α * (t n : ℝ)) * u (ω (t n)) := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2
          have hcast : ((t n + r' : ℚ≥0) : ℝ) = (t n : ℝ) + (r.1 : ℝ) := by push_cast; rfl
          rw [hcast]; ring

/-- Doob's maximal inequality on `ℚ≥0 ∩ [0, T]` for a bounded nonnegative `(p, α)`-supermedian
function `u` under `rationalPathMeasure p hp_ck x`. -/
theorem rationalPathMeasure_doob_maximal (T : ℚ≥0) {lam : ℝ} (hlam : 0 < lam) :
    rationalPathMeasure p hp_ck x
      {ω | ∃ q : ℚ≥0, q ≤ T ∧ lam < Real.exp (-α * (q : ℝ)) * u (ω q)} ≤
      ENNReal.ofReal (u x / lam) := by
  let μ := rationalPathMeasure p hp_ck x
  let E : ℕ → Set (ℚ≥0 → S) := fun n ↦
    {ω | ∃ q ∈ ratGrid T n, lam < Real.exp (-α * (q : ℝ)) * u (ω q)}
  have hE_mono : Monotone E := fun _ _ hmn _ ⟨q, hq, hlt⟩ ↦ ⟨q, ratGrid_mono T hmn hq, hlt⟩
  have hE_union : {ω : ℚ≥0 → S | ∃ q : ℚ≥0, q ≤ T ∧ lam < Real.exp (-α * (q : ℝ)) * u (ω q)} =
      ⋃ n, E n := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E]
    exact ⟨fun ⟨q, hqT, hlt⟩ ↦ let ⟨n, hn⟩ := exists_mem_ratGrid T hqT; ⟨n, q, hn, hlt⟩,
      fun ⟨n, q, hq, hlt⟩ ↦ ⟨q, ratGrid_le T n hq, hlt⟩⟩
  rw [hE_union, hE_mono.measure_iUnion]
  refine iSup_le fun n ↦ ?_
  let F := ratGrid T n
  let t := finGridSeq F (zero_mem_ratGrid T n)
  let N := (F.sort (· ≤ ·)).length - 1
  have hsup := rationalPathMeasure_supermartingale_of_monotone p hp_ck hS₀ hinv hx
    hα hu_meas hu_bounds hsuper (finGridSeq_mono F (zero_mem_ratGrid T n))
  have hsub : E n ⊆ {ω | ∃ k ≤ N, lam < Real.exp (-α * (t k : ℝ)) * u (ω (t k))} :=
    fun ω ⟨q, hqF, hlt⟩ ↦ let ⟨k, hk, htk⟩ := exists_finGridSeq_eq F (zero_mem_ratGrid T n) hqF
      ⟨k, Nat.le_sub_one_of_lt hk, by simpa [t, htk] using hlt⟩
  have h0_int : ∫ ω, Real.exp (-α * (t 0 : ℝ)) * u (ω (t 0)) ∂μ = u x := by
    have h0_ae : (fun ω ↦ Real.exp (-α * (t 0 : ℝ)) * u (ω (t 0))) =ᵐ[μ] fun _ ↦ u x :=
      (rationalPathMeasure_eval_zero_ae p hp_ck x).mono fun ω hω ↦ by simp [t, finGridSeq_zero, hω]
    rw [integral_congr_ae h0_ae, integral_const, probReal_univ, one_smul]
  exact (measure_mono hsub).trans ((supermartingale_doob_maximal_fin hsup
    (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (hu_bounds _).1) hlam N).trans_eq (by rw [h0_int]))

/-- Doob's post-stopping maximal inequality on `ℚ≥0 ∩ [0, T]` for a bounded nonnegative
`(p, α)`-supermedian function `u` under `rationalPathMeasure p hp_ck x`. -/
theorem rationalPathMeasure_doob_post_stopping_maximal (T : ℚ≥0) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) :
    rationalPathMeasure p hp_ck x
      {ω | ∃ q₁ q₂ : ℚ≥0, q₁ ≤ q₂ ∧ q₂ ≤ T ∧
        Real.exp (-α * (q₁ : ℝ)) * u (ω q₁) < ε ∧
        δ < Real.exp (-α * (q₂ : ℝ)) * u (ω q₂)} ≤
      ENNReal.ofReal (ε / δ) := by
  let E : ℕ → Set (ℚ≥0 → S) := fun n ↦
    {ω | ∃ q₁ ∈ ratGrid T n, ∃ q₂ ∈ ratGrid T n, q₁ ≤ q₂ ∧
      Real.exp (-α * (q₁ : ℝ)) * u (ω q₁) < ε ∧ δ < Real.exp (-α * (q₂ : ℝ)) * u (ω q₂)}
  have hE_mono : Monotone E := fun _ _ hmn _ ⟨q₁, h1, q₂, h2, hle, ha, hb⟩ ↦
    ⟨q₁, ratGrid_mono T hmn h1, q₂, ratGrid_mono T hmn h2, hle, ha, hb⟩
  have hE_union : {ω : ℚ≥0 → S | ∃ q₁ q₂ : ℚ≥0, q₁ ≤ q₂ ∧ q₂ ≤ T ∧
      Real.exp (-α * (q₁ : ℝ)) * u (ω q₁) < ε ∧
      δ < Real.exp (-α * (q₂ : ℝ)) * u (ω q₂)} = ⋃ n, E n := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E]
    exact ⟨fun ⟨q₁, q₂, h12, h2T, ha, hb⟩ ↦
        let ⟨n₁, hn₁⟩ := exists_mem_ratGrid T (h12.trans h2T)
        let ⟨n₂, hn₂⟩ := exists_mem_ratGrid T h2T
        ⟨max n₁ n₂, q₁, ratGrid_mono T (le_max_left _ _) hn₁,
          q₂, ratGrid_mono T (le_max_right _ _) hn₂, h12, ha, hb⟩,
      fun ⟨n, q₁, _, q₂, h2, h12, ha, hb⟩ ↦ ⟨q₁, q₂, h12, ratGrid_le T n h2, ha, hb⟩⟩
  rw [hE_union, hE_mono.measure_iUnion]
  refine iSup_le fun n ↦ ?_
  let F := ratGrid T n
  let t := finGridSeq F (zero_mem_ratGrid T n)
  let N := (F.sort (· ≤ ·)).length - 1
  have hsup := rationalPathMeasure_supermartingale_of_monotone p hp_ck hS₀ hinv hx
    hα hu_meas hu_bounds hsuper (finGridSeq_mono F (zero_mem_ratGrid T n))
  have hsub : E n ⊆ {ω | ∃ k₁ ≤ N, ∃ k₂ ≤ N, k₁ ≤ k₂ ∧
      Real.exp (-α * (t k₁ : ℝ)) * u (ω (t k₁)) < ε ∧
      δ < Real.exp (-α * (t k₂ : ℝ)) * u (ω (t k₂))} := fun ω ⟨q₁, hq₁, q₂, hq₂, h12, ha, hb⟩ ↦ by
    obtain ⟨k₁, hk₁, ht₁⟩ := exists_finGridSeq_eq F (zero_mem_ratGrid T n) hq₁
    obtain ⟨k₂, hk₂, ht₂⟩ := exists_finGridSeq_eq F (zero_mem_ratGrid T n) hq₂
    have hk12 : k₁ ≤ k₂ := by
      by_contra! hlt
      exact (not_lt_of_ge h12) (ht₁ ▸ ht₂ ▸ finGridSeq_strictMonoOn F (zero_mem_ratGrid T n)
        hk₂ hk₁ hlt)
    exact ⟨k₁, Nat.le_sub_one_of_lt hk₁, k₂, Nat.le_sub_one_of_lt hk₂, hk12,
      by simpa [t, ht₁] using ha, by simpa [t, ht₂] using hb⟩
  exact (measure_mono hsub).trans (supermartingale_doob_post_stopping_fin hsup
    (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (hu_bounds _).1) hε hδ N)

/-- Almost-sure existence of right and left limits along `ℚ≥0` for a bounded nonnegative
`(p, α)`-supermedian function `u` under `rationalPathMeasure p hp_ck x`. -/
theorem rationalPathMeasure_ae_hasRightAndLeftLimits :
    ∀ᵐ ω ∂(rationalPathMeasure p hp_ck x), ∀ t : ℝ≥0,
      (∃ L : ℝ, Tendsto (fun q : ℚ≥0 ↦ u (ω q))
        (Filter.comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[Set.Ioi t] t)) (𝓝 L)) ∧
      (0 < t → ∃ L : ℝ, Tendsto (fun q : ℚ≥0 ↦ u (ω q))
        (Filter.comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[Set.Iio t] t)) (𝓝 L)) := by
  let μ := rationalPathMeasure p hp_ck x
  let g : (ℚ≥0 → S) → ℚ≥0 → ℝ := fun ω q ↦ Real.exp (-α * (q : ℝ)) * u (ω q)
  have hg_bounds : ∀ ω q, 0 ≤ g ω q ∧ g ω q ≤ M := fun ω q ↦ by
    have hexp_le : Real.exp (-α * (q : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (NNRat.cast_nonneg _))
    exact ⟨mul_nonneg (Real.exp_pos _).le (hu_bounds _).1,
      (mul_le_mul hexp_le (hu_bounds _).2 (hu_bounds _).1 zero_le_one).trans (one_mul M).le⟩
  let Bad : ℕ → ℚ → ℚ → ℕ → Set (ℚ≥0 → S) := fun T a b k ↦
    {ω | ∃ q : Fin (2 * k) → ℚ≥0, StrictMono q ∧ (∀ i, q i ≤ (T : ℚ≥0)) ∧
      ∀ j : Fin k, (b : ℝ) < g ω (q ⟨2 * j.1, by omega⟩) ∧
        g ω (q ⟨2 * j.1 + 1, by omega⟩) < (a : ℝ)}
  have hBad_zero : ∀ (T : ℕ) (a b : ℚ), a < b → μ (⋂ k : ℕ, Bad T a b k) = 0 := by
    intro T a b hab
    have habR : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    have hba_pos : (0 : ℝ) < (b : ℝ) - (a : ℝ) := sub_pos.mpr habR
    have hBad_bound : ∀ k : ℕ, 0 < k →
        μ (Bad T a b k) ≤ ENNReal.ofReal (|(b : ℝ)| / (((b : ℝ) - (a : ℝ)) * (k : ℝ))) := by
      intro k hk
      let BadN : ℕ → Set (ℚ≥0 → S) := fun n ↦
        {ω | ∃ q : Fin (2 * k) → ℚ≥0, StrictMono q ∧ (∀ i, q i ∈ ratGrid (T : ℚ≥0) n) ∧
          ∀ j : Fin k, (b : ℝ) < g ω (q ⟨2 * j.1, by omega⟩) ∧
            g ω (q ⟨2 * j.1 + 1, by omega⟩) < (a : ℝ)}
      have hBadN_mono : Monotone BadN := fun _ _ hmn _ ⟨q, hqm, hqF, hqA⟩ ↦
        ⟨q, hqm, fun i ↦ ratGrid_mono (T : ℚ≥0) hmn (hqF i), hqA⟩
      have hBad_eq : Bad T a b k = ⋃ n, BadN n := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Bad, BadN]
        refine ⟨fun ⟨q, hqm, hqT, hqA⟩ ↦ ?_,
          fun ⟨n, q, hqm, hqF, hqA⟩ ↦ ⟨q, hqm, fun i ↦ ratGrid_le (T : ℚ≥0) n (hqF i), hqA⟩⟩
        choose fn hfn using fun i : Fin (2 * k) ↦ exists_mem_ratGrid (T : ℚ≥0) (hqT i)
        exact ⟨Finset.univ.sup fn, q, hqm, fun i ↦ ratGrid_mono (T : ℚ≥0)
          (Finset.le_sup (f := fn) (Finset.mem_univ i)) (hfn i), hqA⟩
      rw [hBad_eq, hBadN_mono.measure_iUnion]
      refine iSup_le fun n ↦ ?_
      let F := ratGrid (T : ℚ≥0) n
      let t := finGridSeq F (zero_mem_ratGrid (T : ℚ≥0) n)
      let N := (F.sort (· ≤ ·)).length
      have hsubm : Submartingale (fun m ω ↦ -(g ω (t m))) _ μ :=
        (rationalPathMeasure_supermartingale_of_monotone p hp_ck hS₀ hinv hx
          hα hu_meas hu_bounds hsuper (finGridSeq_mono F (zero_mem_ratGrid (T : ℚ≥0) n))).neg
      have hlt_ab : (-(b : ℝ)) < (-(a : ℝ)) := neg_lt_neg habR
      let U : (ℚ≥0 → S) → ℕ := upcrossingsBefore (-(b : ℝ)) (-(a : ℝ)) (fun m ω ↦ -(g ω (t m))) N
      have hsub_set : BadN n ⊆ {ω | (k : ℝ) ≤ (U ω : ℝ)} := fun ω ⟨q, hqm, hqF, hqA⟩ ↦ by
        choose idx hidx_lt hidx_eq using
          fun i : Fin (2 * k) ↦ exists_finGridSeq_eq F (zero_mem_ratGrid (T : ℚ≥0) n) (hqF i)
        have hidx_mono : StrictMono idx := fun i j hij ↦ by
          by_contra! hle
          exact not_lt_of_ge (by rw [← hidx_eq j, ← hidx_eq i]; exact finGridSeq_mono _ _ hle)
            (hqm hij)
        refine (Nat.cast_le (α := ℝ)).mpr (le_upcrossingsBefore_of_alt (f := fun m ω ↦ -(g ω (t m)))
          hlt_ab k N idx hidx_mono hidx_lt fun j ↦ ?_)
        have hj := hqA j
        dsimp only [t]
        rw [hidx_eq ⟨2 * j.1, by omega⟩, hidx_eq ⟨2 * j.1 + 1, by omega⟩]
        exact ⟨neg_lt_neg hj.1, neg_lt_neg hj.2⟩
      have hdoob := hsubm.mul_integral_upcrossingsBefore_le_integral_pos_part (-(b : ℝ))
        (-(a : ℝ)) N
      rw [show (-(a : ℝ)) - (-(b : ℝ)) = (b : ℝ) - (a : ℝ) by ring] at hdoob
      have hpos_le : ∫ ω, (-(g ω (t N)) - (-(b : ℝ)))⁺ ∂μ ≤ |(b : ℝ)| := by
        have hint_pos : Integrable (fun ω ↦ (-(g ω (t N)) - (-(b : ℝ)))⁺) μ :=
          (hsubm.sub_martingale (martingale_const _ _ _)).pos.integrable N
        exact (integral_mono hint_pos (integrable_const (μ := μ) |(b : ℝ)|) fun ω ↦
          max_le (by linarith [(hg_bounds ω (t N)).1, le_abs_self (b : ℝ)])
            (abs_nonneg _)).trans_eq (by rw [integral_const, probReal_univ, one_smul])
      have hmarkov : (k : ℝ) * μ.real {ω | (k : ℝ) ≤ (U ω : ℝ)} ≤ ∫ ω, (U ω : ℝ) ∂μ :=
        mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
          (hsubm.stronglyAdapted.integrable_upcrossingsBefore hlt_ab) (k : ℝ)
      have hcomb : (((b : ℝ) - (a : ℝ)) * (k : ℝ)) * μ.real (BadN n) ≤ |(b : ℝ)| := by
        have hm : μ.real (BadN n) ≤ μ.real {ω | (k : ℝ) ≤ (U ω : ℝ)} :=
          ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (μ := μ) hsub_set)
        have hdoob' : ((b : ℝ) - (a : ℝ)) * ∫ ω, (U ω : ℝ) ∂μ ≤ |(b : ℝ)| := hdoob.trans hpos_le
        nlinarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg k)]
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (BadN n))]
      exact ENNReal.ofReal_le_ofReal
        ((le_div_iff₀' (mul_pos hba_pos (Nat.cast_pos.mpr hk))).mpr hcomb)
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) bot_le
    rw [zero_add]
    by_cases hε_top : ε = ⊤
    · simp [hε_top]
    · obtain ⟨k, hk⟩ := exists_nat_gt (|(b : ℝ)| / (((b : ℝ) - (a : ℝ)) * ε.toReal))
      have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
      have hk_pos : 0 < k := by
        by_contra! hk0
        have h0 : (k : ℝ) = 0 := by exact_mod_cast Nat.le_zero.mp hk0
        rw [h0] at hk
        exact not_lt_of_ge (div_nonneg (abs_nonneg _) (mul_nonneg hba_pos.le hε_pos.le)) hk
      have hle_ε : |(b : ℝ)| / (((b : ℝ) - (a : ℝ)) * (k : ℝ)) ≤ ε.toReal := by
        rw [div_le_iff₀ (mul_pos hba_pos (Nat.cast_pos.mpr hk_pos))]
        nlinarith [(div_lt_iff₀ (mul_pos hba_pos hε_pos)).mp hk]
      exact (measure_mono (Set.iInter_subset _ k)).trans ((hBad_bound k hk_pos).trans
        ((ENNReal.ofReal_le_ofReal hle_ε).trans_eq (ENNReal.ofReal_toReal hε_top)))
  have hae_good : ∀ᵐ ω ∂μ, ∀ (T : ℕ) (a b : ℚ), a < b → ∃ k : ℕ, ω ∉ Bad T a b k := by
    rw [ae_all_iff]; intro T; rw [ae_all_iff]; intro a; rw [ae_all_iff]; intro b
    refine ae_iff.mpr ?_
    by_cases hab : a < b
    · convert hBad_zero T a b hab using 2; ext ω; simp [hab]
    · simp [hab]
  filter_upwards [hae_good] with ω hω
  intro t
  have hrecover : ∀ s : Set ℝ≥0,
      (∃ L' : ℝ, Tendsto (g ω) (Filter.comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[s] t)) (𝓝 L')) →
      ∃ L : ℝ, Tendsto (fun q : ℚ≥0 ↦ u (ω q))
        (Filter.comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[s] t)) (𝓝 L) := fun s ⟨L', hL'⟩ ↦
    ⟨Real.exp (α * (t : ℝ)) * L',
      (((((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).tendsto
        t).mono_left nhdsWithin_le_nhds).comp tendsto_comap).mul hL').congr fun q ↦ by
        dsimp [g]; rw [← mul_assoc, ← Real.exp_add,
          show α * ((q : ℝ≥0) : ℝ) + -α * (q : ℝ) = 0 by
            rw [show ((q : ℝ≥0) : ℝ) = (q : ℝ) from map_nnratCast NNReal.toRealHom q]; ring,
          Real.exp_zero, one_mul]⟩
  obtain ⟨T, hT⟩ := exists_nat_gt (t : ℝ)
  have htT : t < (T : ℝ≥0) := by exact_mod_cast hT
  refine ⟨hrecover (Set.Ioi t) (tendsto_of_no_upcrossings Rat.denseRange_cast ?_
      (isBoundedUnder_of ⟨M, fun q ↦ (hg_bounds ω q).2⟩)
      (isBoundedUnder_of ⟨0, fun q ↦ (hg_bounds ω q).1⟩)),
    fun ht_pos ↦ hrecover (Set.Iio t) (tendsto_of_no_upcrossings Rat.denseRange_cast ?_
      (isBoundedUnder_of ⟨M, fun q ↦ (hg_bounds ω q).2⟩)
      (isBoundedUnder_of ⟨0, fun q ↦ (hg_bounds ω q).1⟩))⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab ⟨hfa, hfb⟩
    obtain ⟨k, hk⟩ := hω T a b (by exact_mod_cast hab)
    obtain ⟨q, hqm, hqT, hqA⟩ := exists_alt_in_Ioi htT hfa hfb k
    exact hk ⟨q, hqm, fun i ↦ by exact_mod_cast (hqT i).le, hqA⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab ⟨hfa, hfb⟩
    obtain ⟨k, hk⟩ := hω T a b (by exact_mod_cast hab)
    obtain ⟨q, hqm, hqt, hqA⟩ := exists_alt_in_Iio ht_pos hfa hfb k
    exact hk ⟨q, hqm, fun i ↦ by exact_mod_cast ((hqt i).trans htT).le, hqA⟩

end Supermedian

end InvariantAndDoob

end PaperLib.ProbabilityTheory
