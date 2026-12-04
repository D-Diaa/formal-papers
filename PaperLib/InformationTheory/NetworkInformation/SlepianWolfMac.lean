module

public import PaperLib.InformationTheory.Entropy.Polymatroid
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.MetricSpace.Basic

import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.Entropy.SlepianWolf
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Slepian-Wolf Distributed Source Coding and 2-User Multiple-Access Channels

This module formalizes two foundational theorems of multi-terminal information theory under
standard Lean axioms:
1. **Slepian–Wolf Distributed Source Coding Theorem** (`slepianWolf_converse_fano`,
   `slepianWolf_randomBinning_achievable`, `isSlepianWolfAchievable_iff`) in nats.
2. **2-User Discrete Memoryless Multiple-Access Channel** (`macPentagonRegion_polymatroid`,
   `mac_converse_fano`, `isMACAchievable_mem_closure_convexHull`).
-/

open scoped BigOperators ENNReal NNReal
open InformationTheory

public section

namespace PaperLib.InformationTheory.NetworkInformation

/-! ### Shared PMF Entropy Helpers -/

private lemma sum_map_mul_toReal {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (f : α → β)
    (g : β → ℝ) : (∑ b : β, (p.map f b).toReal * g b) = ∑ a : α, (p a).toReal * g (f a) := by
  classical
  simp_rw [show ∀ b, (p.map f b).toReal * g b = ∑ a, if b = f a then (p a).toReal * g (f a) else 0
    from fun b ↦ by
      rw [show p.map f b = ∑ a, if b = f a then p a else 0 by rw [PMF.map_apply, tsum_fintype],
        ENNReal.toReal_sum fun a _ ↦ by split_ifs <;> simp [p.apply_ne_top], Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs with h <;> simp [h]]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
private lemma sum_map_ite_toReal {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (f : α → β)
    (P : β → Prop) [DecidablePred P] [DecidablePred (fun a ↦ P (f a))] :
    (∑ b : β, if P b then (p.map f b).toReal else 0) =
      ∑ a : α, if P (f a) then (p a).toReal else 0 := by
  simpa only [mul_ite, mul_one, mul_zero] using
    sum_map_mul_toReal p f (fun b ↦ if P b then (1 : ℝ) else 0)
private lemma pmf_bind_pair_apply {α β : Type*} (p : PMF α) (K : α → PMF β) (a : α) (b : β) :
    (p.bind fun x ↦ (K x).map fun y ↦ (x, y)) (a, b) = p a * K a b := by
  classical
  rw [PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single b (fun _ hb' ↦ by simp [hb'.symm])]; simp
  · intro a' ha'; rw [PMF.map_apply]
    simp [show ∀ y, ¬ (a, b) = (a', y) from fun _ h ↦ ha' (Prod.mk.inj h).1.symm]
private lemma pmf_bind_pair_map_fst {α β : Type*} (p : PMF α) (K : α → PMF β) :
    (p.bind fun x ↦ (K x).map fun y ↦ (x, y)).map Prod.fst = p := by
  rw [PMF.map_bind, show (fun x : α ↦ ((K x).map fun y ↦ (x, y)).map Prod.fst) = PMF.pure from
    funext fun x ↦ by rw [PMF.map_comp]; exact PMF.map_const (K x) x, PMF.bind_pure]
private lemma pmf_prod_map_fst {α β : Type*} [Finite β] (p : PMF α) (q : PMF β) :
    (p.prod q).map Prod.fst = p := by
  have _ : Fintype β := Fintype.ofFinite β; ext x; rw [PMF.map_fst_apply_fintype]
  simp_rw [PMF.prod_apply, ← Finset.mul_sum]
  rw [show ∑ y : β, q y = 1 by simpa [tsum_fintype] using PMF.tsum_coe q, mul_one]
private lemma pmf_prod_map_snd {α β : Type*} [Finite α] (p : PMF α) (q : PMF β) :
    (p.prod q).map Prod.snd = q := by
  have _ : Fintype α := Fintype.ofFinite α; ext y; rw [PMF.map_snd_apply_fintype]
  simp_rw [PMF.prod_apply, ← Finset.sum_mul]
  rw [show ∑ x : α, p x = 1 by simpa [tsum_fintype] using PMF.tsum_coe p, one_mul]
private lemma pmfShannonEntropyReal_bind_pair {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (K : α → PMF β) :
    pmfShannonEntropyReal (p.bind fun x ↦ (K x).map fun y ↦ (x, y)) =
      pmfShannonEntropyReal p + ∑ a : α, (p a).toReal * pmfShannonEntropyReal (K a) := by
  rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type]
  simp_rw [show ∀ (a : α) (b : β),
      Real.negMulLog ((p.bind fun x ↦ (K x).map fun y ↦ (x, y)) (a, b)).toReal =
        (K a b).toReal * Real.negMulLog (p a).toReal +
          (p a).toReal * Real.negMulLog (K a b).toReal from fun a b ↦ by
    rw [pmf_bind_pair_apply, ENNReal.toReal_mul]
    by_cases ha : (p a).toReal = 0 <;> by_cases hb : (K a b).toReal = 0
    · simp [ha, hb, Real.negMulLog]
    · simp [ha, Real.negMulLog]
    · simp [hb, Real.negMulLog]
    · simp only [Real.negMulLog]
      rw [Real.log_mul ha hb]
      ring,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    fun a ↦ (K a).sum_toReal_eq_one, one_mul, pmfShannonEntropyReal_def]
private lemma pmfShannonEntropyReal_prod {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (q : PMF β) :
    pmfShannonEntropyReal (p.prod q) = pmfShannonEntropyReal p + pmfShannonEntropyReal q := by
  rw [show p.prod q = p.bind fun x ↦ q.map fun y ↦ (x, y) by
      ext ⟨a, b⟩; rw [PMF.prod_apply, pmf_bind_pair_apply],
    pmfShannonEntropyReal_bind_pair, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]
private lemma pmfShannonEntropyReal_strong_subadd {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] (r : PMF ((α × β) × γ)) :
    pmfShannonEntropyReal r + pmfShannonEntropyReal (r.map Prod.snd) ≤
      pmfShannonEntropyReal (r.map fun z ↦ (z.1.1, z.2)) +
        pmfShannonEntropyReal (r.map fun z ↦ (z.1.2, z.2)) := by
  let _ : MeasurableSpace α := ⊤; have _ : DiscreteMeasurableSpace α := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace β := ⊤; have _ : DiscreteMeasurableSpace β := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace γ := ⊤; have _ : DiscreteMeasurableSpace γ := ⟨fun _ ↦ trivial⟩
  have h := condMutualInfoRVReal_nonneg (P := r.toMeasure) (U := fun z ↦ z.1.1)
    (V := fun z ↦ z.1.2) (W := Prod.snd) Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  rw [condMutualInfoRVReal_eq_joint Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable] at h
  simp only [shannonEntropyRVReal_def, PMF.toMeasure_map _ _ Measurable.of_discrete,
    shannonEntropyReal_toMeasure] at h
  rw [show r.map (fun ω ↦ ((ω.1.1, ω.1.2), ω.2)) = r from PMF.map_id r] at h; linarith
private lemma pmfShannonEntropyReal_le_add_marginals {α β : Type*} [Fintype α] [Fintype β]
    (q : PMF (α × β)) : pmfShannonEntropyReal q ≤
      pmfShannonEntropyReal (q.map Prod.fst) + pmfShannonEntropyReal (q.map Prod.snd) := by
  let _ : MeasurableSpace α := ⊤; have _ : DiscreteMeasurableSpace α := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace β := ⊤; have _ : DiscreteMeasurableSpace β := ⟨fun _ ↦ trivial⟩
  have h := shannonEntropyRVReal_prod_le_add (P := q.toMeasure) (U := Prod.fst) (V := Prod.snd)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  simp only [shannonEntropyRVReal_def, PMF.toMeasure_map _ _ Measurable.of_discrete,
    shannonEntropyReal_toMeasure] at h
  rwa [show q.map (fun ω ↦ (ω.1, ω.2)) = q from PMF.map_id q] at h
private lemma pmf_pi_map_comp {α β : Type*} [Finite α] {n : ℕ} (p : PMF α) (f : α → β) :
    (PMF.pi (fun _ : Fin n ↦ p)).map (fun w t ↦ f (w t)) = PMF.pi (fun _ : Fin n ↦ p.map f) := by
  have _ : Fintype α := Fintype.ofFinite α; classical
  ext y; rw [PMF.map_apply, tsum_fintype, PMF.pi_apply]
  trans ∑ w : Fin n → α, ∏ t : Fin n, if y t = f (w t) then p (w t) else 0
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases h : y = fun t ↦ f (w t)
    · subst h; simp [PMF.pi_apply]
    · obtain ⟨t, ht⟩ := not_forall.mp fun hall ↦ h (funext hall)
      simp only [h, ↓reduceIte]; exact (Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])).symm
  · rw [← Fintype.prod_sum (fun (t : Fin n) (a : α) ↦ if y t = f a then p a else 0)]
    exact Finset.prod_congr rfl fun _ _ ↦ by rw [PMF.map_apply, tsum_fintype]
private lemma pmf_pi_map_eval {α : Type*} [Finite α] {n : ℕ} (p : Fin n → PMF α) (t : Fin n) :
    (PMF.pi p).map (fun y ↦ y t) = p t := by
  have _ : Fintype α := Fintype.ofFinite α; classical
  ext y; rw [PMF.map_apply, tsum_fintype]
  trans ∑ w : Fin n → α, ∏ s : Fin n,
      if s = t then (if y = w s then p s (w s) else 0) else p s (w s)
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases h : y = w t
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h', PMF.pi_apply]
      exact Finset.prod_congr rfl fun s _ ↦ by by_cases hs : s = t <;> simp [hs, h]
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
      exact (Finset.prod_eq_zero (Finset.mem_univ t) (by simp [h])).symm
  · rw [← Fintype.prod_sum (fun (s : Fin n) (a : α) ↦
        if s = t then (if y = a then p s a else 0) else p s a),
      Finset.prod_eq_single t (fun s _ hs ↦ by
        simp [hs, show ∑ a : α, p s a = 1 by simpa [tsum_fintype] using PMF.tsum_coe (p s)])
        (fun h ↦ absurd (Finset.mem_univ t) h)]; simp

/-! ### Section 1: Discrete Memoryless Correlated Sources and Slepian–Wolf Theorem -/

/-- The Slepian–Wolf achievable rate region (in nats) for a correlated source `q : PMF (X × Y)`. -/
def slepianWolfRateRegion {X Y : Type*} [Fintype X] [Fintype Y] (q : PMF (X × Y)) : Set (ℝ × ℝ) :=
  {R | pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.snd) ≤ R.1 ∧
    pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.fst) ≤ R.2 ∧
    pmfShannonEntropyReal q ≤ R.1 + R.2}
/-- Definitional equation for `slepianWolfRateRegion`. -/
theorem slepianWolfRateRegion_def {X Y : Type*} [Fintype X] [Fintype Y] (q : PMF (X × Y)) :
    slepianWolfRateRegion q = {R | pmfShannonEntropyReal q -
      pmfShannonEntropyReal (q.map Prod.snd) ≤ R.1 ∧ pmfShannonEntropyReal q -
      pmfShannonEntropyReal (q.map Prod.fst) ≤ R.2 ∧ pmfShannonEntropyReal q ≤ R.1 + R.2} := by rfl
/-- Membership characterization for `slepianWolfRateRegion`. -/
@[grind =]
theorem mem_slepianWolfRateRegion_iff {X Y : Type*} [Fintype X] [Fintype Y]
    (q : PMF (X × Y)) (R : ℝ × ℝ) : R ∈ slepianWolfRateRegion q ↔
      pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.snd) ≤ R.1 ∧
      pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.fst) ≤ R.2 ∧
      pmfShannonEntropyReal q ≤ R.1 + R.2 := by rfl
/-- The Slepian–Wolf rate region is convex. -/
theorem convex_slepianWolfRateRegion {X Y : Type*} [Fintype X] [Fintype Y] (q : PMF (X × Y)) :
    Convex ℝ (slepianWolfRateRegion q) := by
  rintro R₁ ⟨h1, h2, h3⟩ R₂ ⟨h4, h5, h6⟩ a b ha hb hab
  have hlin : ∀ {c x y : ℝ}, c ≤ x → c ≤ y → c ≤ a * x + b * y := fun hx hy ↦ by
    have := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    rwa [← add_mul, hab, one_mul] at this
  simp only [mem_slepianWolfRateRegion_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, smul_eq_mul]; exact ⟨hlin h1 h4, hlin h2 h5, by linarith [hlin h3 h6]⟩
/-- Upward closure of the Slepian–Wolf rate region. -/
theorem slepianWolfRateRegion_mono {X Y : Type*} [Fintype X] [Fintype Y] (q : PMF (X × Y))
    {R R' : ℝ × ℝ} (hR : R ∈ slepianWolfRateRegion q) (h1 : R.1 ≤ R'.1) (h2 : R.2 ≤ R'.2) :
    R' ∈ slepianWolfRateRegion q := ⟨hR.1.trans h1, hR.2.1.trans h2, by linarith [hR.2.2]⟩
/-- Swap symmetry of the Slepian–Wolf rate region under exchanging the two sources. -/
theorem mem_slepianWolfRateRegion_swap_iff {X Y : Type*} [Fintype X] [Fintype Y]
    (q : PMF (X × Y)) (R : ℝ × ℝ) :
    R ∈ slepianWolfRateRegion (q.map Prod.swap) ↔ (R.2, R.1) ∈ slepianWolfRateRegion q := by
  simp only [mem_slepianWolfRateRegion_iff,
    pmfShannonEntropyReal_map_of_injective q Prod.swap_injective,
    show (q.map Prod.swap).map Prod.fst = q.map Prod.snd by rw [PMF.map_comp]; rfl,
    show (q.map Prod.swap).map Prod.snd = q.map Prod.fst by rw [PMF.map_comp]; rfl]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1, by linarith⟩, fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1, by linarith⟩⟩
/-- First corner point `(H(X | Y), H(Y))` of the Slepian–Wolf rate region. -/
theorem corner_fst_mem_slepianWolfRateRegion {X Y : Type*} [Fintype X] [Fintype Y]
    (q : PMF (X × Y)) : (pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.snd),
      pmfShannonEntropyReal (q.map Prod.snd)) ∈ slepianWolfRateRegion q :=
  ⟨le_rfl, by linarith [pmfShannonEntropyReal_le_add_marginals q], by linarith⟩
/-- Second corner point `(H(X), H(Y | X))` of the Slepian–Wolf rate region. -/
theorem corner_snd_mem_slepianWolfRateRegion {X Y : Type*} [Fintype X] [Fintype Y]
    (q : PMF (X × Y)) : (pmfShannonEntropyReal (q.map Prod.fst),
      pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.fst)) ∈
      slepianWolfRateRegion q :=
  ⟨by linarith [pmfShannonEntropyReal_le_add_marginals q], le_rfl, by linarith⟩
/-- A blocklength-`n` distributed source code with two separate encoders and one joint decoder. -/
@[ext]
structure SlepianWolfCode (X Y : Type*) (n M₁ M₂ : ℕ) where
  /-- First source block encoder. -/
  enc₁ : (Fin n → X) → Fin M₁
  /-- Second source block encoder. -/
  enc₂ : (Fin n → Y) → Fin M₂
  /-- Joint block decoder. -/
  dec : Fin M₁ × Fin M₂ → (Fin n → X) × (Fin n → Y)
/-- Block decoding error probability of `C` under `PMF.pi (fun _ : Fin n ↦ q)`. -/
noncomputable def slepianWolfErrorProb {X Y : Type*} [Fintype X] [Fintype Y] (q : PMF (X × Y))
    {n M₁ M₂ : ℕ} (C : SlepianWolfCode X Y n M₁ M₂) : ℝ := by
  classical
  exact ∑ w : Fin n → X × Y, if C.dec (C.enc₁ (fun t ↦ (w t).1), C.enc₂ (fun t ↦ (w t).2)) ≠
    (fun t ↦ (w t).1, fun t ↦ (w t).2) then (PMF.pi (fun _ : Fin n ↦ q) w).toReal else 0
/-- Definitional equation for `slepianWolfErrorProb`. -/
theorem slepianWolfErrorProb_def {X Y : Type*} [Fintype X] [Fintype Y] (q : PMF (X × Y))
    {n M₁ M₂ : ℕ} (C : SlepianWolfCode X Y n M₁ M₂) : slepianWolfErrorProb q C = by
      classical
      exact ∑ w : Fin n → X × Y, if C.dec (C.enc₁ (fun t ↦ (w t).1), C.enc₂ (fun t ↦ (w t).2)) ≠
        (fun t ↦ (w t).1, fun t ↦ (w t).2) then (PMF.pi (fun _ : Fin n ↦ q) w).toReal else 0 := by
  rfl
/-- Nonnegativity of `slepianWolfErrorProb`. -/
theorem slepianWolfErrorProb_nonneg {X Y : Type*} [Fintype X] [Fintype Y] (q : PMF (X × Y))
    {n M₁ M₂ : ℕ} (C : SlepianWolfCode X Y n M₁ M₂) : 0 ≤ slepianWolfErrorProb q C := by
  classical
  rw [slepianWolfErrorProb_def]
  exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
/-- Upper bound `slepianWolfErrorProb q C ≤ 1`. -/
theorem slepianWolfErrorProb_le_one {X Y : Type*} [Fintype X] [Fintype Y] (q : PMF (X × Y))
    {n M₁ M₂ : ℕ} (C : SlepianWolfCode X Y n M₁ M₂) : slepianWolfErrorProb q C ≤ 1 := by
  classical
  rw [slepianWolfErrorProb_def, ← (PMF.pi (fun _ : Fin n ↦ q)).sum_toReal_eq_one]
  exact Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
/-- Asymptotic achievability of a rate pair `R : ℝ × ℝ` (in nats) for a correlated source `q`. -/
def IsSlepianWolfAchievable {X Y : Type*} [Fintype X] [Fintype Y] (q : PMF (X × Y))
    (R : ℝ × ℝ) : Prop :=
  ∀ ε > 0, ∀ N : ℕ, ∃ (n M₁ M₂ : ℕ) (C : SlepianWolfCode X Y n M₁ M₂),
    N ≤ n ∧ 1 ≤ n ∧ 1 ≤ M₁ ∧ 1 ≤ M₂ ∧ Real.log (M₁ : ℝ) / (n : ℝ) ≤ R.1 + ε ∧
    Real.log (M₂ : ℝ) / (n : ℝ) ≤ R.2 + ε ∧ slepianWolfErrorProb q C ≤ ε
/-- Definitional equation for `IsSlepianWolfAchievable`. -/
theorem isSlepianWolfAchievable_def {X Y : Type*} [Fintype X] [Fintype Y] (q : PMF (X × Y))
    (R : ℝ × ℝ) : IsSlepianWolfAchievable q R =
      ∀ ε > 0, ∀ N : ℕ, ∃ (n M₁ M₂ : ℕ) (C : SlepianWolfCode X Y n M₁ M₂),
        N ≤ n ∧ 1 ≤ n ∧ 1 ≤ M₁ ∧ 1 ≤ M₂ ∧ Real.log (M₁ : ℝ) / (n : ℝ) ≤ R.1 + ε ∧
        Real.log (M₂ : ℝ) / (n : ℝ) ≤ R.2 + ε ∧ slepianWolfErrorProb q C ≤ ε := by rfl
private lemma slepianWolfErrorProb_swap {X Y : Type*} [Fintype X] [Fintype Y] (q : PMF (X × Y))
    {n M₁ M₂ : ℕ} (C : SlepianWolfCode X Y n M₁ M₂) :
    slepianWolfErrorProb (q.map Prod.swap)
      ⟨C.enc₂, C.enc₁, fun b ↦ (C.dec (b.2, b.1)).swap⟩ = slepianWolfErrorProb q C := by
  classical
  rw [slepianWolfErrorProb_def, slepianWolfErrorProb_def, ← pmf_pi_map_comp q Prod.swap,
    sum_map_ite_toReal (PMF.pi fun _ : Fin n ↦ q) (fun w t ↦ (w t).swap)]
  exact Finset.sum_congr rfl fun _ _ ↦ if_congr (by
    simp only [ne_eq, Prod.swap_eq_iff_eq_swap, Prod.swap_prod_mk, Prod.fst_swap, Prod.snd_swap])
    rfl rfl
private lemma slepianWolf_converse_fano_fst {X Y : Type*} [Fintype X] [Fintype Y]
    (q : PMF (X × Y)) {n M₁ M₂ : ℕ} (C : SlepianWolfCode X Y n M₁ M₂) :
    (n : ℝ) * (pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.snd)) ≤
      Real.log (M₁ : ℝ) + Real.log 2 +
        slepianWolfErrorProb q C * ((n : ℝ) * Real.log (Fintype.card X)) := by
  classical
  have : Nonempty X := ⟨q.support_nonempty.some.1⟩; let qn := PMF.pi (fun _ : Fin n ↦ q)
  let f₁ : (Fin n → X × Y) → (Fin n → X) × ((Fin n → Y) × Fin M₁) :=
    fun w ↦ (fun t ↦ (w t).1, (fun t ↦ (w t).2, C.enc₁ (fun t ↦ (w t).1)))
  have hfano := pmfShannonEntropyReal_sub_snd_le_fano (qn.map f₁)
    (fun yb ↦ (C.dec (yb.2, C.enc₂ yb.1)).1)
  have hpe_le : (∑ z, if z.1 ≠ (C.dec (z.2.2, C.enc₂ z.2.1)).1 then (qn.map f₁ z).toReal else 0) ≤
      slepianWolfErrorProb q C := by
    rw [sum_map_ite_toReal qn f₁, slepianWolfErrorProb_def]
    exact Finset.sum_le_sum fun _ _ ↦ by
      split_ifs with h1 h2 <;> [exact le_rfl;
        exact absurd (congrArg Prod.fst (not_ne_iff.mp h2)).symm h1;
        exact ENNReal.toReal_nonneg; exact le_rfl]
  have hr₁_snd : pmfShannonEntropyReal ((qn.map f₁).map Prod.snd) ≤
      (n : ℝ) * pmfShannonEntropyReal (q.map Prod.snd) + Real.log (M₁ : ℝ) := by
    have hsub := pmfShannonEntropyReal_le_add_marginals ((qn.map f₁).map Prod.snd)
    have h2 := pmfShannonEntropyReal_le_log_card (((qn.map f₁).map Prod.snd).map Prod.snd)
    rw [show ((qn.map f₁).map Prod.snd).map Prod.fst = PMF.pi (fun _ : Fin n ↦ q.map Prod.snd) by
        rw [← pmf_pi_map_comp q Prod.snd]; simp [f₁, PMF.map_comp]; rfl,
      pmfShannonEntropyReal_pi_const] at hsub; rw [Fintype.card_fin] at h2; linarith
  rw [pmfShannonEntropyReal_map_of_injective qn (fun _ _ h ↦ funext fun t ↦ Prod.ext
      (congrFun (Prod.mk.inj h).1 t) (congrFun (Prod.mk.inj (Prod.mk.inj h).2).1 t)),
    pmfShannonEntropyReal_pi_const, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Real.log_pow] at hfano
  linarith [mul_le_mul_of_nonneg_right hpe_le (mul_nonneg (Nat.cast_nonneg n)
    (Real.log_nonneg (Nat.one_le_cast.mpr (Fintype.card_pos (α := X)))))]

/-- Finite-blocklength Fano converse for any Slepian–Wolf block code `C`. -/
theorem slepianWolf_converse_fano_block {X Y : Type*} [Fintype X] [Fintype Y]
    (q : PMF (X × Y)) {n M₁ M₂ : ℕ} (C : SlepianWolfCode X Y n M₁ M₂) :
    let pe := slepianWolfErrorProb q C
    (n : ℝ) * (pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.snd)) ≤
      Real.log (M₁ : ℝ) + Real.log 2 + pe * ((n : ℝ) * Real.log (Fintype.card X)) ∧
    (n : ℝ) * (pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.fst)) ≤
      Real.log (M₂ : ℝ) + Real.log 2 + pe * ((n : ℝ) * Real.log (Fintype.card Y)) ∧
    (n : ℝ) * pmfShannonEntropyReal q ≤ Real.log (M₁ : ℝ) + Real.log (M₂ : ℝ) + Real.log 2 +
      pe * ((n : ℝ) * Real.log (Fintype.card (X × Y))) := by
  classical
  have : Nonempty X := ⟨q.support_nonempty.some.1⟩; have : Nonempty Y := ⟨q.support_nonempty.some.2⟩
  have h2 := slepianWolf_converse_fano_fst (q.map Prod.swap)
    ⟨C.enc₂, C.enc₁, fun b ↦ (C.dec (b.2, b.1)).swap⟩
  rw [slepianWolfErrorProb_swap, pmfShannonEntropyReal_map_of_injective q Prod.swap_injective,
    show (q.map Prod.swap).map Prod.snd = q.map Prod.fst by rw [PMF.map_comp]; rfl] at h2
  have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero fun h ↦
    (h ▸ C.enc₁ fun _ ↦ q.support_nonempty.some.1).elim0
  have hM₂ : 0 < M₂ := Nat.pos_of_ne_zero fun h ↦
    (h ▸ C.enc₂ fun _ ↦ q.support_nonempty.some.2).elim0
  let qn := PMF.pi (fun _ : Fin n ↦ q)
  let f₃ : (Fin n → X × Y) → ((Fin n → X) × (Fin n → Y)) × (Fin M₁ × Fin M₂) :=
    fun w ↦ ((fun t ↦ (w t).1, fun t ↦ (w t).2), (C.enc₁ fun t ↦ (w t).1, C.enc₂ fun t ↦ (w t).2))
  have hfano := pmfShannonEntropyReal_sub_snd_le_fano (qn.map f₃) C.dec
  have hr₃ := pmfShannonEntropyReal_le_log_card ((qn.map f₃).map Prod.snd)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul,
    Real.log_mul (Nat.cast_pos.mpr hM₁).ne' (Nat.cast_pos.mpr hM₂).ne'] at hr₃
  rw [show (∑ z, if z.1 ≠ C.dec z.2 then (qn.map f₃ z).toReal else 0) = slepianWolfErrorProb q C by
      rw [sum_map_ite_toReal qn f₃, slepianWolfErrorProb_def]
      exact Finset.sum_congr rfl fun _ _ ↦ if_congr ne_comm rfl rfl,
    pmfShannonEntropyReal_map_of_injective qn (fun _ _ h ↦ funext fun t ↦ by
      have h1 := Prod.mk.inj (Prod.mk.inj h).1; exact Prod.ext (congrFun h1.1 t) (congrFun h1.2 t)),
    pmfShannonEntropyReal_pi_const, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, ← mul_pow, Nat.cast_pow, Real.log_pow, ← Fintype.card_prod] at hfano
  exact ⟨slepianWolf_converse_fano_fst q C, h2, by linarith⟩

/-- **Slepian–Wolf Fano converse**: every achievable rate pair lies in `slepianWolfRateRegion q`. -/
theorem slepianWolf_converse_fano {X Y : Type*} [Fintype X] [Fintype Y]
    (q : PMF (X × Y)) {R : ℝ × ℝ} (hR : IsSlepianWolfAchievable q R) :
    R ∈ slepianWolfRateRegion q := by
  have : Nonempty X := ⟨q.support_nonempty.some.1⟩; have : Nonempty Y := ⟨q.support_nonempty.some.2⟩
  have hbound : ∀ {a b L : ℝ}, 0 ≤ L →
      (∀ ε > 0, ∃ (n : ℕ) (rate pe : ℝ), max 1 (Nat.ceil (Real.log 2 / ε)) ≤ n ∧
        rate ≤ b + 2 * ε ∧ pe ≤ ε ∧
        (n : ℝ) * a ≤ (n : ℝ) * rate + Real.log 2 + pe * ((n : ℝ) * L)) → a ≤ b := by
    intro a b L hL h; by_contra hlt; push Not at hlt
    set C : ℝ := 3 + L; have hC : 0 < 1 + C := by linarith
    set ε : ℝ := (a - b) / (2 * (1 + C)); have hε : 0 < ε := by positivity
    obtain ⟨n, rate, pe, hN, hrate, hpe, hblk⟩ := h ε hε
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((le_max_left _ _).trans hN)
    have hlog : Real.log 2 / (n : ℝ) ≤ ε := (div_le_iff₀ hn_pos).mpr (by
      linarith [(div_le_iff₀ hε).mp ((Nat.le_ceil _).trans
        (Nat.cast_le.mpr ((le_max_right _ _).trans hN)))])
    have hall : a ≤ rate + Real.log 2 / (n : ℝ) + pe * L := (mul_le_mul_iff_of_pos_left hn_pos).mp
      (by rw [show (n : ℝ) * (rate + Real.log 2 / (n : ℝ) + pe * L) =
        (n : ℝ) * rate + Real.log 2 + pe * ((n : ℝ) * L) by field_simp [hn_pos.ne']]; linarith)
    have hmul : ε * C ≤ (a - b) / 2 := (mul_le_mul_of_nonneg_left (by linarith : C ≤ 1 + C)
      hε.le).trans_eq (by dsimp only [ε]; field_simp [hC.ne'])
    linarith [mul_le_mul_of_nonneg_right hpe hL]
  refine ⟨hbound (Real.log_nonneg (Nat.one_le_cast.mpr (Fintype.card_pos (α := X)))) fun ε hε ↦ ?_,
    hbound (Real.log_nonneg (Nat.one_le_cast.mpr (Fintype.card_pos (α := Y)))) fun ε hε ↦ ?_,
    hbound (Real.log_nonneg (Nat.one_le_cast.mpr (Fintype.card_pos (α := X × Y)))) fun ε hε ↦ ?_⟩
  · obtain ⟨n, M₁, _, C, hN, hn, -, -, hR1, -, herr⟩ := hR ε hε (max 1 (Nat.ceil (Real.log 2 / ε)))
    exact ⟨n, Real.log (M₁ : ℝ) / (n : ℝ), slepianWolfErrorProb q C, hN, by linarith, herr, by
      rw [mul_div_cancel₀ _ (Nat.cast_pos (α := ℝ) |>.mpr hn).ne']
      exact (slepianWolf_converse_fano_block q C).1⟩
  · obtain ⟨n, _, M₂, C, hN, hn, -, -, -, hR2, herr⟩ := hR ε hε (max 1 (Nat.ceil (Real.log 2 / ε)))
    exact ⟨n, Real.log (M₂ : ℝ) / (n : ℝ), slepianWolfErrorProb q C, hN, by linarith, herr, by
      rw [mul_div_cancel₀ _ (Nat.cast_pos (α := ℝ) |>.mpr hn).ne']
      exact (slepianWolf_converse_fano_block q C).2.1⟩
  · obtain ⟨n, M₁, M₂, C, hN, hn, -, -, hR1, hR2, herr⟩ :=
      hR ε hε (max 1 (Nat.ceil (Real.log 2 / ε)))
    exact ⟨n, Real.log (M₁ : ℝ) / (n : ℝ) + Real.log (M₂ : ℝ) / (n : ℝ), slepianWolfErrorProb q C,
      hN, by linarith, herr, by
      rw [mul_add, mul_div_cancel₀ _ (Nat.cast_pos (α := ℝ) |>.mpr hn).ne',
        mul_div_cancel₀ _ (Nat.cast_pos (α := ℝ) |>.mpr hn).ne']
      exact (slepianWolf_converse_fano_block q C).2.2⟩
private lemma sum_ite_le_add {α : Type*} [Fintype α] (f : α → ℝ) (hf : ∀ a, 0 ≤ f a)
    (P Q R : α → Prop) [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (h : ∀ a, P a → Q a ∨ R a) : (∑ a, if P a then f a else 0) ≤
      (∑ a, if Q a then f a else 0) + ∑ a, if R a then f a else 0 := by
  rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun a _ ↦ ?_
  have := hf a; split_ifs with hP hQ hR <;> first | linarith | exact absurd (h a hP) (by tauto)
private lemma exists_binning_le {U V : Type*} [Fintype U] [DecidableEq U] [Nonempty U]
    [Fintype V] (q : PMF (U × V)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, 1 ≤ n → ∃ (M : ℕ) (φ : (Fin n → U) → Fin M)
      (d : ((Fin n → V) × Fin M) → (Fin n → U)), 1 ≤ M ∧
      Real.log (M : ℝ) / (n : ℝ) ≤ pmfShannonEntropyReal q -
        pmfShannonEntropyReal (q.map Prod.snd) + ε ∧
      (∑ w : Fin n → U × V, if (fun t ↦ (w t).1) ≠ d (fun t ↦ (w t).2, φ fun t ↦ (w t).1) then
        (PMF.pi (fun _ : Fin n ↦ q) w).toReal else 0) ≤ ε := by
  let H := pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.snd)
  have hH_nn : 0 ≤ H := sub_nonneg.mpr (pmfShannonEntropyReal_map_le q Prod.snd)
  set δ : ℝ := ε / 2; have hδ : 0 < δ := by positivity
  let Var : ℝ := ∑ z : U × V, (q z).toReal * (condSurprisal q z - H) ^ 2
  refine ⟨max (Nat.ceil (2 * Var / (ε * δ ^ 2))) (Nat.ceil (8 / ε ^ 2)), fun n hn hn1 ↦ ?_⟩
  let M := Nat.floor (Real.exp ((n : ℝ) * (H + ε)))
  have hM : 1 ≤ M :=
    Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr (Real.one_le_exp (by positivity))).ne'
  obtain ⟨φ, d, herr⟩ := exists_slepianWolf_binning hn1 hM q hδ
  refine ⟨M, φ, d, hM, (div_le_iff₀ (Nat.cast_pos (α := ℝ) |>.mpr hn1)).mpr (by
    rw [mul_comm]
    exact (Real.log_le_log (Nat.cast_pos (α := ℝ) |>.mpr hM)
      (Nat.floor_le (Real.exp_nonneg _))).trans_eq (Real.log_exp _)), ?_⟩
  have hcheb : Var / ((n : ℝ) * δ ^ 2) ≤ ε / 2 := (div_le_iff₀ (by positivity)).mpr (by
    have h1 := mul_le_mul_of_nonneg_left ((Nat.le_ceil _).trans
      (Nat.cast_le.mpr ((le_max_left _ _).trans hn))) (mul_pos (half_pos hε) (sq_pos_of_pos hδ)).le
    rw [show ε / 2 * δ ^ 2 * (2 * Var / (ε * δ ^ 2)) = Var by field_simp [hε.ne', hδ.ne']] at h1
    linarith)
  have hexp : Real.exp ((n : ℝ) * (H + δ)) / (M : ℝ) ≤ 2 * Real.exp (-((n : ℝ) * (ε / 2))) :=
    (div_le_div_of_nonneg_left (Real.exp_nonneg _) (half_pos (Real.exp_pos _))
      (show Real.exp ((n : ℝ) * (H + ε)) / 2 ≤ (M : ℝ) by
        linarith [Nat.lt_floor_add_one (Real.exp ((n : ℝ) * (H + ε))),
          show (1 : ℝ) ≤ (M : ℝ) from Nat.one_le_cast.mpr hM])).trans (by
      rw [div_div_eq_mul_div, mul_comm _ (2 : ℝ), mul_div_assoc, ← Real.exp_sub,
        show (n : ℝ) * (H + δ) - (n : ℝ) * (H + ε) = -((n : ℝ) * (ε / 2)) by dsimp only [δ]; ring])
  have hdec : Real.exp (-((n : ℝ) * (ε / 2))) ≤ ε / 4 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity),
      show (ε / 4)⁻¹ = 4 / ε by field_simp]
    have h2 := mul_le_mul_of_nonneg_right
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))) (half_pos hε).le
    rw [show 8 / ε ^ 2 * (ε / 2) = 4 / ε by field_simp [hε.ne']; norm_num] at h2
    linarith [Real.add_one_le_exp ((n : ℝ) * (ε / 2))]
  dsimp only [Var, H] at hcheb hexp herr; linarith
private lemma exists_slepianWolf_corner_fst_all {X Y : Type*} [Fintype X] [Fintype Y]
    (q : PMF (X × Y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, 1 ≤ n → ∃ (M₁ M₂ : ℕ) (C : SlepianWolfCode X Y n M₁ M₂),
      1 ≤ M₁ ∧ 1 ≤ M₂ ∧ Real.log (M₁ : ℝ) / (n : ℝ) ≤ pmfShannonEntropyReal q -
        pmfShannonEntropyReal (q.map Prod.snd) + ε ∧
      Real.log (M₂ : ℝ) / (n : ℝ) ≤ pmfShannonEntropyReal (q.map Prod.snd) + ε ∧
      slepianWolfErrorProb q C ≤ ε := by
  classical
  have : Nonempty X := ⟨q.support_nonempty.some.1⟩; have : Nonempty Y := ⟨q.support_nonempty.some.2⟩
  let qY : PMF (Y × Unit) := q.map fun z ↦ (z.2, ())
  obtain ⟨N₁, hN₁⟩ := exists_binning_le q (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := exists_binning_le qY (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn hn1 ↦ ?_⟩
  obtain ⟨M₁, φ₁, d₁, hM₁, hr₁, he₁⟩ := hN₁ n ((le_max_left _ _).trans hn) hn1
  obtain ⟨M₂, φ₂, d₂, hM₂, hr₂, he₂⟩ := hN₂ n ((le_max_right _ _).trans hn) hn1
  rw [show pmfShannonEntropyReal qY - pmfShannonEntropyReal (qY.map Prod.snd) =
      pmfShannonEntropyReal (q.map Prod.snd) by
        rw [show qY = (q.map Prod.snd).map (·, ()) by simp [qY, PMF.map_comp]; rfl,
          pmfShannonEntropyReal_map_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
          show ((q.map Prod.snd).map (·, ())).map Prod.snd = PMF.pure () by
            rw [PMF.map_comp]; exact PMF.map_const _ (),
          pmfShannonEntropyReal_pure, sub_zero]] at hr₂
  rw [show qY = q.map (fun z ↦ (z.2, ())) from rfl, ← pmf_pi_map_comp q (fun z ↦ (z.2, ())),
    sum_map_ite_toReal] at he₂
  let C : SlepianWolfCode X Y n M₁ M₂ :=
    ⟨φ₁, φ₂, fun b ↦ let y := d₂ (fun _ ↦ (), b.2); (d₁ (y, b.1), y)⟩
  refine ⟨M₁, M₂, C, hM₁, hM₂, by linarith, by linarith, ?_⟩
  have hub := sum_ite_le_add (fun w ↦ (PMF.pi (fun _ : Fin n ↦ q) w).toReal)
    (fun _ ↦ ENNReal.toReal_nonneg) (fun w ↦ C.dec (C.enc₁ (fun t ↦ (w t).1),
      C.enc₂ (fun t ↦ (w t).2)) ≠ (fun t ↦ (w t).1, fun t ↦ (w t).2))
    (fun w ↦ (fun t ↦ (w t).1) ≠ d₁ (fun t ↦ (w t).2, φ₁ fun t ↦ (w t).1))
    (fun w ↦ (fun t ↦ (w t).2) ≠ d₂ (fun _ ↦ (), φ₂ fun t ↦ (w t).2)) fun w h0 ↦ by
      by_contra h; push Not at h; rcases h with ⟨h1, h2⟩
      exact h0 (show (d₁ (d₂ (fun _ ↦ (), φ₂ fun t ↦ (w t).2), φ₁ fun t ↦ (w t).1),
        d₂ (fun _ ↦ (), φ₂ fun t ↦ (w t).2)) = _ by rw [← h2, ← h1])
  rw [slepianWolfErrorProb_def]; linarith
private lemma slepianWolf_concat_error_le {X Y : Type*} [Fintype X] [Fintype Y] (q : PMF (X × Y))
    {n₁ n₂ M₁₁ M₂₁ M₁₂ M₂₂ : ℕ} (C₁ : SlepianWolfCode X Y n₁ M₁₁ M₂₁)
    (C₂ : SlepianWolfCode X Y n₂ M₁₂ M₂₂) :
    ∃ C : SlepianWolfCode X Y (n₁ + n₂) (M₁₁ * M₁₂) (M₂₁ * M₂₂),
      slepianWolfErrorProb q C ≤ slepianWolfErrorProb q C₁ + slepianWolfErrorProb q C₂ := by
  classical
  let C : SlepianWolfCode X Y (n₁ + n₂) (M₁₁ * M₁₂) (M₂₁ * M₂₂) :=
    ⟨fun x ↦ finProdFinEquiv
        (C₁.enc₁ (fun i ↦ x (Fin.castAdd n₂ i)), C₂.enc₁ (fun j ↦ x (Fin.natAdd n₁ j))),
      fun y ↦ finProdFinEquiv
        (C₁.enc₂ (fun i ↦ y (Fin.castAdd n₂ i)), C₂.enc₂ (fun j ↦ y (Fin.natAdd n₁ j))),
      fun b ↦ let a₁ := C₁.dec ((finProdFinEquiv.symm b.1).1, (finProdFinEquiv.symm b.2).1)
        let a₂ := C₂.dec ((finProdFinEquiv.symm b.1).2, (finProdFinEquiv.symm b.2).2)
        (Fin.addCases a₁.1 a₂.1, Fin.addCases a₁.2 a₂.2)⟩
  let eqv : (Fin (n₁ + n₂) → X × Y) ≃ (Fin n₁ → X × Y) × (Fin n₂ → X × Y) :=
    ⟨fun w ↦ (fun i ↦ w (Fin.castAdd n₂ i), fun j ↦ w (Fin.natAdd n₁ j)),
      fun uv ↦ Fin.addCases uv.1 uv.2,
      fun _ ↦ funext fun i ↦ by refine Fin.addCases ?_ ?_ i <;> simp,
      fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)⟩
  have hpi : (PMF.pi (fun _ : Fin (n₁ + n₂) ↦ q)).map eqv =
      (PMF.pi (fun _ : Fin n₁ ↦ q)).prod (PMF.pi (fun _ : Fin n₂ ↦ q)) := by
    ext ⟨u, v⟩
    rw [PMF.map_apply, tsum_eq_single (eqv.symm (u, v)) (fun w hw ↦ by
        simp [show ¬ (u, v) = eqv w from fun h ↦ hw (eqv.injective (by simp [← h]))])]
    simp only [eqv.apply_symm_apply, ↓reduceIte, PMF.prod_apply, PMF.pi_apply, Fin.prod_univ_add]
    congr 1 <;> exact Finset.prod_congr rfl fun _ _ ↦ by simp [eqv]
  refine ⟨C, ?_⟩
  rw [slepianWolfErrorProb_def, slepianWolfErrorProb_def, slepianWolfErrorProb_def,
    ← show (PMF.pi (fun _ : Fin (n₁ + n₂) ↦ q)).map (Prod.fst ∘ eqv) = PMF.pi (fun _ : Fin n₁ ↦ q)
      by rw [← PMF.map_comp, hpi, pmf_prod_map_fst],
    ← show (PMF.pi (fun _ : Fin (n₁ + n₂) ↦ q)).map (Prod.snd ∘ eqv) = PMF.pi (fun _ : Fin n₂ ↦ q)
      by rw [← PMF.map_comp, hpi, pmf_prod_map_snd], sum_map_ite_toReal, sum_map_ite_toReal]
  exact sum_ite_le_add _ (fun _ ↦ ENNReal.toReal_nonneg) _ _ _ fun w h0 ↦ by
    by_contra h; push Not at h; rcases h with ⟨h1, h2⟩
    simp only [eqv, Function.comp_apply, Equiv.coe_fn_mk] at h1 h2
    refine h0 (by dsimp only [C]; simp only [Equiv.symm_apply_apply, h1, h2]
                  exact Prod.ext (funext fun i ↦ by refine Fin.addCases ?_ ?_ i <;> simp)
                    (funext fun i ↦ by refine Fin.addCases ?_ ?_ i <;> simp))

/-- **Slepian–Wolf random-binning achievability theorem** (Slepian and Wolf, 1973; Cover, 1975):
every rate pair `R ∈ slepianWolfRateRegion q` is achievable by separate block encoders and a
joint typicality decoder. -/
theorem slepianWolf_randomBinning_achievable {X Y : Type*} [Fintype X] [Fintype Y]
    (q : PMF (X × Y)) {R : ℝ × ℝ} (hR : R ∈ slepianWolfRateRegion q) :
    IsSlepianWolfAchievable q R := by
  classical
  intro ε hε N; obtain ⟨hR1, hR2, hRsum⟩ := (mem_slepianWolfRateRegion_iff q R).mp hR
  let H₁ := pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.snd)
  let H₂ := pmfShannonEntropyReal (q.map Prod.snd)
  let H₁' := pmfShannonEntropyReal (q.map Prod.fst)
  let H₂' := pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.fst)
  have hsub := pmfShannonEntropyReal_le_add_marginals q
  have hα : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1 - t) * H₁ + t * H₁' ≤ R.1 ∧
      (1 - t) * H₂ + t * H₂' ≤ R.2 := by
    by_cases heq : H₁ = H₁'
    · exact ⟨0, le_rfl, zero_le_one, by linarith, by linarith⟩
    · have hp : 0 < H₁' - H₁ := sub_pos.mpr (lt_of_le_of_ne (by linarith) heq)
      set u := (R.1 - H₁) / (H₁' - H₁)
      refine ⟨min 1 u, le_min zero_le_one (div_nonneg (by linarith) hp.le),
        min_le_left _ _, ?_, ?_⟩ <;> rcases min_cases 1 u with ⟨h, hle⟩ | ⟨h, _⟩
      · rw [h]; have := (le_div_iff₀ hp).mp hle; linarith
      · rw [h]; dsimp only [u]; field_simp [hp.ne']; ring_nf; linarith
      · rw [h]; linarith
      · rw [h, show (1 - u) * H₂ + u * H₂' = H₁ + H₂ - R.1 by
          have : H₂ - H₂' = H₁' - H₁ := by dsimp only [H₁, H₂, H₁', H₂']; ring
          dsimp only [u]; field_simp [hp.ne']; linarith [this]]; dsimp only [H₁, H₂]; linarith
  obtain ⟨t, ht0, ht1, htR1, htR2⟩ := hα
  let S : ℝ := 1 + |H₁' - H₁| + |H₂' - H₂|; have hS : 0 < S := by positivity
  let m : ℕ := max 2 (Nat.ceil (2 * S / ε)); have hm2 : 2 ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let k : ℕ := max 1 (min (m - 1) (Nat.floor ((m : ℝ) * t)))
  have hk1 : 1 ≤ k := le_max_left _ _; have hkm : k ≤ m - 1 := max_le (by omega) (min_le_left _ _)
  have hmk1 : 1 ≤ m - k := by omega
  have hkt : |(k : ℝ) / (m : ℝ) - t| ≤ 1 / (m : ℝ) := by
    have hlo : (m : ℝ) * t - 1 ≤ (k : ℝ) := by
      by_cases hfl : m - 1 ≤ Nat.floor ((m : ℝ) * t)
      · rw [show k = m - 1 from le_antisymm hkm (le_max_of_le_right (le_min le_rfl hfl)),
          Nat.cast_sub (by omega), Nat.cast_one]; nlinarith
      · have : (Nat.floor ((m : ℝ) * t) : ℝ) ≤ (k : ℝ) :=
          Nat.cast_le.mpr (le_max_of_le_right (le_min (by omega) le_rfl))
        linarith [Nat.lt_floor_add_one ((m : ℝ) * t)]
    have hhi : (k : ℝ) ≤ (m : ℝ) * t + 1 :=
      (show (k : ℝ) ≤ max (1 : ℝ) (Nat.floor ((m : ℝ) * t) : ℝ) by
        exact_mod_cast max_le_max_left 1 (min_le_right (m - 1) _)).trans
        (max_le (by nlinarith) (by linarith [Nat.floor_le (by positivity : 0 ≤ (m : ℝ) * t)]))
    rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add]
    exact ⟨(le_div_iff₀ hm_pos).mpr (by field_simp [hm_pos.ne']; linarith),
      (div_le_iff₀ hm_pos).mpr (by field_simp [hm_pos.ne']; linarith)⟩
  obtain ⟨N₁, hN₁⟩ := exists_slepianWolf_corner_fst_all q (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := exists_slepianWolf_corner_fst_all (q.map Prod.swap) (half_pos hε)
  let n : ℕ := max (max 1 N) (max N₁ N₂); let n₁ := (m - k) * n; let n₂ := k * n
  have hn1 : 1 ≤ n := (le_max_left 1 N).trans (le_max_left _ _)
  have hn₁1 : 1 ≤ n₁ := Nat.mul_pos hmk1 hn1; have hn₂1 : 1 ≤ n₂ := Nat.mul_pos hk1 hn1
  obtain ⟨M₁₁, M₂₁, C₁, hM₁₁, hM₂₁, hr11, hr21, he1⟩ := hN₁ n₁
    ((le_trans (le_max_left N₁ N₂) (le_max_right _ _)).trans (Nat.le_mul_of_pos_left n hmk1)) hn₁1
  obtain ⟨M₂₂, M₁₂, C₂', hM₂₂, hM₁₂, hr22, hr12, he2⟩ := hN₂ n₂
    ((le_trans (le_max_right N₁ N₂) (le_max_right _ _)).trans (Nat.le_mul_of_pos_left n hk1)) hn₂1
  rw [pmfShannonEntropyReal_map_of_injective q Prod.swap_injective,
    show (q.map Prod.swap).map Prod.snd = q.map Prod.fst by rw [PMF.map_comp]; rfl] at hr22
  rw [show (q.map Prod.swap).map Prod.snd = q.map Prod.fst by rw [PMF.map_comp]; rfl] at hr12
  let C₂ : SlepianWolfCode X Y n₂ M₁₂ M₂₂ :=
    ⟨C₂'.enc₂, C₂'.enc₁, fun b ↦ (C₂'.dec (b.2, b.1)).swap⟩
  have he2' : slepianWolfErrorProb q C₂ ≤ ε / 2 := by
    rwa [show C₂' = ⟨C₂.enc₂, C₂.enc₁, fun b ↦ (C₂.dec (b.2, b.1)).swap⟩ by cases C₂'; rfl,
      slepianWolfErrorProb_swap] at he2
  obtain ⟨C, hCerr⟩ := slepianWolf_concat_error_le q C₁ C₂
  have hmn : n₁ + n₂ = m * n := by
    dsimp only [n₁, n₂]; rw [← add_mul, Nat.sub_add_cancel (by omega)]
  have hS_le : S / (m : ℝ) ≤ ε / 2 := (div_le_iff₀ hm_pos).mpr (by
    have h1 := mul_le_mul_of_nonneg_left
      ((Nat.le_ceil (2 * S / ε)).trans (Nat.cast_le.mpr (le_max_right 2 _))) (half_pos hε).le
    rw [show ε / 2 * (2 * S / ε) = S by field_simp [hε.ne']] at h1; linarith)
  have hrate : ∀ {Ma Mb : ℕ} {Ha Hb Ri : ℝ}, 1 ≤ Ma → 1 ≤ Mb →
      Real.log (Ma : ℝ) / (n₁ : ℝ) ≤ Ha + ε / 2 → Real.log (Mb : ℝ) / (n₂ : ℝ) ≤ Hb + ε / 2 →
      (1 - t) * Ha + t * Hb ≤ Ri → |Hb - Ha| ≤ S →
      Real.log ((Ma * Mb : ℕ) : ℝ) / ((n₁ + n₂ : ℕ) : ℝ) ≤ Ri + ε :=
    fun {Ma Mb Ha Hb Ri} hMa hMb hra hrb htR hd ↦ by
      have htp : (0 : ℝ) < ((n₁ + n₂ : ℕ) : ℝ) := by positivity
      rw [Nat.cast_mul, Real.log_mul (Nat.cast_pos.mpr hMa).ne' (Nat.cast_pos.mpr hMb).ne',
        div_le_iff₀ htp]
      have h1 := (div_le_iff₀ (Nat.cast_pos (α := ℝ) |>.mpr hn₁1)).mp hra
      have h2 := (div_le_iff₀ (Nat.cast_pos (α := ℝ) |>.mpr hn₂1)).mp hrb
      have he : ((k : ℝ) / (m : ℝ) - t) * (Hb - Ha) ≤ S / (m : ℝ) := (le_abs_self _).trans
        ((abs_mul _ _).trans_le ((mul_le_mul hkt hd (abs_nonneg _) (by positivity)).trans_eq
          (by ring)))
      have hsum : (n₁ : ℝ) * (Ha + ε / 2) + (n₂ : ℝ) * (Hb + ε / 2) = (((1 - (k : ℝ) / (m : ℝ)) *
          Ha + ((k : ℝ) / (m : ℝ)) * Hb) + ε / 2) * ((n₁ + n₂ : ℕ) : ℝ) := by
        rw [hmn]; dsimp only [n₁, n₂]; push_cast [Nat.cast_sub (by omega : k ≤ m)]
        field_simp [hm_pos.ne']; ring
      have := mul_le_mul_of_nonneg_right (show (1 - (k : ℝ) / (m : ℝ)) * Ha +
        ((k : ℝ) / (m : ℝ)) * Hb ≤ Ri + ε / 2 by linarith) htp.le
      linarith [show (Ri + ε / 2 + ε / 2) * ((n₁ + n₂ : ℕ) : ℝ) =
        (Ri + ε) * ((n₁ + n₂ : ℕ) : ℝ) by ring]
  refine ⟨n₁ + n₂, M₁₁ * M₁₂, M₂₁ * M₂₂, C, ((le_max_right 1 N).trans (le_max_left _ _)).trans
      (by rw [hmn]; exact Nat.le_mul_of_pos_left n (by omega)), by omega, Nat.mul_pos hM₁₁ hM₁₂,
    Nat.mul_pos hM₂₁ hM₂₂,
    hrate hM₁₁ hM₁₂ hr11 hr12 htR1 (by dsimp only [S]; linarith [abs_nonneg (H₂' - H₂)]),
    hrate hM₂₁ hM₂₂ hr21 hr22 htR2 (by dsimp only [S]; linarith [abs_nonneg (H₁' - H₁)]),
    by linarith⟩
/-- Exact characterization of the Slepian–Wolf achievable rate region. -/
theorem isSlepianWolfAchievable_iff {X Y : Type*} [Fintype X] [Fintype Y]
    (q : PMF (X × Y)) (R : ℝ × ℝ) : IsSlepianWolfAchievable q R ↔ R ∈ slepianWolfRateRegion q :=
  ⟨slepianWolf_converse_fano q, slepianWolf_randomBinning_achievable q⟩
-- Non-vacuity witness for the Slepian–Wolf theorem: a strictly correlated binary source
-- (`P(0,0) = P(1,1) = 3/8`, `P(0,1) = P(1,0) = 1/8`) satisfies `0 < H(X | Y) < H(X)`.
example :
    ∃ (q : PMF (Bool × Bool)) (R_in R_out : ℝ × ℝ),
      0 < pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.snd) ∧
      pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.snd) <
        pmfShannonEntropyReal (q.map Prod.fst) ∧ IsSlepianWolfAchievable q R_in ∧
      R_in.1 < pmfShannonEntropyReal (q.map Prod.fst) ∧ ¬ IsSlepianWolfAchievable q R_out := by
  let K : Bool → PMF Bool := fun x ↦ PMF.ofFintype
    (fun y ↦ if y = x then ENNReal.ofReal (3 / 4) else ENNReal.ofReal (1 / 4)) (by
      cases x <;> (simp only [Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
                   rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num))
  let u := PMF.uniformFintype Bool; let q : PMF (Bool × Bool) := u.bind fun x ↦ (K x).map (x, ·)
  have hfst : q.map Prod.fst = u := pmf_bind_pair_map_fst u K
  have hsnd : q.map Prod.snd = u := by
    ext y; rw [PMF.map_snd_apply_fintype, Fintype.sum_bool, PMF.uniformFintype_apply]
    simp only [q, pmf_bind_pair_apply, u, K, PMF.uniformFintype_apply, PMF.ofFintype_apply,
      Fintype.card_bool, Nat.cast_ofNat, ← mul_add]
    cases y <;> (simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
                 rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)
  have hHu : pmfShannonEntropyReal u = Real.log 2 := by
    simpa [Fintype.card_bool] using (pmfShannonEntropyReal_eq_log_card_iff u).mpr rfl
  have hHK : ∀ x, pmfShannonEntropyReal (K x) = Real.binEntropy (1 / 4 : ℝ) := fun x ↦ by
    rw [pmfShannonEntropyReal_def, Fintype.sum_bool,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    cases x <;> (simp only [K, PMF.ofFintype_apply, ↓reduceIte, Bool.true_eq_false,
      Bool.false_eq_true, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 4),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)]; norm_num [add_comm])
  have hHq : pmfShannonEntropyReal q = Real.log 2 + Real.binEntropy (1 / 4 : ℝ) := by
    rw [show q = _ from rfl, pmfShannonEntropyReal_bind_pair, hHu]
    simp_rw [hHK, ← Finset.sum_mul, u.sum_toReal_eq_one, one_mul]
  have hbin_pos : 0 < Real.binEntropy (1 / 4 : ℝ) := Real.binEntropy_pos (by norm_num) (by norm_num)
  have hbin_lt : Real.binEntropy (1 / 4 : ℝ) < Real.log 2 :=
    Real.binEntropy_lt_log_two.mpr (by norm_num)
  refine ⟨q, (Real.binEntropy (1 / 4 : ℝ), Real.log 2), (0, Real.log 2),
    by rw [hHq, hsnd, hHu]; linarith, by rw [hHq, hfst, hsnd, hHu]; linarith,
    (isSlepianWolfAchievable_iff _ _).mpr ((mem_slepianWolfRateRegion_iff _ _).mpr
      (by rw [hHq, hfst, hsnd, hHu]; exact ⟨by linarith, by linarith, by linarith⟩)),
    by rw [hfst, hHu]; exact hbin_lt, fun h ↦ by
      have := ((mem_slepianWolfRateRegion_iff _ _).mp ((isSlepianWolfAchievable_iff _ _).mp h)).1
      rw [hHq, hsnd, hHu] at this; linarith⟩

/-! ### Section 2: 2-User Discrete Memoryless Multiple-Access Channel (MAC) -/

/-- A 2-user discrete memoryless multiple-access channel with input alphabets `X₁, X₂` and
output alphabet `Y`. -/
abbrev DiscreteMAC (X₁ X₂ Y : Type*) := X₁ → X₂ → PMF Y
/-- Joint input-output PMF on `(X₁ × X₂) × Y` for independent inputs `p₁, p₂` over `W`. -/
noncomputable def macJointPMF {X₁ X₂ Y : Type*} (p₁ : PMF X₁) (p₂ : PMF X₂)
    (W : DiscreteMAC X₁ X₂ Y) : PMF ((X₁ × X₂) × Y) :=
  (p₁.prod p₂).bind fun x ↦ (W x.1 x.2).map fun y ↦ (x, y)
/-- Definitional equation for `macJointPMF`. -/
theorem macJointPMF_def {X₁ X₂ Y : Type*} (p₁ : PMF X₁) (p₂ : PMF X₂) (W : DiscreteMAC X₁ X₂ Y) :
    macJointPMF p₁ p₂ W = (p₁.prod p₂).bind fun x ↦ (W x.1 x.2).map fun y ↦ (x, y) := by rfl
/-- Pointwise mass formula `macJointPMF p₁ p₂ W ((x₁, x₂), y) = p₁ x₁ * p₂ x₂ * W x₁ x₂ y`. -/
@[simp, grind =]
theorem macJointPMF_apply {X₁ X₂ Y : Type*} (p₁ : PMF X₁) (p₂ : PMF X₂)
    (W : DiscreteMAC X₁ X₂ Y) (x₁ : X₁) (x₂ : X₂) (y : Y) :
    macJointPMF p₁ p₂ W ((x₁, x₂), y) = p₁ x₁ * p₂ x₂ * W x₁ x₂ y := by
  rw [macJointPMF_def, pmf_bind_pair_apply, PMF.prod_apply]
/-- Conditional mutual information `I(X₁; Y | X₂)` for independent inputs `p₁, p₂` over `W`. -/
noncomputable def macMutInfo₁ {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (p₁ : PMF X₁) (p₂ : PMF X₂) (W : DiscreteMAC X₁ X₂ Y) : ℝ :=
  pmfShannonEntropyReal p₁ +
    pmfShannonEntropyReal ((macJointPMF p₁ p₂ W).map fun z ↦ (z.1.2, z.2)) -
    pmfShannonEntropyReal (macJointPMF p₁ p₂ W)
/-- Conditional mutual information `I(X₂; Y | X₁)` for independent inputs `p₁, p₂` over `W`. -/
noncomputable def macMutInfo₂ {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (p₁ : PMF X₁) (p₂ : PMF X₂) (W : DiscreteMAC X₁ X₂ Y) : ℝ :=
  pmfShannonEntropyReal p₂ +
    pmfShannonEntropyReal ((macJointPMF p₁ p₂ W).map fun z ↦ (z.1.1, z.2)) -
    pmfShannonEntropyReal (macJointPMF p₁ p₂ W)
/-- Sum mutual information `I(X₁, X₂; Y)` for independent inputs `p₁, p₂` over `W`. -/
noncomputable def macMutInfoSum {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (p₁ : PMF X₁) (p₂ : PMF X₂) (W : DiscreteMAC X₁ X₂ Y) : ℝ :=
  pmfShannonEntropyReal p₁ + pmfShannonEntropyReal p₂ +
    pmfShannonEntropyReal ((macJointPMF p₁ p₂ W).map Prod.snd) -
    pmfShannonEntropyReal (macJointPMF p₁ p₂ W)
/-- Marginal mutual information `I(X₁; Y)` for independent inputs `p₁, p₂` over `W`. -/
noncomputable def macMarginalMutInfo₁ {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype Y]
    (p₁ : PMF X₁) (p₂ : PMF X₂) (W : DiscreteMAC X₁ X₂ Y) : ℝ :=
  pmfShannonEntropyReal p₁ + pmfShannonEntropyReal ((macJointPMF p₁ p₂ W).map Prod.snd) -
    pmfShannonEntropyReal ((macJointPMF p₁ p₂ W).map fun z ↦ (z.1.1, z.2))
/-- Marginal mutual information `I(X₂; Y)` for independent inputs `p₁, p₂` over `W`. -/
noncomputable def macMarginalMutInfo₂ {X₁ X₂ Y : Type*} [Fintype X₂] [Fintype Y]
    (p₁ : PMF X₁) (p₂ : PMF X₂) (W : DiscreteMAC X₁ X₂ Y) : ℝ :=
  pmfShannonEntropyReal p₂ + pmfShannonEntropyReal ((macJointPMF p₁ p₂ W).map Prod.snd) -
    pmfShannonEntropyReal ((macJointPMF p₁ p₂ W).map fun z ↦ (z.1.2, z.2))
/-- Polymatroid rank function `Finset (Fin 2) → ℝ` of a 2-user MAC at product input `(p₁, p₂)`. -/
noncomputable def macRankFun {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (p₁ : PMF X₁) (p₂ : PMF X₂) (W : DiscreteMAC X₁ X₂ Y) (S : Finset (Fin 2)) : ℝ :=
  if (0 : Fin 2) ∈ S then
    if (1 : Fin 2) ∈ S then macMutInfoSum p₁ p₂ W else macMutInfo₁ p₁ p₂ W
  else if (1 : Fin 2) ∈ S then macMutInfo₂ p₁ p₂ W else 0
/-- Definitional equation for `macMutInfo₁`. -/
theorem macMutInfo₁_def {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (p₁ : PMF X₁) (p₂ : PMF X₂) (W : DiscreteMAC X₁ X₂ Y) :
    macMutInfo₁ p₁ p₂ W = pmfShannonEntropyReal p₁ +
      pmfShannonEntropyReal ((macJointPMF p₁ p₂ W).map fun z ↦ (z.1.2, z.2)) -
      pmfShannonEntropyReal (macJointPMF p₁ p₂ W) := by rfl
/-- Definitional equation for `macMutInfo₂`. -/
theorem macMutInfo₂_def {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (p₁ : PMF X₁) (p₂ : PMF X₂) (W : DiscreteMAC X₁ X₂ Y) :
    macMutInfo₂ p₁ p₂ W = pmfShannonEntropyReal p₂ +
      pmfShannonEntropyReal ((macJointPMF p₁ p₂ W).map fun z ↦ (z.1.1, z.2)) -
      pmfShannonEntropyReal (macJointPMF p₁ p₂ W) := by rfl
/-- Definitional equation for `macMutInfoSum`. -/
theorem macMutInfoSum_def {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (p₁ : PMF X₁) (p₂ : PMF X₂) (W : DiscreteMAC X₁ X₂ Y) :
    macMutInfoSum p₁ p₂ W = pmfShannonEntropyReal p₁ + pmfShannonEntropyReal p₂ +
      pmfShannonEntropyReal ((macJointPMF p₁ p₂ W).map Prod.snd) -
      pmfShannonEntropyReal (macJointPMF p₁ p₂ W) := by rfl
/-- Definitional equation for `macMarginalMutInfo₁`. -/
theorem macMarginalMutInfo₁_def {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype Y]
    (p₁ : PMF X₁) (p₂ : PMF X₂) (W : DiscreteMAC X₁ X₂ Y) :
    macMarginalMutInfo₁ p₁ p₂ W = pmfShannonEntropyReal p₁ +
      pmfShannonEntropyReal ((macJointPMF p₁ p₂ W).map Prod.snd) -
      pmfShannonEntropyReal ((macJointPMF p₁ p₂ W).map fun z ↦ (z.1.1, z.2)) := by rfl
/-- Definitional equation for `macMarginalMutInfo₂`. -/
theorem macMarginalMutInfo₂_def {X₁ X₂ Y : Type*} [Fintype X₂] [Fintype Y]
    (p₁ : PMF X₁) (p₂ : PMF X₂) (W : DiscreteMAC X₁ X₂ Y) :
    macMarginalMutInfo₂ p₁ p₂ W = pmfShannonEntropyReal p₂ +
      pmfShannonEntropyReal ((macJointPMF p₁ p₂ W).map Prod.snd) -
      pmfShannonEntropyReal ((macJointPMF p₁ p₂ W).map fun z ↦ (z.1.2, z.2)) := by rfl
/-- Definitional equation for `macRankFun`. -/
theorem macRankFun_def {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (p₁ : PMF X₁) (p₂ : PMF X₂) (W : DiscreteMAC X₁ X₂ Y) (S : Finset (Fin 2)) :
    macRankFun p₁ p₂ W S = if (0 : Fin 2) ∈ S then
      if (1 : Fin 2) ∈ S then macMutInfoSum p₁ p₂ W else macMutInfo₁ p₁ p₂ W
    else if (1 : Fin 2) ∈ S then macMutInfo₂ p₁ p₂ W else 0 := by rfl
/-- The 2-user MAC pentagon rate region for product input distribution `(p₁, p₂)`. -/
def macPentagonRegion {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (p₁ : PMF X₁) (p₂ : PMF X₂) (W : DiscreteMAC X₁ X₂ Y) : Set (ℝ × ℝ) :=
  {R | 0 ≤ R.1 ∧ 0 ≤ R.2 ∧ R.1 ≤ macMutInfo₁ p₁ p₂ W ∧ R.2 ≤ macMutInfo₂ p₁ p₂ W ∧
    R.1 + R.2 ≤ macMutInfoSum p₁ p₂ W}
/-- Definitional equation for `macPentagonRegion`. -/
theorem macPentagonRegion_def {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (p₁ : PMF X₁) (p₂ : PMF X₂) (W : DiscreteMAC X₁ X₂ Y) :
    macPentagonRegion p₁ p₂ W = {R | 0 ≤ R.1 ∧ 0 ≤ R.2 ∧ R.1 ≤ macMutInfo₁ p₁ p₂ W ∧
      R.2 ≤ macMutInfo₂ p₁ p₂ W ∧ R.1 + R.2 ≤ macMutInfoSum p₁ p₂ W} := by rfl
/-- Membership characterization for `macPentagonRegion`. -/
@[grind =]
theorem mem_macPentagonRegion_iff {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (p₁ : PMF X₁) (p₂ : PMF X₂) (W : DiscreteMAC X₁ X₂ Y) (R : ℝ × ℝ) :
    R ∈ macPentagonRegion p₁ p₂ W ↔ 0 ≤ R.1 ∧ 0 ≤ R.2 ∧ R.1 ≤ macMutInfo₁ p₁ p₂ W ∧
      R.2 ≤ macMutInfo₂ p₁ p₂ W ∧ R.1 + R.2 ≤ macMutInfoSum p₁ p₂ W := by rfl
private lemma mac_info_ineqs {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (p₁ : PMF X₁) (p₂ : PMF X₂) (W : DiscreteMAC X₁ X₂ Y) :
    0 ≤ macMarginalMutInfo₁ p₁ p₂ W ∧ 0 ≤ macMarginalMutInfo₂ p₁ p₂ W ∧
    macMutInfoSum p₁ p₂ W ≤ macMutInfo₁ p₁ p₂ W + macMutInfo₂ p₁ p₂ W ∧
    macMarginalMutInfo₁ p₁ p₂ W + macMutInfo₂ p₁ p₂ W = macMutInfoSum p₁ p₂ W ∧
    macMutInfo₁ p₁ p₂ W + macMarginalMutInfo₂ p₁ p₂ W = macMutInfoSum p₁ p₂ W := by
  let μ := macJointPMF p₁ p₂ W; have hfst : μ.map Prod.fst = p₁.prod p₂ := pmf_bind_pair_map_fst _ _
  have hsub1 := pmfShannonEntropyReal_le_add_marginals (μ.map fun z ↦ (z.1.1, z.2))
  have hsub2 := pmfShannonEntropyReal_le_add_marginals (μ.map fun z ↦ (z.1.2, z.2))
  rw [show (μ.map fun z ↦ (z.1.1, z.2)).map Prod.fst = p₁ by
        rw [← pmf_prod_map_fst p₁ p₂, ← hfst, PMF.map_comp, PMF.map_comp]; rfl,
      show (μ.map fun z ↦ (z.1.1, z.2)).map Prod.snd = μ.map Prod.snd by simp [PMF.map_comp]; rfl]
    at hsub1
  rw [show (μ.map fun z ↦ (z.1.2, z.2)).map Prod.fst = p₂ by
        rw [← pmf_prod_map_snd p₁ p₂, ← hfst, PMF.map_comp, PMF.map_comp]; rfl,
      show (μ.map fun z ↦ (z.1.2, z.2)).map Prod.snd = μ.map Prod.snd by simp [PMF.map_comp]; rfl]
    at hsub2
  have hssa := pmfShannonEntropyReal_strong_subadd μ
  exact ⟨by dsimp only [macMarginalMutInfo₁]; linarith,
    by dsimp only [macMarginalMutInfo₂]; linarith,
    by dsimp only [macMutInfoSum, macMutInfo₁, macMutInfo₂]; linarith,
    by dsimp only [macMarginalMutInfo₁, macMutInfo₂, macMutInfoSum]; ring,
    by dsimp only [macMutInfo₁, macMarginalMutInfo₂, macMutInfoSum]; ring⟩

/-- **Polymatroid structure of the 2-user MAC pentagon**: `macRankFun p₁ p₂ W` is a polymatroid
rank function whose polytope is `macPentagonRegion p₁ p₂ W`, which is convex and whose dominant
face equals the segment joining the two successive-cancellation corner points. -/
theorem macPentagonRegion_polymatroid {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (p₁ : PMF X₁) (p₂ : PMF X₂) (W : DiscreteMAC X₁ X₂ Y) :
    IsPolymatroidRank (macRankFun p₁ p₂ W) ∧
    (∀ R : ℝ × ℝ, R ∈ macPentagonRegion p₁ p₂ W ↔ 0 ≤ R.1 ∧ 0 ≤ R.2 ∧
      ∀ S : Finset (Fin 2), (∑ i ∈ S, if i = 0 then R.1 else R.2) ≤ macRankFun p₁ p₂ W S) ∧
    Convex ℝ (macPentagonRegion p₁ p₂ W) ∧
    (macMarginalMutInfo₁ p₁ p₂ W, macMutInfo₂ p₁ p₂ W) ∈ macPentagonRegion p₁ p₂ W ∧
    (macMutInfo₁ p₁ p₂ W, macMarginalMutInfo₂ p₁ p₂ W) ∈ macPentagonRegion p₁ p₂ W ∧
    {R ∈ macPentagonRegion p₁ p₂ W | R.1 + R.2 = macMutInfoSum p₁ p₂ W} =
      segment ℝ (macMarginalMutInfo₁ p₁ p₂ W, macMutInfo₂ p₁ p₂ W)
        (macMutInfo₁ p₁ p₂ W, macMarginalMutInfo₂ p₁ p₂ W) := by
  let I₁ := macMutInfo₁ p₁ p₂ W; let I₂ := macMutInfo₂ p₁ p₂ W; let Is := macMutInfoSum p₁ p₂ W
  let m₁ := macMarginalMutInfo₁ p₁ p₂ W; let m₂ := macMarginalMutInfo₂ p₁ p₂ W
  obtain ⟨hm1, hm2, hsub, hsum1, hsum2⟩ := mac_info_ineqs p₁ p₂ W
  have hpoly : IsPolymatroidRank (macRankFun p₁ p₂ W) := isPolymatroidRank_iff.mpr
    ⟨by simp [macRankFun], fun S T hST ↦ by
      dsimp only [macRankFun]
      by_cases h0S : (0 : Fin 2) ∈ S <;> by_cases h1S : (1 : Fin 2) ∈ S <;>
        by_cases h0T : (0 : Fin 2) ∈ T <;> by_cases h1T : (1 : Fin 2) ∈ T <;>
        simp only [h0S, h1S, h0T, h1T, ↓reduceIte] <;>
        first | exact absurd (hST h0S) h0T | exact absurd (hST h1S) h1T | linarith,
    fun S T ↦ by
      dsimp only [macRankFun]; simp only [Finset.mem_union, Finset.mem_inter]
      by_cases h0S : (0 : Fin 2) ∈ S <;> by_cases h1S : (1 : Fin 2) ∈ S <;>
        by_cases h0T : (0 : Fin 2) ∈ T <;> by_cases h1T : (1 : Fin 2) ∈ T <;>
        simp only [h0S, h1S, h0T, h1T, and_self, and_false, false_and, or_self, or_true,
          or_false, ↓reduceIte] <;> linarith⟩
  have hconv : Convex ℝ (macPentagonRegion p₁ p₂ W) := by
    rintro R₁ ⟨a1, a2, a3, a4, a5⟩ R₂ ⟨b1, b2, b3, b4, b5⟩ a b ha hb hab
    have hle : ∀ {c x y : ℝ}, x ≤ c → y ≤ c → a * x + b * y ≤ c := fun hx hy ↦ by
      have := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      rwa [← add_mul, hab, one_mul] at this
    simp only [mem_macPentagonRegion_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
      Prod.snd_add, smul_eq_mul]
    exact ⟨by positivity, by positivity, hle a3 b3, hle a4 b4, by linarith [hle a5 b5]⟩
  have hc1 : (m₁, I₂) ∈ macPentagonRegion p₁ p₂ W :=
    ⟨hm1, by linarith, by linarith, le_rfl, by linarith⟩
  have hc2 : (I₁, m₂) ∈ macPentagonRegion p₁ p₂ W :=
    ⟨by linarith, hm2, le_rfl, by linarith, by linarith⟩
  refine ⟨hpoly, fun R ↦ ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, fun S ↦ by
      rw [show (∑ i ∈ S, if i = 0 then R.1 else R.2) = (if (0 : Fin 2) ∈ S then R.1 else 0) +
        (if (1 : Fin 2) ∈ S then R.2 else 0) by rw [← Finset.univ_inter S,
          ← Finset.filter_mem_eq_inter, Finset.sum_filter, Fin.sum_univ_two]; simp]
      dsimp only [macRankFun]; split_ifs <;> linarith⟩,
    fun ⟨h1, h2, hS⟩ ↦ ⟨h1, h2, by simpa [macRankFun] using hS {0},
      by simpa [macRankFun] using hS {1}, by simpa [macRankFun] using hS {0, 1}⟩⟩,
    hconv, hc1, hc2, ?_⟩
  ext R; rw [segment_eq_image]; constructor
  · rintro ⟨⟨_, _, hR1, hR2, _⟩, hRsum⟩
    by_cases heq : m₁ = I₁
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by ext <;> simp <;> linarith⟩
    · have hp : 0 < I₁ - m₁ := sub_pos.mpr (lt_of_le_of_ne (by linarith) heq)
      refine ⟨(R.1 - m₁) / (I₁ - m₁), ⟨div_nonneg (by linarith) hp.le,
        (div_le_one hp).mpr (by linarith)⟩, ?_⟩
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      · field_simp [hp.ne']; ring
      · rw [show R.2 = m₁ + I₂ - R.1 by linarith,
          show macMarginalMutInfo₂ p₁ p₂ W = m₁ + I₂ - I₁ by linarith]; dsimp only [I₂]
        field_simp [hp.ne']; ring
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨hconv hc1 hc2 (sub_nonneg.mpr ht1) ht0 (by ring), ?_⟩
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    linarith [show (1 - t) * (m₁ + I₂) + t * (I₁ + m₂) = Is by rw [hsum1, hsum2]; ring]

/-- A blocklength-`n` code for a 2-user discrete memoryless MAC with message sizes `M₁, M₂`. -/
@[ext]
structure MACBlockCode (X₁ X₂ Y : Type*) (n M₁ M₂ : ℕ) where
  /-- First user's block encoder. -/
  enc₁ : Fin M₁ → Fin n → X₁
  /-- Second user's block encoder. -/
  enc₂ : Fin M₂ → Fin n → X₂
  /-- Joint receiver block decoder. -/
  dec : (Fin n → Y) → Fin M₁ × Fin M₂

/-- Average block decoding error probability of `C : MACBlockCode X₁ X₂ Y n M₁ M₂` over `W`. -/
noncomputable def macAvgErrorProb {X₁ X₂ Y : Type*} [Fintype Y] (W : DiscreteMAC X₁ X₂ Y)
    {n M₁ M₂ : ℕ} (C : MACBlockCode X₁ X₂ Y n M₁ M₂) : ℝ := by
  classical
  exact if M₁ = 0 ∨ M₂ = 0 then 0
    else ((M₁ * M₂ : ℕ) : ℝ)⁻¹ * ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ y : Fin n → Y,
      if C.dec y ≠ (m₁, m₂) then ∏ t : Fin n, (W (C.enc₁ m₁ t) (C.enc₂ m₂ t) (y t)).toReal else 0

/-- Definitional equation for `macAvgErrorProb`. -/
theorem macAvgErrorProb_def {X₁ X₂ Y : Type*} [Fintype Y] (W : DiscreteMAC X₁ X₂ Y)
    {n M₁ M₂ : ℕ} (C : MACBlockCode X₁ X₂ Y n M₁ M₂) :
    macAvgErrorProb W C = by
      classical
      exact if M₁ = 0 ∨ M₂ = 0 then 0
        else ((M₁ * M₂ : ℕ) : ℝ)⁻¹ * ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ y : Fin n → Y,
          if C.dec y ≠ (m₁, m₂) then ∏ t : Fin n, (W (C.enc₁ m₁ t) (C.enc₂ m₂ t) (y t)).toReal
          else 0 := by rfl

/-- Nonnegativity of `macAvgErrorProb`. -/
theorem macAvgErrorProb_nonneg {X₁ X₂ Y : Type*} [Fintype Y] (W : DiscreteMAC X₁ X₂ Y)
    {n M₁ M₂ : ℕ} (C : MACBlockCode X₁ X₂ Y n M₁ M₂) : 0 ≤ macAvgErrorProb W C := by
  classical
  rw [macAvgErrorProb_def]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
        split_ifs <;> [exact Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg; exact le_rfl])

/-- Upper bound `macAvgErrorProb W C ≤ 1`. -/
theorem macAvgErrorProb_le_one {X₁ X₂ Y : Type*} [Fintype Y] (W : DiscreteMAC X₁ X₂ Y)
    {n M₁ M₂ : ℕ} (C : MACBlockCode X₁ X₂ Y n M₁ M₂) : macAvgErrorProb W C ≤ 1 := by
  classical
  rw [macAvgErrorProb_def]
  split_ifs with h0
  · exact zero_le_one
  · push Not at h0
    have hpos : (0 : ℝ) < (M₁ * M₂ : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos
      (Nat.pos_of_ne_zero h0.1) (Nat.pos_of_ne_zero h0.2))
    have hterm : ∀ (m₁ : Fin M₁) (m₂ : Fin M₂),
        (∑ y : Fin n → Y,
          if C.dec y ≠ (m₁, m₂) then ∏ t : Fin n, (W (C.enc₁ m₁ t) (C.enc₂ m₂ t) (y t)).toReal
          else 0) ≤ 1 := fun m₁ m₂ ↦ by
      have h1 : (∑ y : Fin n →
        Y, ∏ t : Fin n, (W (C.enc₁ m₁ t) (C.enc₂ m₂ t) (y t)).toReal) = 1 := by
        have hp := (PMF.pi (fun t : Fin n ↦ W (C.enc₁ m₁ t) (C.enc₂ m₂ t))).sum_toReal_eq_one
        simpa only [PMF.pi_apply, ENNReal.toReal_prod] using hp
      rw [← h1]
      exact Finset.sum_le_sum fun y _ ↦ by
        split_ifs <;> [exact le_rfl; exact Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
    calc ((M₁ * M₂ : ℕ) : ℝ)⁻¹ * ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ y : Fin n → Y,
          (if C.dec y ≠ (m₁, m₂) then ∏ t : Fin n, (W (C.enc₁ m₁ t) (C.enc₂ m₂ t) (y t)).toReal
          else 0)
        ≤ ((M₁ * M₂ : ℕ) : ℝ)⁻¹ * ∑ _m₁ : Fin M₁, ∑ _m₂ : Fin M₂, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m₁ _ ↦
            Finset.sum_le_sum fun m₂ _ ↦ hterm m₁ m₂) (inv_nonneg.mpr hpos.le)
      _ = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          rw [← Nat.cast_mul]
          exact inv_mul_cancel₀ hpos.ne'

/-- Empirical coordinate input distribution of a block encoder at coordinate `t : Fin n`. -/
noncomputable def macEmpInputPMF {X : Type*} {n M : ℕ} (hM : 1 ≤ M)
    (enc : Fin M → Fin n → X) (t : Fin n) : PMF X :=
  let _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  (PMF.uniformFintype (Fin M)).map fun m ↦ enc m t

/-- Definitional equation for `macEmpInputPMF`. -/
theorem macEmpInputPMF_def {X : Type*} {n M : ℕ} (hM : 1 ≤ M)
    (enc : Fin M → Fin n → X) (t : Fin n) :
    macEmpInputPMF hM enc t =
      let _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
      (PMF.uniformFintype (Fin M)).map fun m ↦ enc m t := by rfl

private lemma pmfShannonEntropyReal_pi_le_sum {α : Type*} [Fintype α] :
    ∀ {n : ℕ} (p : PMF (Fin n → α)),
      pmfShannonEntropyReal p ≤ ∑ t : Fin n, pmfShannonEntropyReal (p.map fun y ↦ y t)
  | 0, p => by
    have hp : p = PMF.pure Fin.elim0 := by
      ext y; rw [show y = Fin.elim0 from funext fun i ↦ i.elim0, PMF.pure_apply_self]
      have h1 := p.tsum_coe
      rwa [tsum_eq_single Fin.elim0 fun x hx ↦ absurd (funext fun i ↦ i.elim0) hx] at h1
    rw [hp, pmfShannonEntropyReal_pure]; simp
  | n + 1, p => by
    let e : (Fin (n + 1) → α) ≃ α × (Fin n → α) :=
      ⟨fun y ↦ (y 0, fun t ↦ y t.succ), fun z ↦ Fin.cons z.1 z.2,
        fun y ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i, fun ⟨_, _⟩ ↦ rfl⟩
    have h1 := (pmfShannonEntropyReal_map_of_injective p e.injective).symm
    have hsub := pmfShannonEntropyReal_le_add_marginals (p.map e)
    rw [show (p.map e).map Prod.fst = p.map (fun y ↦ y 0) by simp [PMF.map_comp]; rfl,
      show (p.map e).map Prod.snd = p.map (fun y t ↦ y t.succ) by simp [PMF.map_comp]; rfl] at hsub
    have hih := pmfShannonEntropyReal_pi_le_sum (p.map (fun y t ↦ y t.succ))
    simp_rw [show ∀ t : Fin n, (p.map (fun y s ↦ y s.succ)).map (fun z ↦ z t) =
      p.map (fun y ↦ y t.succ) from fun _ ↦ by simp [PMF.map_comp]; rfl] at hih
    rw [Fin.sum_univ_succ]; linarith
private lemma pmfShannonEntropyReal_cond_pi_le_sum {α β : Type*} [Fintype α] [Fintype β]
    {n : ℕ} (r : PMF ((Fin n → α) × β)) : pmfShannonEntropyReal r -
      pmfShannonEntropyReal (r.map Prod.snd) ≤ ∑ t : Fin n,
        (pmfShannonEntropyReal (r.map fun z ↦ (z.1 t, z.2)) -
          pmfShannonEntropyReal (r.map Prod.snd)) := by
  have h1 := pmfShannonEntropyReal_pair_sub_snd r Prod.fst Prod.snd
  change pmfShannonEntropyReal (r.map id) - _ = _ at h1; rw [PMF.map_id] at h1; rw [h1]
  simp_rw [fun t ↦ pmfShannonEntropyReal_pair_sub_snd r (fun z ↦ z.1 t) Prod.snd]
  rw [Finset.sum_comm]; refine Finset.sum_le_sum fun b _ ↦ ?_; split_ifs with hb
  · rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    simpa only [show ∀ t : Fin n, ((r.fiberCond Prod.snd b hb).map Prod.fst).map (fun y ↦ y t) =
        (r.fiberCond Prod.snd b hb).map (fun z ↦ z.1 t) from fun _ ↦ by simp [PMF.map_comp]; rfl]
      using pmfShannonEntropyReal_pi_le_sum ((r.fiberCond Prod.snd b hb).map Prod.fst)
  · simp
private lemma pmfShannonEntropyReal_cond_le_of_comp {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] (r : PMF (α × β)) (g : β → γ) : pmfShannonEntropyReal r -
      pmfShannonEntropyReal (r.map Prod.snd) ≤ pmfShannonEntropyReal (r.map fun z ↦ (z.1, g z.2)) -
        pmfShannonEntropyReal (r.map fun z ↦ g z.2) := by
  have hssa := pmfShannonEntropyReal_strong_subadd (r.map fun z ↦ (z, g z.2))
  rw [pmfShannonEntropyReal_map_of_injective r (fun _ _ h ↦ (Prod.mk.inj h).1),
    show (r.map fun z ↦ (z, g z.2)).map Prod.snd = r.map (fun z ↦ g z.2) by
      simp [PMF.map_comp]; rfl,
    show ((r.map fun z ↦ (z, g z.2)).map fun z ↦ (z.1.1, z.2)) = r.map (fun z ↦ (z.1, g z.2)) by
      simp [PMF.map_comp]; rfl,
    show ((r.map fun z ↦ (z, g z.2)).map fun z ↦ (z.1.2, z.2)) =
      (r.map Prod.snd).map (fun b ↦ (b, g b)) by simp [PMF.map_comp]; rfl,
    pmfShannonEntropyReal_map_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)] at hssa; linarith
private lemma mac_converse_fano_fst_and_sum {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteMAC X₁ X₂ Y) {n M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (C : MACBlockCode X₁ X₂ Y n M₁ M₂) :
    let p₁ := macEmpInputPMF hM₁ C.enc₁; let p₂ := macEmpInputPMF hM₂ C.enc₂
    let pe := macAvgErrorProb W C
    Real.log (M₁ : ℝ) ≤ (∑ t : Fin n, macMutInfo₁ (p₁ t) (p₂ t) W) +
      Real.log 2 + pe * Real.log (M₁ : ℝ) ∧
    Real.log (M₁ : ℝ) + Real.log (M₂ : ℝ) ≤ (∑ t : Fin n, macMutInfoSum (p₁ t) (p₂ t) W) +
      Real.log 2 + pe * Real.log ((M₁ * M₂ : ℕ) : ℝ) := by
  classical
  have : Nonempty (Fin M₁) := Fin.pos_iff_nonempty.mp hM₁
  have : Nonempty (Fin M₂) := Fin.pos_iff_nonempty.mp hM₂
  let u₁ := PMF.uniformFintype (Fin M₁); let u₂ := PMF.uniformFintype (Fin M₂)
  let K : Fin M₁ × Fin M₂ → PMF (Fin n → Y) :=
    fun m ↦ PMF.pi fun t : Fin n ↦ W (C.enc₁ m.1 t) (C.enc₂ m.2 t)
  let μ := (u₁.prod u₂).bind fun m ↦ (K m).map (m, ·)
  let p₁ := macEmpInputPMF hM₁ C.enc₁; let p₂ := macEmpInputPMF hM₂ C.enc₂
  let μt := fun t ↦ macJointPMF (p₁ t) (p₂ t) W
  have hpe_eq : (∑ z : (Fin M₁ × Fin M₂) × (Fin n → Y),
      if C.dec z.2 ≠ z.1 then (μ z).toReal else 0) = macAvgErrorProb W C := by
    rw [macAvgErrorProb, ite_eq_right_iff.mpr (fun h ↦ by omega), Fintype.sum_prod_type,
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs
        · simp only [μ, K, u₁, u₂, pmf_bind_pair_apply, PMF.prod_apply, PMF.uniformFintype_apply,
            Fintype.card_fin, PMF.pi_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
            ENNReal.toReal_natCast, ENNReal.toReal_prod, Nat.cast_mul, mul_inv]
        · rw [mul_zero]
  have hH_u1 : pmfShannonEntropyReal u₁ = Real.log (M₁ : ℝ) := by
    simpa [Fintype.card_fin] using (pmfShannonEntropyReal_eq_log_card_iff u₁).mpr rfl
  have hH_u2 : pmfShannonEntropyReal u₂ = Real.log (M₂ : ℝ) := by
    simpa [Fintype.card_fin] using (pmfShannonEntropyReal_eq_log_card_iff u₂).mpr rfl
  have hprod_map : ∀ t : Fin n,
      (u₁.prod u₂).map (fun m ↦ (C.enc₁ m.1 t, C.enc₂ m.2 t)) = (p₁ t).prod (p₂ t) := fun t ↦ by
    ext ⟨x₁, x₂⟩
    rw [PMF.prod_apply, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type,
      show p₁ t x₁ = ∑ m₁, if x₁ = C.enc₁ m₁ t then u₁ m₁ else 0 by
        rw [show p₁ t = u₁.map (fun m ↦ C.enc₁ m t) from rfl, PMF.map_apply, tsum_fintype],
      show p₂ t x₂ = ∑ m₂, if x₂ = C.enc₂ m₂ t then u₂ m₂ else 0 by
        rw [show p₂ t = u₂.map (fun m ↦ C.enc₂ m t) from rfl, PMF.map_apply, tsum_fintype],
      Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ by
      by_cases h1 : x₁ = C.enc₁ m₁ t <;> by_cases h2 : x₂ = C.enc₂ m₂ t <;>
        simp [h1, h2, PMF.prod_apply]
  have hcoord : ∀ t : Fin n,
      (μ.map fun z ↦ ((C.enc₁ z.1.1 t, C.enc₂ z.1.2 t), z.2 t)) = μt t := fun t ↦ by
    rw [show μt t = _ from macJointPMF_def _ _ _, ← hprod_map t, PMF.bind_map, show μ = _ from rfl,
      PMF.map_bind]; congr 1; funext m
    change ((K m).map (m, ·)).map (fun z ↦ ((C.enc₁ z.1.1 t, C.enc₂ z.1.2 t), z.2 t)) = _
    rw [PMF.map_comp, Function.comp_apply,
      ← pmf_pi_map_eval (fun s : Fin n ↦ W (C.enc₁ m.1 s) (C.enc₂ m.2 s)) t, PMF.map_comp]; rfl
  have hcond_eq : pmfShannonEntropyReal μ - (Real.log (M₁ : ℝ) + Real.log (M₂ : ℝ)) =
      ∑ t : Fin n, (pmfShannonEntropyReal (μt t) -
        (pmfShannonEntropyReal (p₁ t) + pmfShannonEntropyReal (p₂ t))) := by
    rw [pmfShannonEntropyReal_bind_pair, pmfShannonEntropyReal_prod, hH_u1, hH_u2,
      add_sub_cancel_left]
    simp_rw [show ∀ m, pmfShannonEntropyReal (K m) = ∑ t : Fin n, pmfShannonEntropyReal
      (W (C.enc₁ m.1 t) (C.enc₂ m.2 t)) from fun _ ↦ pmfShannonEntropyReal_pi _, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [show μt t = _ from macJointPMF_def _ _ _, pmfShannonEntropyReal_bind_pair,
      pmfShannonEntropyReal_prod, add_sub_cancel_left, ← hprod_map t]
    exact (sum_map_mul_toReal (u₁.prod u₂) (fun m ↦ (C.enc₁ m.1 t, C.enc₂ m.2 t))
      (fun x ↦ pmfShannonEntropyReal (W x.1 x.2))).symm
  constructor
  · let f₁ : (Fin M₁ × Fin M₂) × (Fin n → Y) → Fin M₁ × (Fin M₂ × (Fin n → Y)) :=
      fun z ↦ (z.1.1, (z.1.2, z.2))
    have hfano := pmfShannonEntropyReal_sub_snd_le_fano (μ.map f₁) (fun w ↦ (C.dec w.2).1)
    have hpe1 : (∑ z, if z.1 ≠ (C.dec z.2.2).1 then (μ.map f₁ z).toReal else 0) ≤
        macAvgErrorProb W C := by
      rw [sum_map_ite_toReal μ f₁, ← hpe_eq]; exact Finset.sum_le_sum fun _ _ ↦ by
        split_ifs with h1 h2 <;> [exact le_rfl;
          exact absurd (congrArg Prod.fst (not_ne_iff.mp h2)).symm h1;
          exact ENNReal.toReal_nonneg; exact le_rfl]
    rw [Fintype.card_fin, pmfShannonEntropyReal_map_of_injective μ (fun _ _ h ↦ Prod.ext
      (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
      (Prod.mk.inj (Prod.mk.inj h).2).2)] at hfano
    have hY_le : pmfShannonEntropyReal ((μ.map f₁).map Prod.snd) - Real.log (M₂ : ℝ) ≤
        ∑ t : Fin n, (pmfShannonEntropyReal ((μt t).map fun z ↦ (z.1.2, z.2)) -
          pmfShannonEntropyReal (p₂ t)) := by
      let r : PMF ((Fin n → Y) × Fin M₂) := μ.map fun z ↦ (z.2, z.1.2)
      have hr_snd : r.map Prod.snd = u₂ := by
        rw [show r.map Prod.snd = (μ.map Prod.fst).map Prod.snd by simp [r, PMF.map_comp]; rfl,
          pmf_bind_pair_map_fst, pmf_prod_map_snd]
      rw [show pmfShannonEntropyReal ((μ.map f₁).map Prod.snd) = pmfShannonEntropyReal r by
            rw [show (μ.map f₁).map Prod.snd = r.map Prod.swap by simp [f₁, r, PMF.map_comp]; rfl]
            exact pmfShannonEntropyReal_map_of_injective r Prod.swap_injective, ← hH_u2, ← hr_snd]
      refine (pmfShannonEntropyReal_cond_pi_le_sum r).trans (Finset.sum_le_sum fun t _ ↦ ?_)
      have hdp := pmfShannonEntropyReal_cond_le_of_comp (r.map fun z ↦ (z.1 t, z.2)) (C.enc₂ · t)
      rwa [show (r.map fun z ↦ (z.1 t, z.2)).map Prod.snd = r.map Prod.snd by
          simp [PMF.map_comp]; rfl,
        show pmfShannonEntropyReal ((r.map fun z ↦ (z.1 t, z.2)).map fun w ↦ (w.1, C.enc₂ w.2 t)) =
          pmfShannonEntropyReal ((μt t).map fun z ↦ (z.1.2, z.2)) by
          rw [← hcoord t, ← pmfShannonEntropyReal_map_of_injective _ Prod.swap_injective]
          congr 1; simp [r, PMF.map_comp]; rfl,
        show (r.map fun z ↦ (z.1 t, z.2)).map (fun w ↦ C.enc₂ w.2 t) = p₂ t by
          rw [show p₂ t = (r.map Prod.snd).map (C.enc₂ · t) by rw [hr_snd]; rfl]
          simp [PMF.map_comp]; rfl] at hdp
    have hsum : ∑ t : Fin n, macMutInfo₁ (p₁ t) (p₂ t) W =
        (∑ t : Fin n, (pmfShannonEntropyReal ((μt t).map fun z ↦ (z.1.2, z.2)) -
          pmfShannonEntropyReal (p₂ t))) - (∑ t : Fin n, (pmfShannonEntropyReal (μt t) -
          (pmfShannonEntropyReal (p₁ t) + pmfShannonEntropyReal (p₂ t)))) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by
        dsimp only [macMutInfo₁, μt]; ring
    linarith [mul_le_mul_of_nonneg_right hpe1 (Real.log_nonneg (Nat.one_le_cast.mpr hM₁))]
  · have hfano := pmfShannonEntropyReal_sub_snd_le_fano μ C.dec
    rw [show (∑ z, if z.1 ≠ C.dec z.2 then (μ z).toReal else 0) = macAvgErrorProb W C by
        rw [← hpe_eq]; exact Finset.sum_congr rfl fun _ _ ↦ if_congr ne_comm rfl rfl,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hfano
    have hY_le : pmfShannonEntropyReal (μ.map Prod.snd) ≤
        ∑ t : Fin n, pmfShannonEntropyReal ((μt t).map Prod.snd) :=
      (pmfShannonEntropyReal_pi_le_sum (μ.map Prod.snd)).trans_eq
        (Finset.sum_congr rfl fun t _ ↦ by rw [← hcoord t]; congr 1; simp [PMF.map_comp]; rfl)
    have hsum : ∑ t : Fin n, macMutInfoSum (p₁ t) (p₂ t) W =
        (∑ t : Fin n, pmfShannonEntropyReal ((μt t).map Prod.snd)) -
        (∑ t : Fin n, (pmfShannonEntropyReal (μt t) -
          (pmfShannonEntropyReal (p₁ t) + pmfShannonEntropyReal (p₂ t)))) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by
        dsimp only [macMutInfoSum, μt]; ring
    linarith

/-- **2-user MAC Fano converse**: for any block code `C` with `M₁, M₂ ≥ 1`, the message
log-cardinalities are bounded by the summed coordinate mutual informations plus `log 2` and
the Fano error term. -/
theorem mac_converse_fano {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteMAC X₁ X₂ Y) {n M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (C : MACBlockCode X₁ X₂ Y n M₁ M₂) :
    let p₁ := macEmpInputPMF hM₁ C.enc₁; let p₂ := macEmpInputPMF hM₂ C.enc₂
    let pe := macAvgErrorProb W C
    Real.log (M₁ : ℝ) ≤ (∑ t : Fin n, macMutInfo₁ (p₁ t) (p₂ t) W) +
      Real.log 2 + pe * Real.log (M₁ : ℝ) ∧
    Real.log (M₂ : ℝ) ≤ (∑ t : Fin n, macMutInfo₂ (p₁ t) (p₂ t) W) +
      Real.log 2 + pe * Real.log (M₂ : ℝ) ∧
    Real.log (M₁ : ℝ) + Real.log (M₂ : ℝ) ≤ (∑ t : Fin n, macMutInfoSum (p₁ t) (p₂ t) W) +
      Real.log 2 + pe * Real.log ((M₁ * M₂ : ℕ) : ℝ) := by
  classical
  obtain ⟨h1, h3⟩ := mac_converse_fano_fst_and_sum W hM₁ hM₂ C
  let Wswap : DiscreteMAC X₂ X₁ Y := fun x₂ x₁ ↦ W x₁ x₂
  let Cswap : MACBlockCode X₂ X₁ Y n M₂ M₁ := ⟨C.enc₂, C.enc₁, fun y ↦ (C.dec y).swap⟩
  have h2 := (mac_converse_fano_fst_and_sum Wswap hM₂ hM₁ Cswap).1
  have hpe_swap : macAvgErrorProb Wswap Cswap = macAvgErrorProb W C := by
    rw [macAvgErrorProb, macAvgErrorProb, ite_eq_right_iff.mpr (fun h ↦ by omega),
      ite_eq_right_iff.mpr (fun h ↦ by omega), mul_comm M₂ M₁, Finset.sum_comm]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ if_congr
        (by simp only [Cswap, ne_eq, Prod.swap_eq_iff_eq_swap, Prod.swap_prod_mk]) rfl rfl
  have hI_swap : ∀ (q₁ : PMF X₁) (q₂ : PMF X₂),
      macMutInfo₁ q₂ q₁ Wswap = macMutInfo₂ q₁ q₂ W := fun q₁ q₂ ↦ by
    have hJ : macJointPMF q₂ q₁ Wswap = (macJointPMF q₁ q₂ W).map fun z ↦ (z.1.swap, z.2) := by
      ext ⟨⟨x₂, x₁⟩, y⟩
      rw [macJointPMF_apply, PMF.map_apply, tsum_eq_single ((x₁, x₂), y) (fun z hz ↦ by
        simp [show ¬ ((x₂, x₁), y) = (z.1.swap, z.2) from fun h ↦ hz (Prod.ext
          (Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).2.symm (Prod.mk.inj (Prod.mk.inj h).1).1.symm)
          (Prod.mk.inj h).2.symm)])]; simp [Wswap, macJointPMF_apply, mul_comm]
    dsimp only [macMutInfo₁, macMutInfo₂]
    rw [hJ, pmfShannonEntropyReal_map_of_injective _ fun _ _ h ↦
        Prod.ext (Prod.swap_injective (Prod.mk.inj h).1) (Prod.mk.inj h).2,
      show ((macJointPMF q₁ q₂ W).map fun z ↦ (z.1.swap, z.2)).map (fun z ↦ (z.1.2, z.2)) =
        (macJointPMF q₁ q₂ W).map fun z ↦ (z.1.1, z.2) by rw [PMF.map_comp]; rfl]
  dsimp only at h1 h2 h3 ⊢; rw [hpe_swap] at h2; simp_rw [hI_swap] at h2; exact ⟨h1, h2, h3⟩

/-- Asymptotic achievability of a nonnegative rate pair `R : ℝ × ℝ` over a 2-user discrete MAC. -/
def IsMACAchievable {X₁ X₂ Y : Type*} [Fintype Y] (W : DiscreteMAC X₁ X₂ Y) (R : ℝ × ℝ) : Prop :=
  0 ≤ R.1 ∧ 0 ≤ R.2 ∧ ∀ ε > 0, ∀ N : ℕ, ∃ (n M₁ M₂ : ℕ) (C : MACBlockCode X₁ X₂ Y n M₁ M₂),
    N ≤ n ∧ 1 ≤ n ∧ 1 ≤ M₁ ∧ 1 ≤ M₂ ∧
    R.1 - ε ≤ Real.log (M₁ : ℝ) / (n : ℝ) ∧ R.2 - ε ≤ Real.log (M₂ : ℝ) / (n : ℝ) ∧
    macAvgErrorProb W C ≤ ε

/-- Definitional equation for `IsMACAchievable`. -/
theorem isMACAchievable_def {X₁ X₂ Y : Type*} [Fintype Y] (W : DiscreteMAC X₁ X₂ Y)
    (R : ℝ × ℝ) :
    IsMACAchievable W R = (0 ≤ R.1 ∧ 0 ≤ R.2 ∧ ∀ ε > 0, ∀ N : ℕ,
      ∃ (n M₁ M₂ : ℕ) (C : MACBlockCode X₁ X₂ Y n M₁ M₂),
        N ≤ n ∧ 1 ≤ n ∧ 1 ≤ M₁ ∧ 1 ≤ M₂ ∧
        R.1 - ε ≤ Real.log (M₁ : ℝ) / (n : ℝ) ∧ R.2 - ε ≤ Real.log (M₂ : ℝ) / (n : ℝ) ∧
        macAvgErrorProb W C ≤ ε) := by rfl

/-- Characterization of `IsMACAchievable`. -/
theorem isMACAchievable_iff {X₁ X₂ Y : Type*} [Fintype Y] (W : DiscreteMAC X₁ X₂ Y)
    (R : ℝ × ℝ) :
    IsMACAchievable W R ↔ 0 ≤ R.1 ∧ 0 ≤ R.2 ∧ ∀ ε > 0, ∀ N : ℕ,
      ∃ (n M₁ M₂ : ℕ) (C : MACBlockCode X₁ X₂ Y n M₁ M₂),
        N ≤ n ∧ 1 ≤ n ∧ 1 ≤ M₁ ∧ 1 ≤ M₂ ∧
        R.1 - ε ≤ Real.log (M₁ : ℝ) / (n : ℝ) ∧ R.2 - ε ≤ Real.log (M₂ : ℝ) / (n : ℝ) ∧
        macAvgErrorProb W C ≤ ε := by rw [isMACAchievable_def]

/-- The zero rate pair `(0, 0)` is achievable on any 2-user discrete MAC with nonempty input
alphabets. -/
theorem isMACAchievable_zero {X₁ X₂ Y : Type*} [Nonempty X₁] [Nonempty X₂] [Fintype Y]
    (W : DiscreteMAC X₁ X₂ Y) : IsMACAchievable W (0, 0) := by
  refine ⟨le_rfl, le_rfl, fun ε hε N ↦ ?_⟩
  let x₁ : X₁ := Classical.arbitrary X₁
  let x₂ : X₂ := Classical.arbitrary X₂
  let n : ℕ := max 1 N
  let C : MACBlockCode X₁ X₂ Y n 1 1 := ⟨fun _ _ ↦ x₁, fun _ _ ↦ x₂, fun _ ↦ (0, 0)⟩
  have hpe : macAvgErrorProb W C = 0 := by
    rw [macAvgErrorProb_def]
    simp [C]
  refine ⟨n, 1, 1, C, le_max_right _ _, le_max_left _ _, le_rfl, le_rfl, by simp; linarith,
    by simp; linarith, by rw [hpe]; exact hε.le⟩

/-- **Asymptotic 2-user MAC converse**: every achievable rate pair belongs to the closure of the
convex hull of the union of MAC pentagons over all product input distributions `(p₁, p₂)`. -/
theorem isMACAchievable_mem_closure_convexHull {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂]
    [Fintype Y] (W : DiscreteMAC X₁ X₂ Y) {R : ℝ × ℝ} (hR : IsMACAchievable W R) :
    R ∈ closure (convexHull ℝ (⋃ (p₁ : PMF X₁) (p₂ : PMF X₂), macPentagonRegion p₁ p₂ W)) := by
  rcases hR with ⟨hR1_nn, hR2_nn, hach⟩; rw [Metric.mem_closure_iff]; intro ε hε
  let η : ℝ := min (2⁻¹ : ℝ) (ε / (4 * (1 + R.1 + R.2)))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  obtain ⟨n, M₁, M₂, C, hN, hn, hM₁, hM₂, hrate1, hrate2, herr⟩ :=
    hach η hη_pos (max 1 (Nat.ceil (4 * Real.log 2 / ε)))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog2_div : Real.log 2 / (n : ℝ) ≤ ε / 4 := (div_le_iff₀ hn_pos).mpr (by
    linarith [(div_le_iff₀ hε).mp ((Nat.le_ceil _).trans
      (Nat.cast_le.mpr ((le_max_right _ _).trans hN)))])
  have hpe_le1 : macAvgErrorProb W C ≤ 1 := herr.trans ((min_le_left _ _).trans (by norm_num))
  obtain ⟨hb1, hb2, hb3⟩ := mac_converse_fano W hM₁ hM₂ C
  let p₁ := macEmpInputPMF hM₁ C.enc₁; let p₂ := macEmpInputPMF hM₂ C.enc₂
  let I₁ := fun t ↦ macMutInfo₁ (p₁ t) (p₂ t) W; let I₂ := fun t ↦ macMutInfo₂ (p₁ t) (p₂ t) W
  let Is := fun t ↦ macMutInfoSum (p₁ t) (p₂ t) W
  let m₁ := fun t ↦ macMarginalMutInfo₁ (p₁ t) (p₂ t) W
  let m₂ := fun t ↦ macMarginalMutInfo₂ (p₁ t) (p₂ t) W
  set a₁ := (∑ t : Fin n, I₁ t) / (n : ℝ); set a₂ := (∑ t : Fin n, I₂ t) / (n : ℝ)
  set s := (∑ t : Fin n, Is t) / (n : ℝ); set b₁ := (∑ t : Fin n, m₁ t) / (n : ℝ)
  set pe := macAvgErrorProb W C
  set r₁ := (1 - pe) * (Real.log (M₁ : ℝ) / (n : ℝ)) - Real.log 2 / (n : ℝ)
  set r₂ := (1 - pe) * (Real.log (M₂ : ℝ) / (n : ℝ)) - Real.log 2 / (n : ℝ)
  have hr1_le : r₁ ≤ a₁ := (le_div_iff₀' hn_pos).mpr (by
    rw [show (n : ℝ) * r₁ = (1 - pe) * Real.log (M₁ : ℝ) - Real.log 2 by
      dsimp only [r₁]; field_simp [hn_pos.ne']]; linarith)
  have hr2_le : r₂ ≤ a₂ := (le_div_iff₀' hn_pos).mpr (by
    rw [show (n : ℝ) * r₂ = (1 - pe) * Real.log (M₂ : ℝ) - Real.log 2 by
      dsimp only [r₂]; field_simp [hn_pos.ne']]; linarith)
  have hr12_le : r₁ + r₂ ≤ s := (le_div_iff₀' hn_pos).mpr (by
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_pos.mpr hM₁).ne' (Nat.cast_pos.mpr hM₂).ne'] at hb3
    rw [show (n : ℝ) * (r₁ + r₂) = (1 - pe) * (Real.log (M₁ : ℝ) + Real.log (M₂ : ℝ)) -
      2 * Real.log 2 by dsimp only [r₁, r₂]; field_simp [hn_pos.ne']; ring]
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)])
  have havg : ∀ {f g : Fin n → ℝ}, (∀ t, f t ≤ g t) → (∑ t, f t) / (n : ℝ) ≤ (∑ t, g t) / (n : ℝ) :=
    fun h ↦ div_le_div_of_nonneg_right (Finset.sum_le_sum fun t _ ↦ h t) hn_pos.le
  have h0_le : ∀ {f : Fin n → ℝ}, (∀ t, 0 ≤ f t) → 0 ≤ (∑ t, f t) / (n : ℝ) :=
    fun h ↦ div_nonneg (Finset.sum_nonneg fun t _ ↦ h t) hn_pos.le
  have hb1_le_a1 : b₁ ≤ a₁ := havg fun t ↦ by have := mac_info_ineqs (p₁ t) (p₂ t) W; linarith
  have ha1_nn : 0 ≤ a₁ := h0_le fun t ↦ by have := mac_info_ineqs (p₁ t) (p₂ t) W; linarith
  have ha2_nn : 0 ≤ a₂ := h0_le fun t ↦ by have := mac_info_ineqs (p₁ t) (p₂ t) W; linarith
  have ha1_le_s : a₁ ≤ s := havg fun t ↦ by have := mac_info_ineqs (p₁ t) (p₂ t) W; linarith
  have hb1_nn : 0 ≤ b₁ := h0_le fun t ↦ (mac_info_ineqs (p₁ t) (p₂ t) W).1
  have hb1_a2_eq : b₁ + a₂ = s := by
    dsimp only [b₁, a₂, s]; rw [← add_div, ← Finset.sum_add_distrib]
    exact congrArg (· / (n : ℝ)) (Finset.sum_congr rfl fun t _ ↦ (mac_info_ineqs _ _ _).2.2.2.1)
  let q₁ := min (max 0 r₁) R.1; let q₂ := min (max 0 r₂) R.2
  have hq1_le : q₁ ≤ a₁ := (min_le_left _ _).trans (max_le ha1_nn hr1_le)
  have hq2_le : q₂ ≤ a₂ := (min_le_left _ _).trans (max_le ha2_nn hr2_le)
  have hq12_le : q₁ + q₂ ≤ s := by
    have h1 := min_le_left (max 0 r₁) R.1; have h2 := min_le_left (max 0 r₂) R.2
    rcases max_choice 0 r₁ with hm1 | hm1 <;> rcases max_choice 0 r₂ with hm2 | hm2 <;>
      linarith only [h1, h2, hm1, hm2, hb1_nn, hb1_a2_eq, ha1_le_s, ha2_nn, hr1_le, hr2_le, hr12_le]
  let q₁' := max b₁ q₁; let q₂' := s - q₁'
  have hq2_le' : q₂ ≤ q₂' := by
    dsimp only [q₂']; rcases max_choice b₁ q₁ with hm | hm
    · rw [show q₁' = b₁ from hm]; linarith only [hb1_a2_eq, hq2_le]
    · rw [show q₁' = q₁ from hm]; linarith only [hq12_le]
  have hfrac : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → ∃ α : ℝ, 0 ≤ α ∧ α ≤ 1 ∧ α * y = x :=
    fun {x y} hx hxy ↦ by
      by_cases hy : y = 0
      · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
      · have hp := lt_of_le_of_ne (hx.trans hxy) (Ne.symm hy)
        exact ⟨x / y, div_nonneg hx hp.le, (div_le_one hp).mpr hxy, div_mul_cancel₀ _ hy⟩
  obtain ⟨lam, hlam0, hlam1, hlam_eq⟩ :=
    hfrac (sub_nonneg.mpr (le_max_left b₁ q₁)) (sub_le_sub_right (max_le hb1_le_a1 hq1_le) b₁)
  obtain ⟨α₁, hα₁0, hα₁1, hα₁_eq⟩ := hfrac (le_min (le_max_left _ _) hR1_nn) (le_max_right b₁ q₁)
  obtain ⟨α₂, hα₂0, hα₂1, hα₂_eq⟩ := hfrac (le_min (le_max_left _ _) hR2_nn) hq2_le'
  let v : Fin n → ℝ × ℝ := fun t ↦ (1 - lam) • (m₁ t, I₂ t) + lam • (I₁ t, m₂ t)
  let U : Set (ℝ × ℝ) := ⋃ (p₁ : PMF X₁) (p₂ : PMF X₂), macPentagonRegion p₁ p₂ W
  refine ⟨(q₁, q₂), ?_, ?_⟩
  · have hcomb := (convex_convexHull ℝ U).sum_mem (t := Finset.univ)
      (w := fun _ : Fin n ↦ (n : ℝ)⁻¹) (z := fun t ↦ (α₁ * (v t).1, α₂ * (v t).2))
      (fun _ _ ↦ inv_nonneg.mpr hn_pos.le) (by simp [hn_pos.ne']) fun t _ ↦
        subset_convexHull ℝ U (Set.mem_iUnion.mpr ⟨p₁ t, Set.mem_iUnion.mpr ⟨p₂ t, by
          obtain ⟨-, -, hconv, hc1, hc2, -⟩ := macPentagonRegion_polymatroid (p₁ t) (p₂ t) W
          rcases (mem_macPentagonRegion_iff _ _ _ _).mp
            (hconv hc1 hc2 (sub_nonneg.mpr hlam1) hlam0 (by ring)) with ⟨c1, c2, c3, c4, c5⟩
          exact ⟨mul_nonneg hα₁0 c1, mul_nonneg hα₂0 c2,
            (mul_le_of_le_one_left c1 hα₁1).trans c3, (mul_le_of_le_one_left c2 hα₂1).trans c4,
            by linarith only [c5, mul_le_of_le_one_left c1 hα₁1, mul_le_of_le_one_left c2 hα₂1]⟩⟩⟩)
    have hsm2 : (∑ t : Fin n, m₂ t) / (n : ℝ) = s - a₁ := by
      dsimp only [s, a₁]; rw [← sub_div, ← Finset.sum_sub_distrib]
      exact congrArg (· / (n : ℝ)) (Finset.sum_congr rfl fun t _ ↦ by
        have := (mac_info_ineqs (p₁ t) (p₂ t) W).2.2.2.2; linarith)
    have hlin : ∀ (c d : ℝ) (f : Fin n → ℝ),
        (∑ t : Fin n, (n : ℝ)⁻¹ * (c * (d * f t))) = c * (d * ((∑ t, f t) / (n : ℝ))) :=
      fun _ _ _ ↦ by
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]; field_simp [hn_pos.ne']
    rwa [show (∑ t : Fin n, (n : ℝ)⁻¹ • (α₁ * (v t).1, α₂ * (v t).2)) = (q₁, q₂) by
      ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, v,
        Prod.fst_add, Prod.snd_add, mul_add, Finset.sum_add_distrib, hlin]
      · have h1 : (1 - lam) * b₁ + lam * a₁ = max b₁ q₁ := by linarith only [hlam_eq]
        rw [← mul_add, h1]; exact hα₁_eq
      · rw [hsm2]
        have h2 : (1 - lam) * a₂ + lam * (s - a₁) = q₂' := by
          dsimp only [q₂', q₁']; rw [← hb1_a2_eq]; linarith only [hlam_eq]
        rw [← mul_add, h2]; exact hα₂_eq] at hcomb
  · have hp : 0 < 1 + R.1 + R.2 := by linarith only [hR1_nn, hR2_nn]
    have hηb : η * (1 + R.1 + R.2) ≤ ε / 4 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le).trans_eq (by field_simp [hp.ne'])
    have hpe_nn : 0 ≤ pe := by
      dsimp only [pe, macAvgErrorProb]; rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
          split_ifs <;> [exact Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg; exact le_rfl])
    have hdist : ∀ {ri Ri Mi : ℝ}, 0 ≤ Ri → Ri - η ≤ Mi →
        ri = (1 - pe) * Mi - Real.log 2 / (n : ℝ) → 1 + Ri ≤ 1 + R.1 + R.2 →
        |Ri - min (max 0 ri) Ri| < ε := fun {ri Ri Mi} hRi hMi hri hRle ↦ by
      have hηi : η * (1 + Ri) ≤ ε / 4 := (mul_le_mul_of_nonneg_left hRle hη_pos.le).trans hηb
      have hge1 : Ri - η * (1 + Ri) - Real.log 2 / (n : ℝ) ≤ ri := by
        have h1 := mul_le_mul_of_nonneg_left hMi (sub_nonneg.mpr hpe_le1)
        have h2 := mul_le_mul_of_nonneg_right herr hRi
        have h3 : (1 - pe) * η ≤ η := by nlinarith only [hpe_nn, hη_pos]
        linarith only [hri, h1, h2, h3]
      have hge : Ri - η * (1 + Ri) - Real.log 2 / (n : ℝ) ≤ min (max 0 ri) Ri := le_min
        (hge1.trans (le_max_right 0 ri))
        (by linarith only [mul_nonneg hη_pos.le (by linarith only [hRi] : 0 ≤ 1 + Ri),
          div_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) hn_pos.le])
      rw [abs_lt]; exact ⟨by linarith only [min_le_right (max 0 ri) Ri, hε],
        by linarith only [hge, hηi, hlog2_div, hε]⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨hdist hR1_nn hrate1 rfl (by linarith only [hR2_nn]),
      hdist hR2_nn hrate2 rfl (by linarith only [hR1_nn])⟩
/-- The deterministic binary adder MAC `W(x₁, x₂) = δ_{x₁ + x₂}` on `Bool × Bool → Fin 3`. -/
noncomputable def binaryAdderMAC : DiscreteMAC Bool Bool (Fin 3) :=
  fun x₁ x₂ ↦ PMF.pure ⟨x₁.toNat + x₂.toNat, by cases x₁ <;> cases x₂ <;> decide⟩

/-- Definitional equation for `binaryAdderMAC`. -/
theorem binaryAdderMAC_def :
    binaryAdderMAC = fun x₁ x₂ ↦
      PMF.pure ⟨x₁.toNat + x₂.toNat, by cases x₁ <;> cases x₂ <;> decide⟩ := by rfl

/-- Pointwise mass formula for `binaryAdderMAC`. -/
@[simp]
theorem binaryAdderMAC_apply (x₁ x₂ : Bool) (y : Fin 3) :
    binaryAdderMAC x₁ x₂ y =
      PMF.pure ⟨x₁.toNat + x₂.toNat, by cases x₁ <;> cases x₂ <;> decide⟩ y := by
  rw [binaryAdderMAC_def]

/-- Non-vacuity witness for the 2-user MAC pentagon: under uniform binary inputs, the binary adder
MAC exhibits a strict pentagon `0 < I(X₁; Y) < I(X₁; Y | X₂)` and sum rate `(3 / 2) log 2`. -/
theorem exists_binaryAdderMAC_strict_pentagon :
    let u := PMF.uniformFintype Bool
    0 < macMarginalMutInfo₁ u u binaryAdderMAC ∧
    macMarginalMutInfo₁ u u binaryAdderMAC < macMutInfo₁ u u binaryAdderMAC ∧
    macMutInfoSum u u binaryAdderMAC = (3 / 2 : ℝ) * Real.log 2 := by
  let u := PMF.uniformFintype Bool
  have hHu : pmfShannonEntropyReal u = Real.log 2 := by
    simpa [Fintype.card_bool] using (pmfShannonEntropyReal_eq_log_card_iff u).mpr rfl
  have hHμ : pmfShannonEntropyReal (macJointPMF u u binaryAdderMAC) = 2 * Real.log 2 := by
    rw [macJointPMF_def, pmfShannonEntropyReal_bind_pair, pmfShannonEntropyReal_prod, hHu]
    simp [binaryAdderMAC, pmfShannonEntropyReal_pure]; ring
  have hHproj : ∀ (proj : Bool × Bool → Bool), Function.Injective (fun p : Bool × Bool ↦
      (proj p, (⟨p.1.toNat + p.2.toNat, by cases p.1 <;> cases p.2 <;> decide⟩ : Fin 3))) →
      pmfShannonEntropyReal ((macJointPMF u u binaryAdderMAC).map fun z ↦ (proj z.1, z.2)) =
        2 * Real.log 2 := fun proj hinj ↦ by
    rw [show ((macJointPMF u u binaryAdderMAC).map fun z ↦ (proj z.1, z.2)) = (u.prod u).map fun p ↦
        (proj p, (⟨p.1.toNat + p.2.toNat, by cases p.1 <;> cases p.2 <;> decide⟩ : Fin 3)) by
        rw [macJointPMF_def, PMF.map_bind]; congr 1; funext ⟨_, _⟩
        rw [PMF.map_comp]; exact PMF.pure_map _ _,
      pmfShannonEntropyReal_map_of_injective _ hinj, pmfShannonEntropyReal_prod, hHu]; ring
  have hH1Y := hHproj Prod.fst (by decide); have hH2Y := hHproj Prod.snd (by decide)
  have hHY : pmfShannonEntropyReal ((macJointPMF u u binaryAdderMAC).map Prod.snd) =
      (3 / 2 : ℝ) * Real.log 2 := by
    have hy : ∀ y : Fin 3, ((macJointPMF u u binaryAdderMAC).map Prod.snd y).toReal =
        if y = 1 then (1 / 2 : ℝ) else 1 / 4 := fun y ↦ by
      rw [PMF.map_snd_apply_fintype,
        ENNReal.toReal_sum fun a _ ↦ (macJointPMF u u binaryAdderMAC).apply_ne_top (a, y),
        Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, macJointPMF_apply, u, PMF.uniformFintype_apply,
        Fintype.card_bool, Nat.cast_ofNat, binaryAdderMAC, PMF.pure_apply]; fin_cases y <;> norm_num
    rw [pmfShannonEntropyReal_def, Fin.sum_univ_three, hy 0, hy 1, hy 2]
    simp only [Fin.isValue, Fin.zero_eq_one_iff, Nat.reduceEqDiff, ↓reduceIte,
      Fin.reduceEq, Real.negMulLog]
    rw [show Real.log ((1 : ℝ) / 4) = -(2 * Real.log 2) by
      rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring,
      show Real.log ((1 : ℝ) / 2) = -Real.log 2 by rw [one_div, Real.log_inv]]; ring
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  dsimp only [macMarginalMutInfo₁, macMutInfo₁, macMutInfoSum]
  rw [hHu, hHμ, hH1Y, hH2Y, hHY]; exact ⟨by linarith, by linarith, by ring⟩

/-- Positive and negative `IsMACAchievable` witnesses on `binaryAdderMAC`:
1. The symmetric time-sharing rate pair `(log 2 / 2, log 2 / 2)` is achievable with zero error.
2. The sum-rate pair `(log 2, log 2)` is not achievable because `2 log 2 > log 3`. -/
theorem exists_binaryAdderMAC_achievable_and_impossibility :
    IsMACAchievable binaryAdderMAC (Real.log 2 / 2, Real.log 2 / 2) ∧
    ¬ IsMACAchievable binaryAdderMAC (Real.log 2, Real.log 2) := by
  refine ⟨⟨by positivity, by positivity, fun ε hε N ↦ ?_⟩, fun hbad ↦ ?_⟩
  · let k : ℕ := max 1 N
    let n : ℕ := 2 * k
    let M : ℕ := 2 ^ k
    have hk : 1 ≤ k := le_max_left 1 N
    have hM : 1 ≤ M := Nat.one_le_two_pow
    let e : (Fin k → Bool) ≃ Fin M :=
      (Fintype.equivFin (Fin k → Bool)).trans (finCongr (by simp [M]))
    let C : MACBlockCode Bool Bool (Fin 3) n M M :=
      { enc₁ := fun m t ↦ if ht : t.1 < k then e.symm m ⟨t.1, ht⟩ else false
        enc₂ := fun m t ↦ if ht : k ≤ t.1 then e.symm m ⟨t.1 - k, by omega⟩ else false
        dec := fun y ↦
          (e (fun j ↦ y ⟨j.1, by omega⟩ == 1), e (fun j ↦ y ⟨k + j.1, by omega⟩ == 1)) }
    have hdec : ∀ (m₁ m₂ : Fin M),
        C.dec (fun t ↦ ⟨(C.enc₁ m₁ t).toNat + (C.enc₂ m₂ t).toNat,
          by cases C.enc₁ m₁ t <;> cases C.enc₂ m₂ t <;> decide⟩) = (m₁, m₂) := fun m₁ m₂ ↦ by
      ext1
      · refine (congrArg e (funext fun j ↦ ?_)).trans (e.apply_symm_apply m₁)
        have h1 : C.enc₁ m₁ ⟨j.1, by omega⟩ = e.symm m₁ j := by simp [C, j.isLt]
        have h2 : C.enc₂ m₂ ⟨j.1, by omega⟩ = false := by
          simp [C, show ¬ (k ≤ j.1) by omega]
        dsimp only
        rw [h1, h2]
        cases e.symm m₁ j <;> decide
      · refine (congrArg e (funext fun j ↦ ?_)).trans (e.apply_symm_apply m₂)
        have h1 : C.enc₁ m₁ ⟨k + j.1, by omega⟩ = false := by simp [C]
        have h2 : C.enc₂ m₂ ⟨k + j.1, by omega⟩ = e.symm m₂ j := by simp [C]
        dsimp only
        rw [h1, h2]
        cases e.symm m₂ j <;> decide
    have hpe : macAvgErrorProb binaryAdderMAC C = 0 := by
      rw [macAvgErrorProb_def]
      split_ifs with h0
      · omega
      · have hsum : ∀ (m₁ m₂ : Fin M) (y : Fin n → Fin 3),
            (if C.dec y ≠ (m₁, m₂) then
              ∏ t : Fin n, (binaryAdderMAC (C.enc₁ m₁ t) (C.enc₂ m₂ t) (y t)).toReal
            else 0) = 0 := by
          intro m₁ m₂ y
          split_ifs with hne
          · have hy : ∃ t : Fin n, y t ≠ ⟨(C.enc₁ m₁ t).toNat + (C.enc₂ m₂ t).toNat,
                by cases C.enc₁ m₁ t <;> cases C.enc₂ m₂ t <;> decide⟩ := by
              by_contra hall
              push Not at hall
              have hy_eq : y = fun t ↦ ⟨(C.enc₁ m₁ t).toNat + (C.enc₂ m₂ t).toNat,
                  by cases C.enc₁ m₁ t <;> cases C.enc₂ m₂ t <;> decide⟩ := funext hall
              exact hne (hy_eq ▸ hdec m₁ m₂)
            obtain ⟨t₀, ht₀⟩ := hy
            refine Finset.prod_eq_zero (Finset.mem_univ t₀) ?_
            simp [binaryAdderMAC, PMF.pure_apply, ht₀]
          · rfl
        simp_rw [hsum]
        simp
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hrate : Real.log (M : ℝ) / (n : ℝ) = Real.log 2 / 2 := by
      dsimp only [M, n]
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hk_pos.ne']
    exact ⟨n, M, M, C, (le_max_right 1 N).trans (by omega), by omega, hM, hM,
      by rw [hrate]; linarith, by rw [hrate]; linarith, by rw [hpe]; exact hε.le⟩
  · have hmem := isMACAchievable_mem_closure_convexHull binaryAdderMAC hbad
    let S : Set (ℝ × ℝ) := {R | R.1 + R.2 ≤ Real.log 3}
    have hS_closed : IsClosed S :=
      isClosed_le (continuous_fst.add continuous_snd) continuous_const
    have hS_conv : Convex ℝ S := by
      rintro R₁ hR₁ R₂ hR₂ a b ha hb hab
      change a * R₁.1 + b * R₂.1 + (a * R₁.2 + b * R₂.2) ≤ Real.log 3
      calc a * R₁.1 + b * R₂.1 + (a * R₁.2 + b * R₂.2)
          = a * (R₁.1 + R₁.2) + b * (R₂.1 + R₂.2) := by ring
        _ ≤ a * Real.log 3 + b * Real.log 3 :=
            add_le_add (mul_le_mul_of_nonneg_left hR₁ ha) (mul_le_mul_of_nonneg_left hR₂ hb)
        _ = Real.log 3 := by rw [← add_mul, hab, one_mul]
    have hU_sub : (⋃ (p₁ : PMF Bool) (p₂ : PMF Bool),
      macPentagonRegion p₁ p₂ binaryAdderMAC) ⊆ S := by
      intro R hR
      simp only [Set.mem_iUnion, mem_macPentagonRegion_iff] at hR
      obtain ⟨p₁, p₂, -, -, -, -, hsum⟩ := hR
      have hfst := pmf_bind_pair_map_fst (p₁.prod p₂) (fun x ↦ binaryAdderMAC x.1 x.2)
      have hle_joint : pmfShannonEntropyReal p₁ + pmfShannonEntropyReal p₂ ≤
          pmfShannonEntropyReal (macJointPMF p₁ p₂ binaryAdderMAC) := by
        rw [← pmfShannonEntropyReal_prod, ← hfst, ← macJointPMF_def]
        exact pmfShannonEntropyReal_map_le (macJointPMF p₁ p₂ binaryAdderMAC) Prod.fst
      have hle_Y : pmfShannonEntropyReal ((macJointPMF p₁ p₂ binaryAdderMAC).map Prod.snd) ≤
          Real.log 3 := by
        simpa [Fintype.card_fin] using
          pmfShannonEntropyReal_le_log_card ((macJointPMF p₁ p₂ binaryAdderMAC).map Prod.snd)
      rw [macMutInfoSum_def] at hsum
      change R.1 + R.2 ≤ Real.log 3
      linarith
    have hcl : closure (convexHull ℝ
        (⋃ (p₁ : PMF Bool) (p₂ : PMF Bool), macPentagonRegion p₁ p₂ binaryAdderMAC)) ⊆ S :=
      hS_closed.closure_subset_iff.mpr (convexHull_min hU_sub hS_conv)
    have h34 : Real.log (3 : ℝ) < 2 * Real.log 2 := by
      rw [show (2 : ℝ) * Real.log 2 = Real.log (4 : ℝ) by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    have hle3 : Real.log 2 + Real.log 2 ≤ Real.log 3 := hcl hmem
    linarith

end PaperLib.InformationTheory.NetworkInformation
