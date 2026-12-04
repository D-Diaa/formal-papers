/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.LocalField.FarguesFontaine.VectorBundle
public import PaperLib.NumberTheory.LanglandsTrace.AdelicParabolic.BlockParabolic
public import PaperLib.RingTheory.FormalGroup.DieudonneModule.Basic
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Newton Polygons and Igusa Strata for One-Dimensional Barsotti–Tate Groups

Classification of one-dimensional Barsotti–Tate ($p$-divisible) groups of height $n$ by their
Dieudonné–Manin slope bundles on the Fargues–Fontaine curve, explicit semilinear Dieudonné module
realizations with central division algebra uniformizers and Brauer invariants, the exact
Newton-polygon specialization order governing the Igusa stratification, the associated maximal
two-block parabolic subgroups of $\mathrm{GL}_n$, and an instantiated height-$3$ family.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Slope classification: `IsOneDimBT`, `oneDimBTSlopeBundle`, `formalHeight`, `etaleHeight`,
  `isOneDimBT_iff_exists_formalHeight`, `oneDimBTSlopeBundle_injective`,
  `existsUnique_formalHeight_of_isOneDimBT`, `formalHeight_add_etaleHeight_of_isOneDimBT`,
  `isSemistable_oneDimBTSlopeBundle_iff`.
- Dieudonné realization and Brauer invariants: `FormalHeightDieudonne`, `EtaleHeightDieudonne`,
  `OneDimBTDieudonne`, `formalDieudonneUniformizer`, `formalDieudonneUnramifiedScalar`,
  `formalDieudonneUniformizer_pow_height`, `unramifiedScalar_mul_formalDieudonneUniformizer`,
  `formalDivisionBrauerInv`, `addOrderOf_formalDivisionBrauerInv`.
- Newton-polygon specialization order and parabolics: `oneDimBTNewtonPolygon`,
  `oneDimBTNewtonPolygon_le_iff`, `stratumIndices`, `closedStratumIndices`, `stratumDim`,
  `stratumCodim`, `stratumParabolic`, `stratumUnipotent`, `stratumLeviProj`, `stratumLeviEmbed`.
- Height-$3$ instantiation: `oneDimBT_three_strata`, `oneDimBT_three_newtonPolygon_strict_at_two`,
  `oneDimBT_three_closureSets`, `oneDimBT_three_brauerInvs`, `oneDimBT_three_parabolic_levi`.
-/

public section

namespace PaperLib.AlgebraicGeometry.IgusaLubinTate

open PaperLib.FarguesFontaine
open scoped BigOperators

/-! ### Section 1: One-Dimensional Height-n Barsotti–Tate Slope Classification -/

section SlopeClassification

private lemma rat_inv_nat_eq {h : ℕ} (hh : 1 ≤ h) :
    (1 / (h : ℚ)) = ⟨1, h, by omega, by simp⟩ := by
  simpa using Rat.num_div_den (⟨1, h, by omega, by simp⟩ : ℚ)

private lemma rat_inv_nat_num {h : ℕ} (hh : 1 ≤ h) : (1 / (h : ℚ)).num = 1 := by
  rw [rat_inv_nat_eq hh]

private lemma rat_inv_nat_den {h : ℕ} (hh : 1 ≤ h) : (1 / (h : ℚ)).den = h := by
  rw [rat_inv_nat_eq hh]

private lemma rat_eq_inv_den_of_num_eq_one {lam : ℚ} (hnum : lam.num = 1) :
    lam = 1 / (lam.den : ℚ) := by
  have h := Rat.num_div_den lam; rw [hnum, Int.cast_one] at h; exact h.symm

/-- Predicate characterizing the slope bundle of a one-dimensional Barsotti–Tate group of
height $n$: rank $n$, degree $1$, and all Harder–Narasimhan slopes in $[0, 1]$. -/
def IsOneDimBT (n : ℕ) (E : SlopeBundle) : Prop :=
  E.rank = n ∧ E.degree = 1 ∧ ∀ lam ∈ E.hnSupport, 0 ≤ lam ∧ lam ≤ 1

/-- Definitional unfolding of `IsOneDimBT`. -/
theorem isOneDimBT_def (n : ℕ) (E : SlopeBundle) :
    IsOneDimBT n E = (E.rank = n ∧ E.degree = 1 ∧ ∀ lam ∈ E.hnSupport, 0 ≤ lam ∧ lam ≤ 1) := by
  unfold IsOneDimBT; rfl

@[grind =] theorem isOneDimBT_iff {n : ℕ} {E : SlopeBundle} :
    IsOneDimBT n E ↔ E.rank = n ∧ E.degree = 1 ∧ ∀ lam ∈ E.hnSupport, 0 ≤ lam ∧ lam ≤ 1 := by
  rw [isOneDimBT_def]

/-- Canonical slope bundle $\mathcal{O}(1/h) \oplus \mathcal{O}^{\oplus (n - h)}$ of a
one-dimensional Barsotti–Tate group of height $n$ and formal connected height $h$. -/
noncomputable def oneDimBTSlopeBundle (n h : ℕ) : SlopeBundle :=
  SlopeBundle.isoclinic (1 / (h : ℚ)) 1 + SlopeBundle.trivial (n - h)

/-- Definitional unfolding of `oneDimBTSlopeBundle`. -/
theorem oneDimBTSlopeBundle_def (n h : ℕ) :
    oneDimBTSlopeBundle n h =
      SlopeBundle.isoclinic (1 / (h : ℚ)) 1 + SlopeBundle.trivial (n - h) := by
  unfold oneDimBTSlopeBundle; rfl

/-- Formal connected height $h(\mathcal{E}) = \mathrm{rk}(\mathcal{E}^{>0})$ of a slope bundle. -/
noncomputable def formalHeight (E : SlopeBundle) : ℕ := E.posPart.rank

/-- Definitional unfolding of `formalHeight`. -/
theorem formalHeight_def (E : SlopeBundle) : formalHeight E = E.posPart.rank := by
  unfold formalHeight; rfl

/-- Étale height $h^{\text{ét}}(\mathcal{E}) = \mathrm{rk}(\mathcal{E}^{=0})$ of a slope bundle. -/
noncomputable def etaleHeight (E : SlopeBundle) : ℕ := E.zeroPart.rank

/-- Definitional unfolding of `etaleHeight`. -/
theorem etaleHeight_def (E : SlopeBundle) : etaleHeight E = E.zeroPart.rank := by
  unfold etaleHeight; rfl

@[simp, grind =] theorem rank_oneDimBTSlopeBundle {n h : ℕ} (h1 : 1 ≤ h) (hn : h ≤ n) :
    (oneDimBTSlopeBundle n h).rank = n := by
  rw [oneDimBTSlopeBundle_def, SlopeBundle.rank_add, SlopeBundle.rank_isoclinic,
    SlopeBundle.rank_trivial, rat_inv_nat_den h1, one_mul]; omega

@[simp, grind =] theorem degree_oneDimBTSlopeBundle {n h : ℕ} (h1 : 1 ≤ h) :
    (oneDimBTSlopeBundle n h).degree = 1 := by
  rw [oneDimBTSlopeBundle_def, SlopeBundle.degree_add, SlopeBundle.degree_isoclinic,
    SlopeBundle.degree_trivial, rat_inv_nat_num h1]; simp

@[simp, grind =] theorem posPart_oneDimBTSlopeBundle {n h : ℕ} (h1 : 1 ≤ h) :
    (oneDimBTSlopeBundle n h).posPart = SlopeBundle.isoclinic (1 / (h : ℚ)) 1 := by
  have hne : h ≠ 0 := by omega
  rw [oneDimBTSlopeBundle_def, SlopeBundle.posPart_add, SlopeBundle.posPart_isoclinic,
    SlopeBundle.trivial_def, SlopeBundle.posPart_isoclinic]; simp [hne]

@[simp, grind =] theorem zeroPart_oneDimBTSlopeBundle {n h : ℕ} (h1 : 1 ≤ h) :
    (oneDimBTSlopeBundle n h).zeroPart = SlopeBundle.trivial (n - h) := by
  have hne : h ≠ 0 := by omega
  rw [oneDimBTSlopeBundle_def, SlopeBundle.zeroPart_add, SlopeBundle.zeroPart_isoclinic,
    SlopeBundle.trivial_def, SlopeBundle.zeroPart_isoclinic]; simp [hne]

@[simp, grind =] theorem negPart_oneDimBTSlopeBundle {n h : ℕ} (h1 : 1 ≤ h) :
    (oneDimBTSlopeBundle n h).negPart = 0 := by
  have hnot : ¬ (1 / (h : ℚ)) < 0 := by
    have : (0 : ℚ) < (h : ℚ) := Nat.cast_pos.mpr (by omega)
    exact not_lt.mpr (by positivity)
  rw [oneDimBTSlopeBundle_def, SlopeBundle.negPart_add, SlopeBundle.negPart_isoclinic,
    SlopeBundle.trivial_def, SlopeBundle.negPart_isoclinic,
    ite_eq_right_iff.mpr (fun hc ↦ (hnot hc).elim)]; simp

@[simp, grind =] theorem formalHeight_oneDimBTSlopeBundle {n h : ℕ} (h1 : 1 ≤ h) :
    formalHeight (oneDimBTSlopeBundle n h) = h := by
  rw [formalHeight_def, posPart_oneDimBTSlopeBundle h1, SlopeBundle.rank_isoclinic,
    rat_inv_nat_den h1, one_mul]

@[simp, grind =] theorem etaleHeight_oneDimBTSlopeBundle {n h : ℕ} (h1 : 1 ≤ h) :
    etaleHeight (oneDimBTSlopeBundle n h) = n - h := by
  rw [etaleHeight_def, zeroPart_oneDimBTSlopeBundle h1, SlopeBundle.rank_trivial]

/-- Every `oneDimBTSlopeBundle n h` with $1 \le h \le n$ satisfies `IsOneDimBT n`. -/
theorem isOneDimBT_oneDimBTSlopeBundle {n h : ℕ} (h1 : 1 ≤ h) (hn : h ≤ n) :
    IsOneDimBT n (oneDimBTSlopeBundle n h) := by
  rw [isOneDimBT_iff]
  refine ⟨rank_oneDimBTSlopeBundle h1 hn, degree_oneDimBTSlopeBundle h1, fun lam hlam ↦ ?_⟩
  rw [oneDimBTSlopeBundle_def, SlopeBundle.hnSupport_add, Finset.mem_union] at hlam
  rcases hlam with hpos | hzero
  · rw [SlopeBundle.hnSupport_isoclinic one_ne_zero, Finset.mem_singleton] at hpos; subst hpos
    have hcast : (1 : ℚ) ≤ (h : ℚ) := by exact_mod_cast h1
    exact ⟨by positivity, div_le_one_of_le₀ hcast (by linarith)⟩
  · rw [SlopeBundle.trivial_def] at hzero
    by_cases hm : n - h = 0
    · rw [hm, SlopeBundle.isoclinic_zero, SlopeBundle.hnSupport_zero] at hzero; simp at hzero
    · rw [SlopeBundle.hnSupport_isoclinic hm, Finset.mem_singleton] at hzero
      subst hzero; exact ⟨le_rfl, zero_le_one⟩

/-- Injectivity of `oneDimBTSlopeBundle n` on positive formal heights $h \ge 1$. -/
theorem oneDimBTSlopeBundle_injective {n h₁ h₂ : ℕ} (h1₁ : 1 ≤ h₁) (h1₂ : 1 ≤ h₂)
    (heq : oneDimBTSlopeBundle n h₁ = oneDimBTSlopeBundle n h₂) : h₁ = h₂ := by
  have := congrArg formalHeight heq
  rwa [formalHeight_oneDimBTSlopeBundle h1₁, formalHeight_oneDimBTSlopeBundle h1₂] at this

private lemma exists_unique_pos_slope_of_isOneDimBT {n : ℕ} {E : SlopeBundle}
    (hE : IsOneDimBT n E) :
    ∃ lam₀ ∈ E.hnSupport, lam₀.num = 1 ∧ E.multiplicity lam₀ = 1 ∧
      ∀ lam ∈ E.hnSupport, lam ≠ lam₀ → lam = 0 := by
  rw [isOneDimBT_iff] at hE; rcases hE with ⟨_, hdeg, hsupp⟩
  let f : ℚ → ℤ := fun lam ↦ (E.multiplicity lam : ℤ) * lam.num
  have hnn : ∀ lam ∈ E.hnSupport, 0 ≤ f lam := fun lam hlam ↦
    mul_nonneg (Nat.cast_nonneg _) (Rat.num_nonneg.mpr (hsupp lam hlam).1)
  have hsum : ∑ lam ∈ E.hnSupport, f lam = 1 := by
    simpa [f, SlopeBundle.degree_def, SlopeBundle.hnSupport_def, Finsupp.sum] using hdeg
  have hex : ∃ lam₀ ∈ E.hnSupport, f lam₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hz : ∑ lam ∈ E.hnSupport, f lam = 0 := Finset.sum_eq_zero hall; linarith
  rcases hex with ⟨lam₀, hlam₀, hne₀⟩
  have hpos₀ : 1 ≤ f lam₀ := by have := hnn lam₀ hlam₀; omega
  have hrest_nn : 0 ≤ ∑ lam ∈ E.hnSupport.erase lam₀, f lam :=
    Finset.sum_nonneg fun lam hlam ↦ hnn lam (Finset.mem_of_mem_erase hlam)
  have hsplit : f lam₀ + ∑ lam ∈ E.hnSupport.erase lam₀, f lam = 1 := by
    rw [Finset.add_sum_erase E.hnSupport f hlam₀, hsum]
  have hterm₀ : (E.multiplicity lam₀ : ℤ) * lam₀.num = 1 := by change f lam₀ = 1; omega
  have hrest0 : ∑ lam ∈ E.hnSupport.erase lam₀, f lam = 0 := by omega
  have hm₀_pos : 0 < E.multiplicity lam₀ :=
    Nat.pos_of_ne_zero (SlopeBundle.mem_hnSupport_iff.mp hlam₀)
  have hnum₀_nn : 0 ≤ lam₀.num := Rat.num_nonneg.mpr (hsupp lam₀ hlam₀).1
  have hnum₀ : lam₀.num = 1 := by
    have : (E.multiplicity lam₀ : ℤ) ≥ 1 := by exact_mod_cast hm₀_pos
    nlinarith
  have hm₀ : E.multiplicity lam₀ = 1 := by
    rw [hnum₀, mul_one] at hterm₀; exact_mod_cast hterm₀
  refine ⟨lam₀, hlam₀, hnum₀, hm₀, fun lam hlam hne ↦ ?_⟩
  have hz : f lam = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun x hx ↦
    hnn x (Finset.mem_of_mem_erase hx)).mp hrest0 lam (Finset.mem_erase.mpr ⟨hne, hlam⟩)
  have hm_ne : (E.multiplicity lam : ℤ) ≠ 0 := by
    exact_mod_cast SlopeBundle.mem_hnSupport_iff.mp hlam
  exact Rat.num_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hm_ne)

/-- Dieudonné–Manin slope classification for one-dimensional Barsotti–Tate groups of height $n$:
`IsOneDimBT n E` holds iff `E = oneDimBTSlopeBundle n h` for some formal height $1 \le h \le n$. -/
theorem isOneDimBT_iff_exists_formalHeight {n : ℕ} {E : SlopeBundle} :
    IsOneDimBT n E ↔ ∃ h : ℕ, 1 ≤ h ∧ h ≤ n ∧ E = oneDimBTSlopeBundle n h := by
  constructor
  · intro hE
    rcases exists_unique_pos_slope_of_isOneDimBT hE with ⟨lam₀, _, hnum₀, hm₀, hother⟩
    set h : ℕ := lam₀.den
    have hh1 : 1 ≤ h := Nat.pos_of_ne_zero lam₀.den_nz
    have hlam₀_eq : lam₀ = 1 / (h : ℚ) := rat_eq_inv_den_of_num_eq_one hnum₀
    have hlam₀_nz : lam₀ ≠ 0 := by intro hz; rw [hz, Rat.zero_num] at hnum₀; omega
    have hE_eq : E = SlopeBundle.isoclinic lam₀ 1 + SlopeBundle.trivial (E.multiplicity 0) := by
      apply SlopeBundle.ext; ext lam
      simp only [SlopeBundle.add_multiplicity, SlopeBundle.isoclinic_multiplicity,
        SlopeBundle.trivial_def, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
      by_cases h1 : lam = lam₀
      · subst h1; simp [hm₀, Ne.symm hlam₀_nz]
      · by_cases h0 : lam = 0
        · subst h0; simp [hlam₀_nz]
        · have hm0 : E.multiplicity lam = 0 := by
            by_contra hne; exact h0 (hother lam (SlopeBundle.mem_hnSupport_iff.mpr hne) h1)
          simp [hm0, Ne.symm h1, Ne.symm h0]
    have hrank : h + E.multiplicity 0 = n := by
      have hr := congrArg SlopeBundle.rank hE_eq
      rw [(isOneDimBT_iff.mp hE).1, SlopeBundle.rank_add, SlopeBundle.rank_isoclinic,
        SlopeBundle.rank_trivial, one_mul] at hr; exact hr.symm
    refine ⟨h, hh1, by omega, ?_⟩
    rw [hE_eq, hlam₀_eq, show E.multiplicity 0 = n - h by omega, oneDimBTSlopeBundle_def]
  · rintro ⟨h, h1, hn, rfl⟩; exact isOneDimBT_oneDimBTSlopeBundle h1 hn

/-- Existence and uniqueness of the formal connected height $h \in \{1, \dots, n\}$. -/
theorem existsUnique_formalHeight_of_isOneDimBT {n : ℕ} {E : SlopeBundle} (hE : IsOneDimBT n E) :
    ∃! h : ℕ, 1 ≤ h ∧ h ≤ n ∧ E = oneDimBTSlopeBundle n h := by
  rcases isOneDimBT_iff_exists_formalHeight.mp hE with ⟨h, h1, hn, rfl⟩
  exact ⟨h, ⟨h1, hn, rfl⟩, fun h' ⟨h1', _, heq⟩ ↦
    oneDimBTSlopeBundle_injective h1' h1 heq.symm⟩

/-- Formal connected height plus étale height equals total height $n$. -/
theorem formalHeight_add_etaleHeight_of_isOneDimBT {n : ℕ} {E : SlopeBundle}
    (hE : IsOneDimBT n E) : formalHeight E + etaleHeight E = n := by
  rcases isOneDimBT_iff_exists_formalHeight.mp hE with ⟨h, h1, hn, rfl⟩
  rw [formalHeight_oneDimBTSlopeBundle h1, etaleHeight_oneDimBTSlopeBundle h1]; omega

/-- Connected–étale slope decomposition $E = E^{>0} \oplus E^{=0}$. -/
theorem eq_posPart_add_zeroPart_of_isOneDimBT {n : ℕ} {E : SlopeBundle}
    (hE : IsOneDimBT n E) : E = E.posPart + E.zeroPart := by
  rcases isOneDimBT_iff_exists_formalHeight.mp hE with ⟨h, h1, _, rfl⟩
  rw [posPart_oneDimBTSlopeBundle h1, zeroPart_oneDimBTSlopeBundle h1, oneDimBTSlopeBundle_def]

/-- Among one-dimensional height-$n$ Barsotti–Tate slope bundles, semistability characterizes
the supersingular locus $h = n$. -/
theorem isSemistable_oneDimBTSlopeBundle_iff {n h : ℕ} (h1 : 1 ≤ h) (hn : h ≤ n) :
    (oneDimBTSlopeBundle n h).IsSemistable ↔ h = n := by
  constructor
  · intro hss; by_contra hne
    have hpos : n - h ≠ 0 := by omega
    have hmem1 : (1 / (h : ℚ)) ∈ (oneDimBTSlopeBundle n h).hnSupport := by
      rw [oneDimBTSlopeBundle_def, SlopeBundle.hnSupport_add, Finset.mem_union]
      left; simp [SlopeBundle.hnSupport_isoclinic one_ne_zero]
    have hmem0 : (0 : ℚ) ∈ (oneDimBTSlopeBundle n h).hnSupport := by
      rw [oneDimBTSlopeBundle_def, SlopeBundle.hnSupport_add, Finset.mem_union]
      right; rw [SlopeBundle.trivial_def, SlopeBundle.hnSupport_isoclinic hpos]; simp
    have heq := (SlopeBundle.isSemistable_iff.mp hss).2 _ hmem1 _ hmem0
    have : (0 : ℚ) < (h : ℚ) := Nat.cast_pos.mpr (by omega)
    have hq : (0 : ℚ) < 1 / (h : ℚ) := by positivity
    linarith
  · rintro rfl
    rw [oneDimBTSlopeBundle_def, Nat.sub_self, SlopeBundle.trivial_def,
      SlopeBundle.isoclinic_zero, add_zero]
    exact SlopeBundle.isSemistable_isoclinic_iff.mpr Nat.one_pos

/-- Length and slope sums of the Harder–Narasimhan and Kottwitz–Newton polygons of
`oneDimBTSlopeBundle n h`. -/
theorem hnPolygon_and_newtonPolygon_oneDimBTSlopeBundle {n h : ℕ} (h1 : 1 ≤ h) (hn : h ≤ n) :
    (oneDimBTSlopeBundle n h).hnPolygon.length = n ∧
      (oneDimBTSlopeBundle n h).hnPolygon.slopeMultiset.sum = 1 ∧
      (oneDimBTSlopeBundle n h).newtonPolygon.slopeMultiset.sum = -1 := by
  refine ⟨by rw [SlopeBundle.hnPolygon_length, rank_oneDimBTSlopeBundle h1 hn], ?_, ?_⟩
  · rw [SlopeBundle.sum_slopeMultiset_hnPolygon, degree_oneDimBTSlopeBundle h1]; simp
  · rw [SlopeBundle.sum_slopeMultiset_newtonPolygon, degree_oneDimBTSlopeBundle h1]; simp

end SlopeClassification

/-! ### Section 2: Explicit Dieudonné Module Realization and Brauer Invariant -/

section DieudonneRealization

private lemma cyclic_shift_iterate {W : Type*} [CommRing W] (p : ℕ) (f : W →+* W) {h : ℕ}
    [NeZero h] (T : (Fin h → W) → (Fin h → W))
    (hT : ∀ v i, T v i = if i.1 = 0 then
        (p : W) * f (v ⟨h - 1, Nat.sub_lt (NeZero.pos h) Nat.zero_lt_one⟩)
      else f (v ⟨i.1 - 1, by omega⟩))
    {k : ℕ} (hk : k ≤ h) (v : Fin h → W) (i : Fin h) :
    (T^[k] v) i = if hi : i.1 < k then
        (p : W) * f^[k] (v ⟨i.1 + h - k, by omega⟩)
      else f^[k] (v ⟨i.1 - k, by omega⟩) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', hT]
    by_cases h0 : i.1 = 0
    · simp only [h0, ↓reduceIte, Nat.zero_lt_succ, ↓reduceDIte]
      rw [ih (by omega) ⟨h - 1, Nat.sub_lt (NeZero.pos h) Nat.zero_lt_one⟩]
      have hnot : ¬ (h - 1 < k) := by omega
      simp only [hnot, ↓reduceDIte]; rw [← Function.iterate_succ_apply' (f := f) k]
      rw [show (⟨h - 1 - k, by omega⟩ : Fin h) = ⟨0 + h - (k + 1), by omega⟩ from
        Fin.ext (by dsimp; omega)]
    · simp only [h0, ↓reduceIte]; rw [ih (by omega) ⟨i.1 - 1, by omega⟩]
      by_cases hlt : i.1 < k + 1
      · have hlt' : i.1 - 1 < k := by omega
        simp only [hlt, hlt', ↓reduceDIte, map_mul, map_natCast]
        rw [← Function.iterate_succ_apply' (f := f) k]
        rw [show (⟨i.1 - 1 + h - k, by omega⟩ : Fin h) = ⟨i.1 + h - (k + 1), by omega⟩ from
          Fin.ext (by dsimp; omega)]
      · have hnot : ¬ (i.1 - 1 < k) := by omega
        simp only [hlt, hnot, ↓reduceDIte]; rw [← Function.iterate_succ_apply' (f := f) k]
        rw [show (⟨i.1 - 1 - k, by omega⟩ : Fin h) = ⟨i.1 - (k + 1), by omega⟩ from
          Fin.ext (by dsimp; omega)]

/-- Underlying $W$-module $W^h$ for the pure slope-$1/h$ Dieudonné module of a one-dimensional
formal group $\Sigma_h$ of height $h$. -/
@[ext]
structure FormalHeightDieudonne (W : Type*) (h : ℕ) where
  /-- Coordinate vector in $W^h$. -/
  toFun : Fin h → W

namespace FormalHeightDieudonne
section ModuleStructure
variable {W : Type*} [CommRing W] {h : ℕ}

/-- Pointwise `AddCommGroup` structure on `FormalHeightDieudonne W h`. -/
instance instAddCommGroup : AddCommGroup (FormalHeightDieudonne W h) where
  zero := ⟨0⟩; add x y := ⟨x.toFun + y.toFun⟩; neg x := ⟨-x.toFun⟩
  sub x y := ⟨x.toFun - y.toFun⟩; nsmul n x := ⟨n • x.toFun⟩; zsmul n x := ⟨n • x.toFun⟩
  add_assoc _ _ _ := FormalHeightDieudonne.ext (add_assoc _ _ _)
  zero_add _ := FormalHeightDieudonne.ext (zero_add _)
  add_zero _ := FormalHeightDieudonne.ext (add_zero _)
  add_comm _ _ := FormalHeightDieudonne.ext (add_comm _ _)
  neg_add_cancel _ := FormalHeightDieudonne.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := FormalHeightDieudonne.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := FormalHeightDieudonne.ext (zero_nsmul _)
  nsmul_succ n _ := FormalHeightDieudonne.ext (succ_nsmul _ n)
  zsmul_zero' _ := FormalHeightDieudonne.ext (zero_zsmul _)
  zsmul_succ' n _ := FormalHeightDieudonne.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := FormalHeightDieudonne.ext (SubNegMonoid.zsmul_neg' n _)

/-- Pointwise $W$-module structure on `FormalHeightDieudonne W h`. -/
instance instModule : Module W (FormalHeightDieudonne W h) where
  smul w x := ⟨w • x.toFun⟩
  one_smul _ := FormalHeightDieudonne.ext (one_smul W _)
  mul_smul _ _ _ := FormalHeightDieudonne.ext (mul_smul _ _ _)
  smul_zero _ := FormalHeightDieudonne.ext (smul_zero _)
  smul_add _ _ _ := FormalHeightDieudonne.ext (smul_add _ _ _)
  add_smul _ _ _ := FormalHeightDieudonne.ext (add_smul _ _ _)
  zero_smul _ := FormalHeightDieudonne.ext (zero_smul W _)

@[simp, grind =] theorem zero_toFun (i : Fin h) : (0 : FormalHeightDieudonne W h).toFun i = 0 := by
  rfl
@[simp, grind =] theorem add_toFun (x y : FormalHeightDieudonne W h) (i : Fin h) :
    (x + y).toFun i = x.toFun i + y.toFun i := by rfl
@[simp, grind =] theorem smul_toFun (w : W) (x : FormalHeightDieudonne W h) (i : Fin h) :
    (w • x).toFun i = w * x.toFun i := by rfl
end ModuleStructure

section DieudonneStructure
variable {W : Type*} [CommRing W] (p : ℕ) (e : W ≃+* W) (h : ℕ) [NeZero h]

/-- Explicit semilinear Dieudonné module structure of pure slope $1/h$ on
`FormalHeightDieudonne W h`: $F(x)_0 = p \cdot e(x_{h-1})$, $F(x)_{i+1} = e(x_i)$,
$V(x)_i = p \cdot e^{-1}(x_{i+1})$ for $i < h - 1$, and $V(x)_{h-1} = e^{-1}(x_0)$. -/
instance instDieudonneModule : DieudonneModule p e.toRingHom (FormalHeightDieudonne W h) where
  frob :=
    { toFun := fun x ↦ ⟨fun i ↦
        if i.1 = 0 then (p : W) * e (x.toFun ⟨h - 1, Nat.sub_lt (NeZero.pos h) Nat.zero_lt_one⟩)
        else e (x.toFun ⟨i.1 - 1, by omega⟩)⟩
      map_add' := fun x y ↦ by ext i; simp only [add_toFun]; split_ifs <;> simp [map_add, mul_add]
      map_smul' := fun w x ↦ by
        ext i; simp only [smul_toFun, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
        by_cases h0 : i.1 = 0
        · simp only [h0, ↓reduceIte, map_mul]; ring
        · simp only [h0, ↓reduceIte, map_mul] }
  verschiebung :=
    { toFun := fun x ↦ ⟨fun i ↦
        if hi : i.1 + 1 < h then (p : W) * e.symm (x.toFun ⟨i.1 + 1, hi⟩)
        else e.symm (x.toFun ⟨0, NeZero.pos h⟩)⟩
      map_zero' := by ext i; simp
      map_add' := fun x y ↦ by ext i; simp only [add_toFun]; split_ifs <;> simp [map_add, mul_add] }
  verschiebung_smul w x := by
    ext i
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_toFun, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe]
    by_cases h1 : i.1 + 1 < h
    · simp only [h1, ↓reduceDIte, map_mul, RingEquiv.symm_apply_apply]; ring
    · simp only [h1, ↓reduceDIte, map_mul, RingEquiv.symm_apply_apply]
  frob_verschiebung x := by
    ext i
    simp only [LinearMap.coe_mk, AddHom.coe_mk, AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_toFun]
    by_cases h0 : i.1 = 0
    · have hnot : ¬ (h - 1 + 1 < h) := by omega
      simp only [h0, ↓reduceIte, hnot, ↓reduceDIte, RingEquiv.apply_symm_apply]
      rw [show (⟨0, NeZero.pos h⟩ : Fin h) = i from Fin.ext h0.symm]
    · have hlt : i.1 - 1 + 1 < h := by omega
      simp only [h0, ↓reduceIte, hlt, ↓reduceDIte, map_mul, map_natCast, RingEquiv.apply_symm_apply]
      rw [show (⟨i.1 - 1 + 1, hlt⟩ : Fin h) = i from Fin.ext (by dsimp; omega)]
  verschiebung_frob x := by
    ext i
    simp only [LinearMap.coe_mk, AddHom.coe_mk, AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_toFun]
    by_cases h1 : i.1 + 1 < h
    · simp only [h1, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        RingEquiv.symm_apply_apply]
      rw [show (⟨i.1 + 1 - 1, by omega⟩ : Fin h) = i from Fin.ext (Nat.add_sub_cancel i.1 1)]
    · simp only [h1, ↓reduceDIte, ↓reduceIte, map_mul, map_natCast, RingEquiv.symm_apply_apply]
      rw [show (⟨h - 1, Nat.sub_lt (NeZero.pos h) Nat.zero_lt_one⟩ : Fin h) = i from
        Fin.ext (by dsimp; omega)]

@[simp, grind =] theorem frob_toFun (x : FormalHeightDieudonne W h) (i : Fin h) :
    (DieudonneModule.frob p (σ := e.toRingHom) x).toFun i =
      if i.1 = 0 then (p : W) * e (x.toFun ⟨h - 1, Nat.sub_lt (NeZero.pos h) Nat.zero_lt_one⟩)
      else e (x.toFun ⟨i.1 - 1, by omega⟩) := by rfl

@[grind =] theorem verschiebung_toFun (x : FormalHeightDieudonne W h) (i : Fin h) :
    (DieudonneModule.verschiebung p e.toRingHom x).toFun i =
      if hi : i.1 + 1 < h then (p : W) * e.symm (x.toFun ⟨i.1 + 1, hi⟩)
      else e.symm (x.toFun ⟨0, NeZero.pos h⟩) := by rfl

/-- Coordinate formula for the $k$-th iterate of Frobenius on `FormalHeightDieudonne W h` for
$k \le h$. -/
theorem frob_iterate_toFun {k : ℕ} (hk : k ≤ h) (x : FormalHeightDieudonne W h) (i : Fin h) :
    ((DieudonneModule.frob p (σ := e.toRingHom))^[k] x).toFun i =
      if hi : i.1 < k then (p : W) * e^[k] (x.toFun ⟨i.1 + h - k, by omega⟩)
      else e^[k] (x.toFun ⟨i.1 - k, by omega⟩) := by
  let T : (Fin h → W) → (Fin h → W) := fun v ↦
    (DieudonneModule.frob p (σ := e.toRingHom) (⟨v⟩ : FormalHeightDieudonne W h)).toFun
  have hcomm : ∀ n (y : FormalHeightDieudonne W h),
      ((DieudonneModule.frob p (σ := e.toRingHom))^[n] y).toFun = T^[n] y.toFun := by
    intro n y; induction n with
    | zero => rfl
    | succ n ihn => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ihn]
  rw [hcomm k x]
  exact cyclic_shift_iterate p e.toRingHom T (fun _ _ ↦ rfl) hk x.toFun i

/-- Pure slope-$1/h$ identity: $\mathcal{F}^h(x)_i = p \cdot e^h(x_i)$ on every coordinate. -/
theorem frob_iterate_height_toFun (x : FormalHeightDieudonne W h) (i : Fin h) :
    ((DieudonneModule.frob p (σ := e.toRingHom))^[h] x).toFun i =
      (p : W) * e^[h] (x.toFun i) := by
  rw [frob_iterate_toFun p e h le_rfl x i]; simp only [i.isLt, ↓reduceDIte]
  rw [show (⟨i.1 + h - h, by omega⟩ : Fin h) = i from Fin.ext (by dsimp; omega)]

/-- When $e^h = \mathrm{id}$, the $h$-th iterate of Frobenius acts as scalar multiplication by
$p$. -/
theorem frob_iterate_height_eq_smul (he : ∀ w : W, e^[h] w = w)
    (x : FormalHeightDieudonne W h) :
    (DieudonneModule.frob p (σ := e.toRingHom))^[h] x = (p : W) • x := by
  ext i; rw [frob_iterate_height_toFun, he, smul_toFun]

/-- Semilinear skew commutation $\mathcal{F}(\alpha \cdot x) = e(\alpha) \cdot \mathcal{F}(x)$. -/
theorem frob_smul_apply (α : W) (x : FormalHeightDieudonne W h) :
    DieudonneModule.frob p (σ := e.toRingHom) (α • x) =
      e α • DieudonneModule.frob p (σ := e.toRingHom) x :=
  map_smulₛₗ (DieudonneModule.frob p (σ := e.toRingHom)) α x

end DieudonneStructure
end FormalHeightDieudonne

/-- Underlying $W$-module $W^m$ for the étale (slope-$0$) Dieudonné module of height $m$. -/
@[ext]
structure EtaleHeightDieudonne (W : Type*) (m : ℕ) where
  /-- Coordinate vector in $W^m$. -/
  toFun : Fin m → W

namespace EtaleHeightDieudonne
section ModuleStructure
variable {W : Type*} [CommRing W] {m : ℕ}

/-- Pointwise `AddCommGroup` structure on `EtaleHeightDieudonne W m`. -/
instance instAddCommGroup : AddCommGroup (EtaleHeightDieudonne W m) where
  zero := ⟨0⟩; add x y := ⟨x.toFun + y.toFun⟩; neg x := ⟨-x.toFun⟩
  sub x y := ⟨x.toFun - y.toFun⟩; nsmul n x := ⟨n • x.toFun⟩; zsmul n x := ⟨n • x.toFun⟩
  add_assoc _ _ _ := EtaleHeightDieudonne.ext (add_assoc _ _ _)
  zero_add _ := EtaleHeightDieudonne.ext (zero_add _)
  add_zero _ := EtaleHeightDieudonne.ext (add_zero _)
  add_comm _ _ := EtaleHeightDieudonne.ext (add_comm _ _)
  neg_add_cancel _ := EtaleHeightDieudonne.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := EtaleHeightDieudonne.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := EtaleHeightDieudonne.ext (zero_nsmul _)
  nsmul_succ n _ := EtaleHeightDieudonne.ext (succ_nsmul _ n)
  zsmul_zero' _ := EtaleHeightDieudonne.ext (zero_zsmul _)
  zsmul_succ' n _ := EtaleHeightDieudonne.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := EtaleHeightDieudonne.ext (SubNegMonoid.zsmul_neg' n _)

/-- Pointwise $W$-module structure on `EtaleHeightDieudonne W m`. -/
instance instModule : Module W (EtaleHeightDieudonne W m) where
  smul w x := ⟨w • x.toFun⟩
  one_smul _ := EtaleHeightDieudonne.ext (one_smul W _)
  mul_smul _ _ _ := EtaleHeightDieudonne.ext (mul_smul _ _ _)
  smul_zero _ := EtaleHeightDieudonne.ext (smul_zero _)
  smul_add _ _ _ := EtaleHeightDieudonne.ext (smul_add _ _ _)
  add_smul _ _ _ := EtaleHeightDieudonne.ext (add_smul _ _ _)
  zero_smul _ := EtaleHeightDieudonne.ext (zero_smul W _)

@[simp, grind =] theorem zero_toFun (i : Fin m) : (0 : EtaleHeightDieudonne W m).toFun i = 0 := by
  rfl
@[simp, grind =] theorem add_toFun (x y : EtaleHeightDieudonne W m) (i : Fin m) :
    (x + y).toFun i = x.toFun i + y.toFun i := by rfl
@[simp, grind =] theorem smul_toFun (w : W) (x : EtaleHeightDieudonne W m) (i : Fin m) :
    (w • x).toFun i = w * x.toFun i := by rfl
end ModuleStructure

section DieudonneStructure
variable {W : Type*} [CommRing W] (p : ℕ) (e : W ≃+* W) (m : ℕ)

/-- Explicit pure slope-$0$ (étale) Dieudonné module structure on `EtaleHeightDieudonne W m`:
$F(x)_i = e(x_i)$ and $V(x)_i = p \cdot e^{-1}(x_i)$. -/
instance instDieudonneModule : DieudonneModule p e.toRingHom (EtaleHeightDieudonne W m) where
  frob :=
    { toFun := fun x ↦ ⟨fun i ↦ e (x.toFun i)⟩
      map_add' := fun x y ↦ by ext i; simp [map_add]
      map_smul' := fun w x ↦ by ext i; simp [map_mul] }
  verschiebung :=
    { toFun := fun x ↦ ⟨fun i ↦ (p : W) * e.symm (x.toFun i)⟩
      map_zero' := by ext i; simp
      map_add' := fun x y ↦ by ext i; simp [map_add, mul_add] }
  verschiebung_smul w x := by
    ext i
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_toFun, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, map_mul, RingEquiv.symm_apply_apply]; ring
  frob_verschiebung x := by
    ext i
    simp only [LinearMap.coe_mk, AddHom.coe_mk, AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_toFun,
      map_mul, map_natCast, RingEquiv.apply_symm_apply]
  verschiebung_frob x := by
    ext i
    simp only [LinearMap.coe_mk, AddHom.coe_mk, AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_toFun,
      RingEquiv.symm_apply_apply]

@[simp, grind =] theorem frob_toFun (x : EtaleHeightDieudonne W m) (i : Fin m) :
    (DieudonneModule.frob p (σ := e.toRingHom) x).toFun i = e (x.toFun i) := by rfl

@[grind =] theorem verschiebung_toFun (x : EtaleHeightDieudonne W m) (i : Fin m) :
    (DieudonneModule.verschiebung p e.toRingHom x).toFun i = (p : W) * e.symm (x.toFun i) := by
  rfl

/-- Pure slope-$0$ identity: $\mathcal{F}^k(x)_i = e^k(x_i)$ on `EtaleHeightDieudonne W m`. -/
theorem frob_iterate_toFun (k : ℕ) (x : EtaleHeightDieudonne W m) (i : Fin m) :
    ((DieudonneModule.frob p (σ := e.toRingHom))^[k] x).toFun i = e^[k] (x.toFun i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', frob_toFun, ih, ← Function.iterate_succ_apply' (f := e) k]

end DieudonneStructure
end EtaleHeightDieudonne

/-- Dieudonné module of a one-dimensional height-$n$ Barsotti–Tate group of formal height $h$
and étale height $n - h$, carrying `DieudonneModule.instProd`. -/
abbrev OneDimBTDieudonne (W : Type*) (n h : ℕ) : Type _ :=
  FormalHeightDieudonne W h × EtaleHeightDieudonne W (n - h)

section UniformizerAndDivisionAlgebra

variable {W : Type*} [CommRing W] (p : ℕ) (e : W ≃+* W) (h : ℕ) [NeZero h]

/-- Cyclic shift uniformizer $\Pi \in \mathrm{End}_{\mathrm{Dieud}}(\Sigma_h)$ on
`FormalHeightDieudonne W h`: $\Pi(x)_0 = p \cdot x_{h-1}$ and $\Pi(x)_{i+1} = x_i$. -/
def formalDieudonneUniformizer :
    DieudonneHom p e.toRingHom (FormalHeightDieudonne W h) (FormalHeightDieudonne W h) where
  toLinearMap :=
    { toFun := fun x ↦ ⟨fun i ↦
        if i.1 = 0 then (p : W) * x.toFun ⟨h - 1, Nat.sub_lt (NeZero.pos h) Nat.zero_lt_one⟩
        else x.toFun ⟨i.1 - 1, by omega⟩⟩
      map_add' := fun x y ↦ by
        ext i; simp only [FormalHeightDieudonne.add_toFun]; split_ifs <;> simp [mul_add]
      map_smul' := fun w x ↦ by
        ext i; simp only [FormalHeightDieudonne.smul_toFun, RingHom.id_apply]; split_ifs <;> ring }
  map_frob' x := by
    ext i; simp only [FormalHeightDieudonne.frob_toFun, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hh1 : h = 1
    · have hi0 : i.1 = 0 := by omega
      have hm0 : h - 1 = 0 := by omega
      simp only [hi0, hm0, ↓reduceIte, map_mul, map_natCast]
    · by_cases h0 : i.1 = 0
      · have hm0 : ¬ (h - 1 = 0) := by omega
        simp only [h0, hm0, ↓reduceIte]
      · by_cases h1 : i.1 - 1 = 0
        · simp only [h0, h1, ↓reduceIte, map_mul, map_natCast]
        · simp only [h0, h1, ↓reduceIte]
  map_verschiebung' x := by
    ext i; simp only [FormalHeightDieudonne.verschiebung_toFun, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hh1 : h = 1
    · have hi0 : i.1 = 0 := by omega
      have hnot0 : ¬ (0 + 1 < h) := by omega
      have hnot' : ¬ (h - 1 + 1 < h) := by omega
      simp only [hi0, hnot0, hnot', ↓reduceIte, ↓reduceDIte, map_mul, map_natCast]
      rw [show (⟨h - 1, Nat.sub_lt (NeZero.pos h) Nat.zero_lt_one⟩ : Fin h) = ⟨0, NeZero.pos h⟩
        from Fin.ext (by dsimp; omega)]
    · by_cases h0 : i.1 = 0
      · have hlt0 : 0 + 1 < h := by omega
        have hnot : ¬ (h - 1 + 1 < h) := by omega
        simp only [h0, hlt0, hnot, ↓reduceIte, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero,
          and_false]
      · by_cases hlt : i.1 + 1 < h
        · have hlt' : i.1 - 1 + 1 < h := by omega
          simp only [h0, hlt, hlt', ↓reduceIte, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero,
            and_false]
          rw [show (⟨i.1 - 1 + 1, hlt'⟩ : Fin h) = ⟨i.1 + 1 - 1, by omega⟩ from
            Fin.ext (by dsimp; omega)]
        · have hlt' : i.1 - 1 + 1 < h := by omega
          simp only [h0, hlt, hlt', ↓reduceIte, ↓reduceDIte, map_mul, map_natCast]
          rw [show (⟨i.1 - 1 + 1, hlt'⟩ : Fin h) =
              ⟨h - 1, Nat.sub_lt (NeZero.pos h) Nat.zero_lt_one⟩ from Fin.ext (by dsimp; omega)]

@[simp, grind =] theorem formalDieudonneUniformizer_toFun (x : FormalHeightDieudonne W h)
    (i : Fin h) :
    (formalDieudonneUniformizer p e h x).toFun i =
      if i.1 = 0 then (p : W) * x.toFun ⟨h - 1, Nat.sub_lt (NeZero.pos h) Nat.zero_lt_one⟩
      else x.toFun ⟨i.1 - 1, by omega⟩ := by unfold formalDieudonneUniformizer; rfl

/-- Coordinate formula for the $k$-th power of $\Pi$ for $k \le h$. -/
theorem formalDieudonneUniformizer_pow_toFun {k : ℕ} (hk : k ≤ h)
    (x : FormalHeightDieudonne W h) (i : Fin h) :
    ((formalDieudonneUniformizer p e h ^ k) x).toFun i =
      if hi : i.1 < k then (p : W) * x.toFun ⟨i.1 + h - k, by omega⟩
      else x.toFun ⟨i.1 - k, by omega⟩ := by
  let T : (Fin h → W) → (Fin h → W) := fun v ↦ (formalDieudonneUniformizer p e h ⟨v⟩).toFun
  have hcomm : ∀ n (y : FormalHeightDieudonne W h),
      ((formalDieudonneUniformizer p e h ^ n) y).toFun = T^[n] y.toFun := by
    intro n y; induction n with
    | zero => rw [pow_zero, DieudonneHom.one_apply]; rfl
    | succ n ihn => rw [pow_succ', DieudonneHom.mul_apply, Function.iterate_succ_apply', ← ihn]
  rw [hcomm k x]
  simpa using cyclic_shift_iterate p (RingHom.id W) T (fun _ _ ↦ rfl) hk x.toFun i

/-- Uniformizer power relation $\Pi^h = p$ in $\mathrm{End}_{\mathrm{Dieud}}(\Sigma_h)$. -/
theorem formalDieudonneUniformizer_pow_height :
    formalDieudonneUniformizer p e h ^ h =
      (p : DieudonneHom p e.toRingHom (FormalHeightDieudonne W h) (FormalHeightDieudonne W h)) := by
  ext x i
  rw [formalDieudonneUniformizer_pow_toFun p e h le_rfl x i]; simp only [i.isLt, ↓reduceDIte]
  have hcast : ∀ n : ℕ, ((n : DieudonneHom p e.toRingHom (FormalHeightDieudonne W h)
      (FormalHeightDieudonne W h)) x).toFun i = (n : W) * x.toFun i := by
    intro n; induction n with
    | zero => rw [Nat.cast_zero, DieudonneHom.zero_apply, FormalHeightDieudonne.zero_toFun,
        Nat.cast_zero, zero_mul]
    | succ n ihn =>
      rw [Nat.cast_succ, DieudonneHom.add_apply, FormalHeightDieudonne.add_toFun, ihn,
        DieudonneHom.one_apply, Nat.cast_succ, add_mul, one_mul]
  rw [hcast p, show (⟨i.1 + h - h, by omega⟩ : Fin h) = i from Fin.ext (by dsimp; omega)]

/-- Pointwise form of $\Pi^h = p$: evaluating $\Pi^h$ at $x$ yields $p \cdot x$. -/
theorem formalDieudonneUniformizer_pow_height_apply (x : FormalHeightDieudonne W h) :
    (formalDieudonneUniformizer p e h ^ h) x = (p : W) • x := by
  ext i
  rw [formalDieudonneUniformizer_pow_toFun p e h le_rfl x i]
  simp only [i.isLt, ↓reduceDIte, FormalHeightDieudonne.smul_toFun]
  rw [show (⟨i.1 + h - h, by omega⟩ : Fin h) = i from Fin.ext (by dsimp; omega)]

/-- Embedding of an $e^h$-fixed scalar $\alpha \in W$ ($e^h(\alpha) = \alpha$, modeling the
unramified Witt ring $W(\mathbb{F}_{p^h})$) as the diagonal Dieudonné endomorphism
$\iota(\alpha)(x)_i = e^i(\alpha) \cdot x_i$ on `FormalHeightDieudonne W h`. -/
def formalDieudonneUnramifiedScalar (α : W) (hα : e^[h] α = α) :
    DieudonneHom p e.toRingHom (FormalHeightDieudonne W h) (FormalHeightDieudonne W h) where
  toLinearMap :=
    { toFun := fun x ↦ ⟨fun i ↦ e^[i.1] α * x.toFun i⟩
      map_add' := fun x y ↦ by ext i; simp [mul_add]
      map_smul' := fun w x ↦ by ext i; simp; ring }
  map_frob' x := by
    ext i; simp only [FormalHeightDieudonne.frob_toFun, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h0 : i.1 = 0
    · simp only [h0, ↓reduceIte, map_mul, Function.iterate_zero, id_eq]
      have hh : (h - 1).succ = h := by have := NeZero.pos h; omega
      have hstep : e (e^[h - 1] α) = α := by
        rw [← Function.iterate_succ_apply' (f := e) (h - 1), hh, hα]
      rw [hstep]; ring
    · simp only [h0, ↓reduceIte, map_mul]
      have hi : (i.1 - 1).succ = i.1 := by omega
      rw [← Function.iterate_succ_apply' (f := e) (i.1 - 1), hi]
  map_verschiebung' x := by
    ext i; simp only [FormalHeightDieudonne.verschiebung_toFun, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hlt : i.1 + 1 < h
    · simp only [hlt, ↓reduceDIte, map_mul]
      rw [Function.iterate_succ_apply' (f := e) i.1, RingEquiv.symm_apply_apply]; ring
    · simp only [hlt, ↓reduceDIte, map_mul, Function.iterate_zero, id_eq]
      have hi : i.1 = h - 1 := by omega
      have hh : (h - 1).succ = h := by have := NeZero.pos h; omega
      have hstep : e.symm α = e^[h - 1] α := by
        apply e.injective
        rw [RingEquiv.apply_symm_apply, ← Function.iterate_succ_apply' (f := e) (h - 1), hh, hα]
      rw [hi, hstep]

@[simp, grind =] theorem formalDieudonneUnramifiedScalar_toFun (α : W) (hα : e^[h] α = α)
    (x : FormalHeightDieudonne W h) (i : Fin h) :
    (formalDieudonneUnramifiedScalar p e h α hα x).toFun i = e^[i.1] α * x.toFun i := by
  unfold formalDieudonneUnramifiedScalar; rfl

/-- Division-algebra skew commutation $\iota(\alpha) \cdot \Pi = \Pi \cdot \iota(e(\alpha))$ in
$\mathrm{End}_{\mathrm{Dieud}}(\Sigma_h)$ for $e^h$-fixed $\alpha \in W$. -/
theorem unramifiedScalar_mul_formalDieudonneUniformizer (α : W) (hα : e^[h] α = α)
    (heα : e^[h] (e α) = e α := by rw [← Function.iterate_succ_apply (f := e) h,
      Function.iterate_succ_apply' (f := e) h, hα]) :
    formalDieudonneUnramifiedScalar p e h α hα * formalDieudonneUniformizer p e h =
      formalDieudonneUniformizer p e h * formalDieudonneUnramifiedScalar p e h (e α) heα := by
  ext x i
  simp only [DieudonneHom.mul_apply, formalDieudonneUnramifiedScalar_toFun,
    formalDieudonneUniformizer_toFun]
  by_cases h0 : i.1 = 0
  · simp only [h0, ↓reduceIte, Function.iterate_zero, id_eq]
    have hh : (h - 1).succ = h := by have := NeZero.pos h; omega
    have hstep : e^[h - 1] (e α) = α := by
      rw [← Function.iterate_succ_apply (f := e) (h - 1), hh, hα]
    rw [hstep]; ring
  · simp only [h0, ↓reduceIte]
    have hi : (i.1 - 1).succ = i.1 := by omega
    rw [← Function.iterate_succ_apply (f := e) (i.1 - 1), hi]

/-- Equivalent skew commutation $\Pi \cdot \iota(\alpha) = \iota(e^{-1}(\alpha)) \cdot \Pi$ in
$\mathrm{End}_{\mathrm{Dieud}}(\Sigma_h)$ for $e^h$-fixed $\alpha \in W$. -/
theorem formalDieudonneUniformizer_mul_unramifiedScalar (α : W) (hα : e^[h] α = α)
    (hsα : e^[h] (e.symm α) = e.symm α := by
      apply e.injective
      rw [RingEquiv.apply_symm_apply, ← Function.iterate_succ_apply' (f := e) h,
        Function.iterate_succ_apply (f := e) h, RingEquiv.apply_symm_apply, hα]) :
    formalDieudonneUniformizer p e h * formalDieudonneUnramifiedScalar p e h α hα =
      formalDieudonneUnramifiedScalar p e h (e.symm α) hsα * formalDieudonneUniformizer p e h := by
  have h := unramifiedScalar_mul_formalDieudonneUniformizer p e h (e.symm α) hsα
    (by simpa [RingEquiv.apply_symm_apply] using hα)
  simpa [RingEquiv.apply_symm_apply] using h.symm

end UniformizerAndDivisionAlgebra

section BrauerInvariant

/-- Hasse–Brauer invariant $[1/h] \in \mathbb{Q}/\mathbb{Z}$ of the central division algebra
$D_{w, h} = \mathrm{End}^0(\Sigma_h)$ attached to a one-dimensional formal group of height $h$. -/
def formalDivisionBrauerInv (h : ℕ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) :=
  QuotientAddGroup.mk (1 / (h : ℚ))

/-- Definitional unfolding of `formalDivisionBrauerInv`. -/
theorem formalDivisionBrauerInv_def (h : ℕ) :
    formalDivisionBrauerInv h =
      (QuotientAddGroup.mk (1 / (h : ℚ)) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) := by
  unfold formalDivisionBrauerInv; rfl

@[simp, grind =] theorem formalDivisionBrauerInv_one : formalDivisionBrauerInv 1 = 0 := by
  rw [formalDivisionBrauerInv_def]; simp only [Nat.cast_one, div_one]
  exact (QuotientAddGroup.eq_zero_iff (1 : ℚ)).mpr (AddSubgroup.mem_zmultiples 1)

/-- The Brauer invariant $[1/h] \in \mathbb{Q}/\mathbb{Z}$ has exact additive order $h$ for every
$h \ge 1$. -/
theorem addOrderOf_formalDivisionBrauerInv {h : ℕ} (h1 : 1 ≤ h) :
    addOrderOf (formalDivisionBrauerInv h) = h := by
  rw [addOrderOf_eq_iff (by omega : 0 < h)]
  constructor
  · rw [formalDivisionBrauerInv_def, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    have hh : (h : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_one_div_cancel hh]
    exact (QuotientAddGroup.eq_zero_iff (1 : ℚ)).mpr (AddSubgroup.mem_zmultiples 1)
  · intro m hm hmpos hzero
    rw [formalDivisionBrauerInv_def, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul,
      QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hzero
    rcases hzero with ⟨k, hk⟩; rw [zsmul_eq_mul, mul_one] at hk
    have hpos : (0 : ℚ) < (h : ℚ) := Nat.cast_pos.mpr (by omega)
    have h1q : (0 : ℚ) < (m : ℚ) * (1 / (h : ℚ)) := by
      have : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hmpos; positivity
    have h2q : (m : ℚ) * (1 / (h : ℚ)) < 1 := by
      have hm_lt : (m : ℚ) < (h : ℚ) := by exact_mod_cast hm
      rw [mul_one_div]; exact (div_lt_one hpos).mpr hm_lt
    rw [← hk] at h1q h2q
    have hk0 : (0 : ℤ) < k := by exact_mod_cast h1q
    have hk1 : k < 1 := by exact_mod_cast h2q
    omega

/-- The Brauer invariant of $D_{w, h}$ is nonzero for every $h \ge 2$. -/
theorem formalDivisionBrauerInv_ne_zero {h : ℕ} (h2 : 2 ≤ h) : formalDivisionBrauerInv h ≠ 0 := by
  intro hz; have hord := addOrderOf_formalDivisionBrauerInv (by omega : 1 ≤ h)
  rw [hz, addOrderOf_zero] at hord; omega

/-- Distinct formal heights $h_1, h_2 \ge 1$ yield distinct Brauer invariants in
$\mathbb{Q}/\mathbb{Z}$. -/
theorem formalDivisionBrauerInv_injective {h₁ h₂ : ℕ} (h1 : 1 ≤ h₁) (h2 : 1 ≤ h₂)
    (heq : formalDivisionBrauerInv h₁ = formalDivisionBrauerInv h₂) : h₁ = h₂ := by
  have h := congrArg addOrderOf heq
  rwa [addOrderOf_formalDivisionBrauerInv h1, addOrderOf_formalDivisionBrauerInv h2] at h

end BrauerInvariant
end DieudonneRealization

/-! ### Section 3: Newton-Polygon Specialization Order, Igusa Strata, and Parabolics -/

section NewtonPolygonAndStrata

/-- Piecewise-linear Newton polygon of a one-dimensional height-$n$ Barsotti–Tate group of formal
height $h$: flat at $0$ on $[0, n - h]$ and slope $1/h$ on $[n - h, n]$. -/
def oneDimBTNewtonPolygon (n h : ℕ) (x : ℚ) : ℚ :=
  if x ≤ ((n - h : ℕ) : ℚ) then 0 else (x - ((n - h : ℕ) : ℚ)) / (h : ℚ)

/-- Definitional unfolding of `oneDimBTNewtonPolygon`. -/
theorem oneDimBTNewtonPolygon_def (n h : ℕ) :
    oneDimBTNewtonPolygon n h = fun x ↦
      if x ≤ ((n - h : ℕ) : ℚ) then 0 else (x - ((n - h : ℕ) : ℚ)) / (h : ℚ) := by
  unfold oneDimBTNewtonPolygon; rfl

@[simp, grind =] theorem oneDimBTNewtonPolygon_apply (n h : ℕ) (x : ℚ) :
    oneDimBTNewtonPolygon n h x =
      if x ≤ ((n - h : ℕ) : ℚ) then 0 else (x - ((n - h : ℕ) : ℚ)) / (h : ℚ) := by
  unfold oneDimBTNewtonPolygon; rfl

/-- Convex-envelope form: `oneDimBTNewtonPolygon n h x = max 0 ((x - (n - h)) / h)` for
$1 \le h$. -/
theorem oneDimBTNewtonPolygon_eq_max {n h : ℕ} (h1 : 1 ≤ h) (x : ℚ) :
    oneDimBTNewtonPolygon n h x = max 0 ((x - ((n - h : ℕ) : ℚ)) / (h : ℚ)) := by
  have hh : (0 : ℚ) < (h : ℚ) := Nat.cast_pos.mpr (by omega)
  rw [oneDimBTNewtonPolygon_apply]
  split_ifs with hx
  · exact (max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le)).symm
  · push Not at hx; exact (max_eq_right (div_nonneg (by linarith) hh.le)).symm

private lemma newtonPolygon_branch_eq {n h : ℕ} (h1 : 1 ≤ h) (hn : h ≤ n) (x : ℚ) :
    (x - ((n - h : ℕ) : ℚ)) / (h : ℚ) = 1 - ((n : ℚ) - x) / (h : ℚ) := by
  have hh : (h : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_sub hn]; field_simp [hh]; ring

@[grind =] theorem oneDimBTNewtonPolygon_zero (n h : ℕ) :
    oneDimBTNewtonPolygon n h 0 = 0 := by
  rw [oneDimBTNewtonPolygon_apply]; exact ite_eq_left_iff.mpr fun hc ↦ (hc (Nat.cast_nonneg _)).elim

@[grind =] theorem oneDimBTNewtonPolygon_etaleHeight (n h : ℕ) :
    oneDimBTNewtonPolygon n h ((n - h : ℕ) : ℚ) = 0 := by
  rw [oneDimBTNewtonPolygon_apply]; exact ite_eq_left_iff.mpr fun hc ↦ (hc le_rfl).elim

@[grind =] theorem oneDimBTNewtonPolygon_height {n h : ℕ} (h1 : 1 ≤ h) (hn : h ≤ n) :
    oneDimBTNewtonPolygon n h (n : ℚ) = 1 := by
  rw [oneDimBTNewtonPolygon_eq_max h1, newtonPolygon_branch_eq h1 hn]; simp

theorem oneDimBTNewtonPolygon_nonneg (n h : ℕ) (x : ℚ) : 0 ≤ oneDimBTNewtonPolygon n h x := by
  rw [oneDimBTNewtonPolygon_apply]; split_ifs with hx
  · exact le_rfl
  · push Not at hx; exact div_nonneg (by linarith) (Nat.cast_nonneg h)

theorem oneDimBTNewtonPolygon_le_one {n h : ℕ} (h1 : 1 ≤ h) (hn : h ≤ n) {x : ℚ}
    (hx : x ≤ (n : ℚ)) : oneDimBTNewtonPolygon n h x ≤ 1 := by
  rw [oneDimBTNewtonPolygon_eq_max h1, newtonPolygon_branch_eq h1 hn]
  apply max_le zero_le_one
  have : 0 ≤ ((n : ℚ) - x) / (h : ℚ) := div_nonneg (by linarith) (Nat.cast_nonneg h); linarith

/-- Monotonicity of `oneDimBTNewtonPolygon n h`. -/
theorem oneDimBTNewtonPolygon_monotone {n h : ℕ} (h1 : 1 ≤ h) :
    Monotone (oneDimBTNewtonPolygon n h) := fun x y hxy ↦ by
  rw [oneDimBTNewtonPolygon_eq_max h1, oneDimBTNewtonPolygon_eq_max h1]
  exact max_le_max le_rfl (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg h))

/-- Convexity of `oneDimBTNewtonPolygon n h`. -/
theorem oneDimBTNewtonPolygon_convex {n h : ℕ} (h1 : 1 ≤ h) {t x y : ℚ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    oneDimBTNewtonPolygon n h ((1 - t) * x + t * y) ≤
      (1 - t) * oneDimBTNewtonPolygon n h x + t * oneDimBTNewtonPolygon n h y := by
  rw [oneDimBTNewtonPolygon_eq_max h1]
  have _h1t : 0 ≤ 1 - t := by linarith
  have hfx := oneDimBTNewtonPolygon_nonneg n h x
  have hfy := oneDimBTNewtonPolygon_nonneg n h y
  apply max_le (by positivity)
  have hlin : (((1 - t) * x + t * y) - ((n - h : ℕ) : ℚ)) / (h : ℚ) =
      (1 - t) * ((x - ((n - h : ℕ) : ℚ)) / (h : ℚ)) +
      t * ((y - ((n - h : ℕ) : ℚ)) / (h : ℚ)) := by ring
  rw [hlin]
  have hbx : (x - ((n - h : ℕ) : ℚ)) / (h : ℚ) ≤ oneDimBTNewtonPolygon n h x := by
    rw [oneDimBTNewtonPolygon_eq_max h1]; exact le_max_right _ _
  have hby : (y - ((n - h : ℕ) : ℚ)) / (h : ℚ) ≤ oneDimBTNewtonPolygon n h y := by
    rw [oneDimBTNewtonPolygon_eq_max h1]; exact le_max_right _ _
  nlinarith

/-- Exact Newton-polygon closure order theorem: for formal heights $1 \le h_1, h_2 \le n$,
the Newton polygon for $h_2$ lies everywhere below that for $h_1$ on $[0, n]$ iff $h_2 \le h_1$. -/
theorem oneDimBTNewtonPolygon_le_iff {n h₁ h₂ : ℕ} (h1₁ : 1 ≤ h₁) (hn₁ : h₁ ≤ n)
    (h1₂ : 1 ≤ h₂) (hn₂ : h₂ ≤ n) :
    (∀ x : ℚ, 0 ≤ x → x ≤ (n : ℚ) →
      oneDimBTNewtonPolygon n h₂ x ≤ oneDimBTNewtonPolygon n h₁ x) ↔ h₂ ≤ h₁ := by
  constructor
  · intro hle; by_contra hlt; push Not at hlt
    have hx0_le : ((n - h₁ : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast Nat.sub_le n h₁
    have hbound := hle ((n - h₁ : ℕ) : ℚ) (Nat.cast_nonneg _) hx0_le
    rw [oneDimBTNewtonPolygon_etaleHeight] at hbound
    have hstrict : ((n - h₂ : ℕ) : ℚ) < ((n - h₁ : ℕ) : ℚ) := by
      exact_mod_cast (by omega : n - h₂ < n - h₁)
    rw [oneDimBTNewtonPolygon_apply,
      ite_eq_right_iff.mpr (fun hc ↦ (not_le.mpr hstrict hc).elim)] at hbound
    have hh2_pos : (0 : ℚ) < (h₂ : ℚ) := Nat.cast_pos.mpr (by omega)
    have hpos : 0 < (((n - h₁ : ℕ) : ℚ) - ((n - h₂ : ℕ) : ℚ)) / (h₂ : ℚ) :=
      div_pos (by linarith) hh2_pos
    linarith
  · intro hle x _ hxn
    rw [oneDimBTNewtonPolygon_eq_max h1₂, oneDimBTNewtonPolygon_eq_max h1₁,
      newtonPolygon_branch_eq h1₂ hn₂, newtonPolygon_branch_eq h1₁ hn₁]
    apply max_le_max le_rfl
    have hh2_pos : (0 : ℚ) < (h₂ : ℚ) := Nat.cast_pos.mpr (by omega)
    have hh_le : (h₂ : ℚ) ≤ (h₁ : ℚ) := by exact_mod_cast hle
    have hdiv : ((n : ℚ) - x) / (h₁ : ℚ) ≤ ((n : ℚ) - x) / (h₂ : ℚ) :=
      div_le_div_of_nonneg_left (by linarith) hh2_pos hh_le
    linarith

/-- Finite index set $\{1, \dots, n\}$ of Newton-polygon / Igusa strata in height $n$. -/
def stratumIndices (n : ℕ) : Finset ℕ := Finset.Icc 1 n
/-- Definitional unfolding of `stratumIndices`. -/
theorem stratumIndices_def (n : ℕ) : stratumIndices n = Finset.Icc 1 n := by
  unfold stratumIndices; rfl
@[simp, grind =] theorem mem_stratumIndices_iff {n h : ℕ} :
    h ∈ stratumIndices n ↔ 1 ≤ h ∧ h ≤ n := by rw [stratumIndices_def, Finset.mem_Icc]
@[simp, grind =] theorem card_stratumIndices (n : ℕ) : (stratumIndices n).card = n := by
  rw [stratumIndices_def, Nat.card_Icc]; omega

/-- Finite index set $\{h_0, \dots, n\}$ of strata in the Zariski closure of stratum $h_0$. -/
def closedStratumIndices (n h₀ : ℕ) : Finset ℕ := Finset.Icc h₀ n
/-- Definitional unfolding of `closedStratumIndices`. -/
theorem closedStratumIndices_def (n h₀ : ℕ) : closedStratumIndices n h₀ = Finset.Icc h₀ n := by
  unfold closedStratumIndices; rfl
@[simp, grind =] theorem mem_closedStratumIndices_iff {n h₀ h : ℕ} :
    h ∈ closedStratumIndices n h₀ ↔ h₀ ≤ h ∧ h ≤ n := by
  rw [closedStratumIndices_def, Finset.mem_Icc]

/-- Antitonicity of closed strata: $h_1 \le h_2 \implies \{h_2, \dots, n\} \subseteq
\{h_1, \dots, n\}$. -/
theorem closedStratumIndices_antitone {n h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) :
    closedStratumIndices n h₂ ⊆ closedStratumIndices n h₁ := fun _ hh ↦ by
  rw [mem_closedStratumIndices_iff] at hh ⊢; omega

@[simp, grind =] theorem closedStratumIndices_one_eq_stratumIndices (n : ℕ) :
    closedStratumIndices n 1 = stratumIndices n := by
  rw [closedStratumIndices_def, stratumIndices_def]
@[simp, grind =] theorem closedStratumIndices_self_eq_singleton (n : ℕ) :
    closedStratumIndices n n = {n} := by rw [closedStratumIndices_def, Finset.Icc_self]

/-- Closure membership in `closedStratumIndices n h₀` is equivalent to Newton-polygon domination
on $[0, n]$. -/
theorem mem_closedStratumIndices_iff_newtonPolygon_le {n h₀ h : ℕ}
    (h1₀ : 1 ≤ h₀) (hn₀ : h₀ ≤ n) (hh1 : 1 ≤ h) (hhn : h ≤ n) :
    h ∈ closedStratumIndices n h₀ ↔
      ∀ x : ℚ, 0 ≤ x → x ≤ (n : ℚ) →
        oneDimBTNewtonPolygon n h₀ x ≤ oneDimBTNewtonPolygon n h x := by
  rw [mem_closedStratumIndices_iff, oneDimBTNewtonPolygon_le_iff hh1 hhn h1₀ hn₀]
  exact ⟨fun hle ↦ hle.1, fun hle ↦ ⟨hle, hhn⟩⟩

/-- Dimension $n - h$ of the Newton-polygon stratum of formal height $h$. -/
def stratumDim (n h : ℕ) : ℕ := n - h
/-- Definitional unfolding of `stratumDim`. -/
theorem stratumDim_def (n h : ℕ) : stratumDim n h = n - h := by unfold stratumDim; rfl
/-- Codimension $h - 1$ of the Newton-polygon stratum of formal height $h$. -/
def stratumCodim (h : ℕ) : ℕ := h - 1
/-- Definitional unfolding of `stratumCodim`. -/
theorem stratumCodim_def (h : ℕ) : stratumCodim h = h - 1 := by unfold stratumCodim; rfl

/-- Dimension plus codimension equals the ambient special-fiber dimension $n - 1$. -/
theorem stratumDim_add_stratumCodim {n h : ℕ} (h1 : 1 ≤ h) (hn : h ≤ n) :
    stratumDim n h + stratumCodim h = n - 1 := by rw [stratumDim_def, stratumCodim_def]; omega

section ParabolicConnection
variable (R : Type*) [CommRing R]

private def stratumBlockPartition (n h : ℕ) :
    AutomorphicForm.ParabolicBlockPartition (h + (n - h)) :=
  ⟨2, fun i ↦ if i.1 < h then 0 else 1⟩

private lemma stratumBlockPartition_blockOf_val (n h : ℕ) (i : Fin (h + (n - h))) :
    ((stratumBlockPartition n h).blockOf i).1 = if i.1 < h then 0 else 1 := by
  change (if i.1 < h then (0 : Fin 2) else 1).1 = _; split_ifs <;> rfl

/-- Maximal two-block parabolic subgroup $P_{h, n - h}(R) \le \mathrm{GL}_{h + (n - h)}(R)$
attached to the Igusa stratum of formal height $h$ and étale height $n - h$. -/
@[expose] def stratumParabolic (n h : ℕ) : Subgroup (GL (Fin (h + (n - h))) R) :=
  AutomorphicForm.blockParabolicSubgroup
    ⟨2, fun i : Fin (h + (n - h)) ↦ if i.1 < h then 0 else 1⟩ R

/-- Definitional unfolding of `stratumParabolic`. -/
theorem stratumParabolic_def (n h : ℕ) :
    stratumParabolic R n h =
      AutomorphicForm.blockParabolicSubgroup
        ⟨2, fun i : Fin (h + (n - h)) ↦ if i.1 < h then 0 else 1⟩ R := rfl

/-- Membership characterization of `stratumParabolic R n h`: both $g$ and $g^{-1}$ vanish in
the lower-left $(n - h) \times h$ block. -/
@[grind =] theorem mem_stratumParabolic_iff {n h : ℕ} {g : GL (Fin (h + (n - h))) R} :
    g ∈ stratumParabolic R n h ↔
      (∀ i j : Fin (h + (n - h)), h ≤ i.1 → j.1 < h → g.val i j = 0) ∧
      (∀ i j : Fin (h + (n - h)), h ≤ i.1 → j.1 < h → g.inv i j = 0) := by
  rw [stratumParabolic_def, AutomorphicForm.mem_blockParabolicSubgroup_iff]
  have hiff : ∀ i j : Fin (h + (n - h)),
      (stratumBlockPartition n h).blockOf j < (stratumBlockPartition n h).blockOf i ↔
        h ≤ i.1 ∧ j.1 < h := by
    intro i j
    rw [Fin.lt_def, stratumBlockPartition_blockOf_val, stratumBlockPartition_blockOf_val]
    by_cases hi : i.1 < h <;> by_cases hj : j.1 < h <;> simp [hi, hj]; omega
  exact ⟨fun ⟨h1, h2⟩ ↦
      ⟨fun i j hi hj ↦ h1 i j ((hiff i j).mpr ⟨hi, hj⟩),
       fun i j hi hj ↦ h2 i j ((hiff i j).mpr ⟨hi, hj⟩)⟩,
    fun ⟨h1, h2⟩ ↦
      ⟨fun i j hlt ↦ h1 i j ((hiff i j).mp hlt).1 ((hiff i j).mp hlt).2,
       fun i j hlt ↦ h2 i j ((hiff i j).mp hlt).1 ((hiff i j).mp hlt).2⟩⟩

private lemma upperLeft_submatrix_mul {a b : ℕ} {M₁ M₂ : Matrix (Fin (a + b)) (Fin (a + b)) R}
    (h₂ : ∀ i j : Fin (a + b), a ≤ i.1 → j.1 < a → M₂ i j = 0) :
    (M₁ * M₂).submatrix (Fin.castAdd b) (Fin.castAdd b) =
      M₁.submatrix (Fin.castAdd b) (Fin.castAdd b) *
        M₂.submatrix (Fin.castAdd b) (Fin.castAdd b) := by
  ext i j; simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_add]
  have hz : ∑ k : Fin b, M₁ (Fin.castAdd b i) (Fin.natAdd a k) *
      M₂ (Fin.natAdd a k) (Fin.castAdd b j) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [h₂ _ _ (by simp) j.2, mul_zero]
  rw [hz, add_zero]

private lemma lowerRight_submatrix_mul {a b : ℕ} {M₁ M₂ : Matrix (Fin (a + b)) (Fin (a + b)) R}
    (h₁ : ∀ i j : Fin (a + b), a ≤ i.1 → j.1 < a → M₁ i j = 0) :
    (M₁ * M₂).submatrix (Fin.natAdd a) (Fin.natAdd a) =
      M₁.submatrix (Fin.natAdd a) (Fin.natAdd a) *
        M₂.submatrix (Fin.natAdd a) (Fin.natAdd a) := by
  ext i j; simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_add]
  have hz : ∑ k : Fin a, M₁ (Fin.natAdd a i) (Fin.castAdd b k) *
      M₂ (Fin.castAdd b k) (Fin.natAdd a j) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [h₁ _ _ (by simp) k.2, zero_mul]
  rw [hz, zero_add]

/-- Levi quotient projection $P_{h, n - h}(R) \to \mathrm{GL}_h(R) \times
\mathrm{GL}_{n - h}(R)$. -/
def stratumLeviProj (n h : ℕ) :
    stratumParabolic R n h →* GL (Fin h) R × GL (Fin (n - h)) R where
  toFun p :=
    ( { val := p.1.val.submatrix (Fin.castAdd (n - h)) (Fin.castAdd (n - h))
        inv := p.1.inv.submatrix (Fin.castAdd (n - h)) (Fin.castAdd (n - h))
        val_inv := by
          rw [← upperLeft_submatrix_mul R ((mem_stratumParabolic_iff R).mp p.2).2, p.1.val_inv]
          ext i j; simp [Matrix.one_apply, Fin.ext_iff]
        inv_val := by
          rw [← upperLeft_submatrix_mul R ((mem_stratumParabolic_iff R).mp p.2).1, p.1.inv_val]
          ext i j; simp [Matrix.one_apply, Fin.ext_iff] },
      { val := p.1.val.submatrix (Fin.natAdd h) (Fin.natAdd h)
        inv := p.1.inv.submatrix (Fin.natAdd h) (Fin.natAdd h)
        val_inv := by
          rw [← lowerRight_submatrix_mul R ((mem_stratumParabolic_iff R).mp p.2).1, p.1.val_inv]
          ext i j; simp [Matrix.one_apply, Fin.ext_iff]
        inv_val := by
          rw [← lowerRight_submatrix_mul R ((mem_stratumParabolic_iff R).mp p.2).2, p.1.inv_val]
          ext i j; simp [Matrix.one_apply, Fin.ext_iff] } )
  map_one' := by ext i j <;> simp [Matrix.one_apply, Fin.ext_iff]
  map_mul' p q := by
    apply Prod.ext <;> apply Units.ext
    · exact upperLeft_submatrix_mul R ((mem_stratumParabolic_iff R).mp q.2).1
    · exact lowerRight_submatrix_mul R ((mem_stratumParabolic_iff R).mp p.2).1

/-- Definitional unfolding of `stratumLeviProj`. -/
theorem stratumLeviProj_def {n h : ℕ} (p : stratumParabolic R n h) :
    (stratumLeviProj R n h p).1.val =
      p.1.val.submatrix (Fin.castAdd (n - h)) (Fin.castAdd (n - h)) ∧
    (stratumLeviProj R n h p).2.val =
      p.1.val.submatrix (Fin.natAdd h) (Fin.natAdd h) := by
  unfold stratumLeviProj; exact ⟨rfl, rfl⟩

@[simp, grind =] theorem stratumLeviProj_fst_apply {n h : ℕ} (p : stratumParabolic R n h)
    (i j : Fin h) :
    (stratumLeviProj R n h p).1.val i j =
      p.1.val (Fin.castAdd (n - h) i) (Fin.castAdd (n - h) j) := by
  unfold stratumLeviProj; rfl

@[simp, grind =] theorem stratumLeviProj_snd_apply {n h : ℕ} (p : stratumParabolic R n h)
    (i j : Fin (n - h)) :
    (stratumLeviProj R n h p).2.val i j =
      p.1.val (Fin.natAdd h i) (Fin.natAdd h j) := by
  unfold stratumLeviProj; rfl

/-- Unipotent radical $N_{h, n - h}(R)$ of `stratumParabolic R n h`. -/
def stratumUnipotent (n h : ℕ) : Subgroup (GL (Fin (h + (n - h))) R) :=
  (stratumLeviProj R n h).ker.map (stratumParabolic R n h).subtype

/-- Definitional unfolding of `stratumUnipotent`. -/
theorem stratumUnipotent_def (n h : ℕ) :
    stratumUnipotent R n h = (stratumLeviProj R n h).ker.map (stratumParabolic R n h).subtype := by
  unfold stratumUnipotent; rfl

/-- Block-diagonal Levi section $\mathrm{GL}_h(R) \times \mathrm{GL}_{n - h}(R) \to
\mathrm{GL}_{h + (n - h)}(R)$. -/
def stratumLeviEmbed (n h : ℕ) :
    GL (Fin h) R × GL (Fin (n - h)) R →* GL (Fin (h + (n - h))) R where
  toFun p :=
    { val := (Matrix.fromBlocks p.1.val 0 0 p.2.val).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm
      inv := (Matrix.fromBlocks p.1.inv 0 0 p.2.inv).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm
      val_inv := by
        rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
      inv_val := by
        rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one] }
  map_one' := Units.ext <| by
    change (Matrix.fromBlocks (1 : Matrix (Fin h) (Fin h) R) 0 0
      (1 : Matrix (Fin (n - h)) (Fin (n - h)) R)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm = 1
    rw [Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
  map_mul' p q := Units.ext <| by
    change (Matrix.fromBlocks (p.1.val * q.1.val) 0 0 (p.2.val * q.2.val)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm =
      (Matrix.fromBlocks p.1.val 0 0 p.2.val).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm *
      (Matrix.fromBlocks q.1.val 0 0 q.2.val).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm
    rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]; simp

/-- Definitional matrix formula for `stratumLeviEmbed`. -/
theorem stratumLeviEmbed_def (n h : ℕ) (p : GL (Fin h) R × GL (Fin (n - h)) R) :
    (stratumLeviEmbed R n h p).val =
      (Matrix.fromBlocks p.1.val 0 0 p.2.val).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  unfold stratumLeviEmbed; rfl

@[simp, grind =] theorem stratumLeviEmbed_apply {n h : ℕ}
    (p : GL (Fin h) R × GL (Fin (n - h)) R) (i j : Fin (h + (n - h))) :
    (stratumLeviEmbed R n h p).val i j =
      if hi : i.1 < h then
        if hj : j.1 < h then p.1.val ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else
        if hj : j.1 < h then 0
        else p.2.val ⟨i.1 - h, by omega⟩ ⟨j.1 - h, by omega⟩ := by
  have hsymm : ∀ k : Fin (h + (n - h)),
      (∀ hk : k.1 < h, finSumFinEquiv.symm k = Sum.inl ⟨k.1, hk⟩) ∧
      (∀ hk : ¬ k.1 < h, finSumFinEquiv.symm k = Sum.inr ⟨k.1 - h, by omega⟩) :=
    fun k ↦ ⟨fun _ ↦ finSumFinEquiv.injective (by simp),
      fun _ ↦ finSumFinEquiv.injective (by simp [Fin.ext_iff]; omega)⟩
  rw [stratumLeviEmbed_def, Matrix.submatrix_apply]
  by_cases hi : i.1 < h <;> by_cases hj : j.1 < h
  · rw [(hsymm i).1 hi, (hsymm j).1 hj]; simp [hi, hj]
  · rw [(hsymm i).1 hi, (hsymm j).2 hj]; simp [hi, hj]
  · rw [(hsymm i).2 hi, (hsymm j).1 hj]; simp [hi, hj]
  · rw [(hsymm i).2 hi, (hsymm j).2 hj]; simp [hi, hj]

/-- The block-diagonal Levi embedding lands in `stratumParabolic R n h`. -/
theorem stratumLeviEmbed_mem_stratumParabolic (n h : ℕ)
    (m : GL (Fin h) R × GL (Fin (n - h)) R) :
    stratumLeviEmbed R n h m ∈ stratumParabolic R n h := by
  rw [mem_stratumParabolic_iff]
  refine ⟨fun i j hi hj ↦ ?_, fun i j hi hj ↦ ?_⟩
  · rw [stratumLeviEmbed_apply]
    have hnot : ¬ (i.1 < h) := by omega
    simp [hnot, hj]
  · have hinv : (stratumLeviEmbed R n h m).inv = (stratumLeviEmbed R n h m⁻¹).val := by
      change ((stratumLeviEmbed R n h m)⁻¹ : GL (Fin (h + (n - h))) R).val = _; rw [← map_inv]
    rw [hinv, stratumLeviEmbed_apply]
    have hnot : ¬ (i.1 < h) := by omega
    simp [hnot, hj]

/-- The stratum Levi projection is a left inverse to the block-diagonal Levi embedding. -/
@[simp, grind =] theorem stratumLeviProj_stratumLeviEmbed (n h : ℕ)
    (m : GL (Fin h) R × GL (Fin (n - h)) R) :
    stratumLeviProj R n h ⟨stratumLeviEmbed R n h m,
      stratumLeviEmbed_mem_stratumParabolic R n h m⟩ = m := by
  apply Prod.ext <;> apply Units.ext <;> ext i j
  · rw [stratumLeviProj_fst_apply, stratumLeviEmbed_apply]; simp [Fin.castAdd]
  · rw [stratumLeviProj_snd_apply, stratumLeviEmbed_apply]
    have hi : ¬ (h + i.1 < h) := by omega
    have hj : ¬ (h + j.1 < h) := by omega
    simp [Fin.natAdd, hi, hj]

/-- Surjectivity of the stratum Levi projection onto $\mathrm{GL}_h(R) \times
\mathrm{GL}_{n - h}(R)$. -/
theorem stratumLeviProj_surjective (n h : ℕ) : Function.Surjective (stratumLeviProj R n h) :=
  fun m ↦ ⟨⟨stratumLeviEmbed R n h m, stratumLeviEmbed_mem_stratumParabolic R n h m⟩,
    stratumLeviProj_stratumLeviEmbed R n h m⟩

/-- Injectivity of the block-diagonal Levi embedding into $\mathrm{GL}_{h + (n - h)}(R)$. -/
theorem stratumLeviEmbed_injective (n h : ℕ) : Function.Injective (stratumLeviEmbed R n h) := by
  intro m₁ m₂ heq
  have h1 := stratumLeviProj_stratumLeviEmbed R n h m₁
  have h2 := stratumLeviProj_stratumLeviEmbed R n h m₂
  have hsub : (⟨stratumLeviEmbed R n h m₁,
      stratumLeviEmbed_mem_stratumParabolic R n h m₁⟩ : stratumParabolic R n h) =
      ⟨stratumLeviEmbed R n h m₂, stratumLeviEmbed_mem_stratumParabolic R n h m₂⟩ :=
    Subtype.ext heq
  rw [hsub] at h1; exact h1.symm.trans h2

/-- Closedness of `stratumParabolic R n h` in $\mathrm{GL}_{h + (n - h)}(R)$ for any $T_1$ ring. -/
theorem isClosed_stratumParabolic [TopologicalSpace R] [T1Space R] (n h : ℕ) :
    IsClosed ((stratumParabolic R n h : Subgroup (GL (Fin (h + (n - h))) R)) :
      Set (GL (Fin (h + (n - h))) R)) := by
  have hset : (stratumParabolic R n h : Set (GL (Fin (h + (n - h))) R)) =
      (⋂ i : Fin (h + (n - h)), ⋂ j : Fin (h + (n - h)), ⋂ _ : h ≤ i.1, ⋂ _ : j.1 < h,
        (fun g : GL (Fin (h + (n - h))) R ↦ g.val i j) ⁻¹' {0}) ∩
      (⋂ i : Fin (h + (n - h)), ⋂ j : Fin (h + (n - h)), ⋂ _ : h ≤ i.1, ⋂ _ : j.1 < h,
        (fun g : GL (Fin (h + (n - h))) R ↦ g.inv i j) ⁻¹' {0}) := by
    ext g; simp only [SetLike.mem_coe, mem_stratumParabolic_iff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
  rw [hset]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦ isClosed_singleton.preimage ?_
    exact (continuous_apply j).comp ((continuous_apply i).comp
      (Units.continuous_val : Continuous fun g : GL (Fin (h + (n - h))) R ↦ g.val))
  · refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦ isClosed_singleton.preimage ?_
    exact (continuous_apply j).comp ((continuous_apply i).comp
      (Units.continuous_coe_inv : Continuous fun g : GL (Fin (h + (n - h))) R ↦ g.inv))

/-- On the supersingular stratum $h = n$, `stratumParabolic R n n = ⊤`. -/
@[simp, grind =] theorem stratumParabolic_self (n : ℕ) : stratumParabolic R n n = ⊤ := by
  ext g
  simp only [Subgroup.mem_top, iff_true, mem_stratumParabolic_iff]
  exact ⟨fun i _ hi _ ↦ by have := i.isLt; omega, fun i _ hi _ ↦ by have := i.isLt; omega⟩

/-- Dimension of the Levi subgroup $M_{h, n - h} = \mathrm{GL}_h \times \mathrm{GL}_{n - h}$. -/
def stratumLeviDim (n h : ℕ) : ℕ := h * h + (n - h) * (n - h)
/-- Dimension of the unipotent radical $N_{h, n - h}$ and flag variety
$\mathrm{GL}_n / P_{h, n - h}$. -/
def stratumUnipotentDim (n h : ℕ) : ℕ := h * (n - h)
/-- Dimension of the maximal parabolic subgroup $P_{h, n - h}$. -/
def stratumParabolicDim (n h : ℕ) : ℕ := stratumLeviDim n h + stratumUnipotentDim n h

/-- Lie-algebra dimension identity $\dim P_{h, n - h} + \dim(\mathrm{GL}_n / P_{h, n - h}) = n^2$
for every $h \le n$. -/
theorem stratumParabolicDim_add_unipotentDim {n h : ℕ} (hn : h ≤ n) :
    stratumParabolicDim n h + stratumUnipotentDim n h = n * n := by
  unfold stratumParabolicDim stratumLeviDim stratumUnipotentDim; zify [hn]; ring

end ParabolicConnection
end NewtonPolygonAndStrata

/-! ### Section 4: Instantiated Height-3 Family (Strata $h = 1, 2, 3$) -/

section HeightThreeInstantiation

/-- Non-vacuity and enumeration of the three height-$3$ one-dimensional Barsotti–Tate slope
bundles (ordinary $h = 1$, intermediate $h = 2$, supersingular $h = 3$). -/
theorem oneDimBT_three_strata :
    IsOneDimBT 3 (oneDimBTSlopeBundle 3 1) ∧
      IsOneDimBT 3 (oneDimBTSlopeBundle 3 2) ∧
      IsOneDimBT 3 (oneDimBTSlopeBundle 3 3) :=
  ⟨isOneDimBT_oneDimBTSlopeBundle (by omega) (by omega),
   isOneDimBT_oneDimBTSlopeBundle (by omega) (by omega),
   isOneDimBT_oneDimBTSlopeBundle (by omega) (by omega)⟩

/-- Pairwise distinctness of the three height-$3$ slope bundles. -/
theorem oneDimBT_three_pairwise_ne :
    oneDimBTSlopeBundle 3 1 ≠ oneDimBTSlopeBundle 3 2 ∧
      oneDimBTSlopeBundle 3 1 ≠ oneDimBTSlopeBundle 3 3 ∧
      oneDimBTSlopeBundle 3 2 ≠ oneDimBTSlopeBundle 3 3 :=
  ⟨fun h ↦ by have := oneDimBTSlopeBundle_injective (by omega) (by omega) h
              omega,
   fun h ↦ by have := oneDimBTSlopeBundle_injective (by omega) (by omega) h
              omega,
   fun h ↦ by have := oneDimBTSlopeBundle_injective (by omega) (by omega) h
              omega⟩

/-- Dimensions and codimensions of the three height-$3$ Igusa strata. -/
theorem oneDimBT_three_dims_codims :
    (stratumDim 3 1 = 2 ∧ stratumCodim 1 = 0) ∧
      (stratumDim 3 2 = 1 ∧ stratumCodim 2 = 1) ∧
      (stratumDim 3 3 = 0 ∧ stratumCodim 3 = 2) := by
  simp only [stratumDim_def, stratumCodim_def]; decide

/-- Brauer invariants and exact additive orders ($1$, $2$, $3$) for the three height-$3$ strata. -/
theorem oneDimBT_three_brauerInvs :
    formalDivisionBrauerInv 1 = 0 ∧
      addOrderOf (formalDivisionBrauerInv 1) = 1 ∧
      addOrderOf (formalDivisionBrauerInv 2) = 2 ∧
      addOrderOf (formalDivisionBrauerInv 3) = 3 :=
  ⟨formalDivisionBrauerInv_one,
   addOrderOf_formalDivisionBrauerInv (by omega),
   addOrderOf_formalDivisionBrauerInv (by omega),
   addOrderOf_formalDivisionBrauerInv (by omega)⟩

/-- Exact values ($0, 1/2, 2/3$) and strict ordering of the three height-$3$ Newton polygons at
$x = 2$. -/
theorem oneDimBT_three_newtonPolygon_strict_at_two :
    oneDimBTNewtonPolygon 3 1 2 = 0 ∧
      oneDimBTNewtonPolygon 3 2 2 = 1 / 2 ∧
      oneDimBTNewtonPolygon 3 3 2 = 2 / 3 ∧
      oneDimBTNewtonPolygon 3 1 2 < oneDimBTNewtonPolygon 3 2 2 ∧
      oneDimBTNewtonPolygon 3 2 2 < oneDimBTNewtonPolygon 3 3 2 := by
  norm_num [oneDimBTNewtonPolygon_apply]

/-- Explicit Zariski closure index sets $\{1, 2, 3\}$, $\{2, 3\}$, and $\{3\}$ in height $3$. -/
theorem oneDimBT_three_closureSets :
    closedStratumIndices 3 1 = {1, 2, 3} ∧
      closedStratumIndices 3 2 = {2, 3} ∧
      closedStratumIndices 3 3 = {3} := by
  simp only [closedStratumIndices_def]; decide

/-- Parabolic Levi surjectivity onto $\mathrm{GL}_1 \times \mathrm{GL}_2$,
$\mathrm{GL}_2 \times \mathrm{GL}_1$, and $\mathrm{GL}_3 \times \mathrm{GL}_0$, plus
supersingular full-group equality in height $3$. -/
theorem oneDimBT_three_parabolic_levi (R : Type*) [CommRing R] :
    Function.Surjective (stratumLeviProj R 3 1) ∧
      Function.Surjective (stratumLeviProj R 3 2) ∧
      Function.Surjective (stratumLeviProj R 3 3) ∧
      stratumParabolic R 3 3 = ⊤ :=
  ⟨stratumLeviProj_surjective R 3 1, stratumLeviProj_surjective R 3 2,
   stratumLeviProj_surjective R 3 3, stratumParabolic_self R 3⟩

/-- Concrete Dieudonné uniformizer power relations $\Pi^h = p$ for $h = 1, 2, 3$. -/
theorem oneDimBT_three_dieudonne_uniformizers (p : ℕ) {W : Type*} [CommRing W] (e : W ≃+* W) :
    formalDieudonneUniformizer p e 1 ^ 1 = (p : DieudonneHom p e.toRingHom
        (FormalHeightDieudonne W 1) (FormalHeightDieudonne W 1)) ∧
      formalDieudonneUniformizer p e 2 ^ 2 = (p : DieudonneHom p e.toRingHom
        (FormalHeightDieudonne W 2) (FormalHeightDieudonne W 2)) ∧
      formalDieudonneUniformizer p e 3 ^ 3 = (p : DieudonneHom p e.toRingHom
        (FormalHeightDieudonne W 3) (FormalHeightDieudonne W 3)) :=
  ⟨formalDieudonneUniformizer_pow_height p e 1,
   formalDieudonneUniformizer_pow_height p e 2,
   formalDieudonneUniformizer_pow_height p e 3⟩

end HeightThreeInstantiation

end PaperLib.AlgebraicGeometry.IgusaLubinTate
