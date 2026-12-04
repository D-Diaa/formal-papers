module

public import PaperLib.Dynamics.NilfactorGowers.VariationOscillation
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Dynamics.NilfactorGowers.FiniteMartingale
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Anisotropic Dyadic Boxes and Conditional Expectations on $\mathbb{R}^d$

This module defines the anisotropic dyadic box filtration on $\mathbb{R}^d = \mathrm{Fin}\,d \to
\mathbb{R}$ with scales $2^{(j+1)k}$ in coordinate $j \in \mathrm{Fin}\,d$ and lifts the finite
martingale inequalities of `FiniteMartingale` to:

- the anisotropic dyadic maximal inequality for all $1 < p < \infty$, and
- the anisotropic dyadic $\lambda$-jump and oscillation inequalities for $2 \le p < \infty$.
-/

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace MeasureTheory.ContinuousPolyVar

@[expose] public section

/-- Anisotropic dyadic scale $2^{(j + 1) k}$ in coordinate $j \in \mathrm{Fin}\,d$ at level $k$. -/
noncomputable def anisoScale {d : ℕ} (j : Fin d) (k : ℕ) : ℝ :=
  (2 : ℝ) ^ ((j.1 + 1) * k)

theorem anisoScale_def {d : ℕ} (j : Fin d) (k : ℕ) :
    anisoScale j k = (2 : ℝ) ^ ((j.1 + 1) * k) := rfl

@[simp]
theorem anisoScale_zero {d : ℕ} (j : Fin d) : anisoScale j 0 = 1 := by
  simp [anisoScale]

/-- Anisotropic dyadic box coordinate index $\lfloor x_j / 2^{(j + 1) k} \rfloor$. -/
noncomputable def anisoBoxIndex (d k : ℕ) (x : Fin d → ℝ) : Fin d → ℤ :=
  fun j => ⌊x j / anisoScale j k⌋

theorem anisoBoxIndex_def (d k : ℕ) (x : Fin d → ℝ) :
    anisoBoxIndex d k x = fun j => ⌊x j / anisoScale j k⌋ := rfl

/-- The anisotropic dyadic box indexed by $m : \mathrm{Fin}\,d \to \mathbb{Z}$ at level $k$. -/
noncomputable def anisoBox (d k : ℕ) (m : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun j =>
    Ico ((m j : ℝ) * anisoScale j k) (((m j : ℝ) + 1) * anisoScale j k)

theorem anisoBox_def (d k : ℕ) (m : Fin d → ℤ) :
    anisoBox d k m =
      Set.univ.pi fun j =>
        Ico ((m j : ℝ) * anisoScale j k) (((m j : ℝ) + 1) * anisoScale j k) := rfl

/-- Anisotropic dyadic conditional expectation $E_k f(x) = \fint_{Q_k(x)} f$. -/
noncomputable def anisoDyadicAvg (d k : ℕ) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ⨍ y in anisoBox d k (anisoBoxIndex d k x), f y

theorem anisoDyadicAvg_def (d k : ℕ) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    anisoDyadicAvg d k f x = ⨍ y in anisoBox d k (anisoBoxIndex d k x), f y := rfl

/-- Homogeneous dimension $\sum_{j=0}^{d-1} (j + 1) = d(d+1)/2$ of the anisotropic dilation. -/
def anisoDim (d : ℕ) : ℕ := ∑ j : Fin d, (j.1 + 1)

theorem anisoDim_def (d : ℕ) : anisoDim d = ∑ j : Fin d, (j.1 + 1) := rfl

end

section AnisoBoxGeometry

public theorem anisoDim_pos {d : ℕ} (hd : 1 ≤ d) : 0 < anisoDim d := by
  have hmem : (⟨0, hd⟩ : Fin d) ∈ Finset.univ := Finset.mem_univ _
  have hle := Finset.single_le_sum (f := fun j : Fin d => j.1 + 1) (fun _ _ => Nat.zero_le _) hmem
  exact lt_of_lt_of_le Nat.zero_lt_one hle

private lemma anisoScale_pos {d : ℕ} (j : Fin d) (k : ℕ) : 0 < anisoScale j k := by
  rw [anisoScale_def]; positivity

private lemma anisoScale_add {d : ℕ} (j : Fin d) (k l : ℕ) :
    anisoScale j (k + l) = anisoScale j k * anisoScale j l := by
  rw [anisoScale_def, anisoScale_def, anisoScale_def, mul_add, pow_add]

public theorem mem_anisoBox_iff {d k : ℕ} {m : Fin d → ℤ} {x : Fin d → ℝ} :
    x ∈ anisoBox d k m ↔ anisoBoxIndex d k x = m := by
  constructor
  · intro hx
    ext j
    have hj := hx j (Set.mem_univ j)
    have hs : 0 < anisoScale j k := anisoScale_pos j k
    rw [anisoBoxIndex_def]
    refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
    · exact (le_div_iff₀ hs).mpr hj.1
    · exact (div_lt_iff₀ hs).mpr hj.2
  · intro h j _
    have hs : 0 < anisoScale j k := anisoScale_pos j k
    have hfl : ⌊x j / anisoScale j k⌋ = m j := congrFun h j
    have hiff := Int.floor_eq_iff.mp hfl
    exact ⟨(le_div_iff₀ hs).mp hiff.1, (div_lt_iff₀ hs).mp hiff.2⟩

public theorem mem_anisoBox_self (d k : ℕ) (x : Fin d → ℝ) :
    x ∈ anisoBox d k (anisoBoxIndex d k x) :=
  mem_anisoBox_iff.mpr rfl

public theorem measurableSet_anisoBox (d k : ℕ) (m : Fin d → ℤ) :
    MeasurableSet (anisoBox d k m) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

public theorem volume_anisoBox (d k : ℕ) (m : Fin d → ℤ) :
    volume (anisoBox d k m) = ENNReal.ofReal ((2 : ℝ) ^ (anisoDim d * k)) := by
  rw [anisoBox_def, volume_pi_pi]
  have h1 : ∀ j : Fin d,
      volume (Ico ((m j : ℝ) * anisoScale j k) (((m j : ℝ) + 1) * anisoScale j k)) =
        ENNReal.ofReal (anisoScale j k) := fun j => by
    rw [Real.volume_Ico]; congr 1; ring
  simp_rw [h1, ← ENNReal.ofReal_prod_of_nonneg (fun j _ => (anisoScale_pos j k).le)]
  congr 1
  simp only [anisoScale_def]
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul, anisoDim_def]

public theorem volume_anisoBox_pos (d k : ℕ) (m : Fin d → ℤ) : 0 < volume (anisoBox d k m) := by
  rw [volume_anisoBox]; exact ENNReal.ofReal_pos.mpr (by positivity)

public theorem volume_anisoBox_ne_top (d k : ℕ) (m : Fin d → ℤ) : volume (anisoBox d k m) ≠ ⊤ := by
  rw [volume_anisoBox]; exact ENNReal.ofReal_ne_top

public theorem pairwiseDisjoint_anisoBox (d k : ℕ) :
    Pairwise (Disjoint on fun m : Fin d → ℤ => anisoBox d k m) := by
  intro m₁ m₂ hne
  change Disjoint (anisoBox d k m₁) (anisoBox d k m₂)
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact hne ((mem_anisoBox_iff.mp hx₁).symm.trans (mem_anisoBox_iff.mp hx₂))

public theorem iUnion_anisoBox (d k : ℕ) : ⋃ m : Fin d → ℤ, anisoBox d k m = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨anisoBoxIndex d k x, mem_anisoBox_self d k x⟩

public theorem anisoBox_subset_of_le {d k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {m₁ m₂ : Fin d → ℤ}
    {x : Fin d → ℝ} (hx₁ : x ∈ anisoBox d k₁ m₁) (hx₂ : x ∈ anisoBox d k₂ m₂) :
    anisoBox d k₁ m₁ ⊆ anisoBox d k₂ m₂ := by
  intro y hy j _
  have h1 := hy j (Set.mem_univ j)
  have hx1j := hx₁ j (Set.mem_univ j)
  have hx2j := hx₂ j (Set.mem_univ j)
  let r : ℕ := 2 ^ ((j.1 + 1) * (k₂ - k₁))
  have hs_eq : anisoScale j k₂ = (r : ℝ) * anisoScale j k₁ := by
    rw [show k₂ = (k₂ - k₁) + k₁ by omega, anisoScale_add, anisoScale_def]
    push_cast [r]; ring
  have hs1 : 0 < anisoScale j k₁ := anisoScale_pos j k₁
  have hlow_int : m₂ j * (r : ℤ) ≤ m₁ j := by
    have hlt : (m₂ j : ℝ) * (r : ℝ) < (m₁ j : ℝ) + 1 := by
      have : (m₂ j : ℝ) * ((r : ℝ) * anisoScale j k₁) < ((m₁ j : ℝ) + 1) * anisoScale j k₁ :=
        (hs_eq ▸ hx2j.1).trans_lt hx1j.2
      nlinarith
    have hlt' : ((m₂ j * (r : ℤ) : ℤ) : ℝ) < ((m₁ j + 1 : ℤ) : ℝ) := by push_cast; linarith
    have hint : m₂ j * (r : ℤ) < m₁ j + 1 := Int.cast_lt.mp hlt'
    omega
  have hhi_int : m₁ j + 1 ≤ (m₂ j + 1) * (r : ℤ) := by
    have hlt : (m₁ j : ℝ) < ((m₂ j : ℝ) + 1) * (r : ℝ) := by
      have : (m₁ j : ℝ) * anisoScale j k₁ < ((m₂ j : ℝ) + 1) * ((r : ℝ) * anisoScale j k₁) :=
        hx1j.1.trans_lt (hs_eq ▸ hx2j.2)
      nlinarith
    have hlt' : ((m₁ j : ℤ) : ℝ) < (((m₂ j + 1) * (r : ℤ) : ℤ) : ℝ) := by push_cast; linarith
    have hint : m₁ j < (m₂ j + 1) * (r : ℤ) := Int.cast_lt.mp hlt'
    omega
  have hlowR : (m₂ j : ℝ) * (r : ℝ) ≤ (m₁ j : ℝ) := by exact_mod_cast hlow_int
  have hhiR : (m₁ j : ℝ) + 1 ≤ ((m₂ j : ℝ) + 1) * (r : ℝ) := by exact_mod_cast hhi_int
  constructor
  · rw [hs_eq]
    calc (m₂ j : ℝ) * ((r : ℝ) * anisoScale j k₁) = ((m₂ j : ℝ) * (r : ℝ)) * anisoScale j k₁ := by
          ring
      _ ≤ (m₁ j : ℝ) * anisoScale j k₁ := by nlinarith
      _ ≤ y j := h1.1
  · rw [hs_eq]
    calc y j < ((m₁ j : ℝ) + 1) * anisoScale j k₁ := h1.2
      _ ≤ (((m₂ j : ℝ) + 1) * (r : ℝ)) * anisoScale j k₁ := by nlinarith
      _ = ((m₂ j : ℝ) + 1) * ((r : ℝ) * anisoScale j k₁) := by ring

public theorem anisoBox_subset_or_disjoint {d k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (m₁ m₂ : Fin d → ℤ) :
    anisoBox d k₁ m₁ ⊆ anisoBox d k₂ m₂ ∨ Disjoint (anisoBox d k₁ m₁) (anisoBox d k₂ m₂) := by
  by_cases h : (anisoBox d k₁ m₁ ∩ anisoBox d k₂ m₂).Nonempty
  · obtain ⟨x, hx₁, hx₂⟩ := h
    exact Or.inl (anisoBox_subset_of_le hk hx₁ hx₂)
  · exact Or.inr (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h))

private lemma measurable_anisoBoxIndex (d k : ℕ) : Measurable (anisoBoxIndex d k) := by
  rw [measurable_pi_iff]
  intro j
  have hfl : Measurable (Int.floor : ℝ → ℤ) := by
    refine measurable_to_countable' fun n => ?_
    have hpre : (Int.floor : ℝ → ℤ) ⁻¹' {n} = Ico (n : ℝ) ((n : ℝ) + 1) := by
      ext r; simp only [Set.mem_preimage, Set.mem_singleton_iff, Int.floor_eq_iff, Set.mem_Ico]
    rw [hpre]
    exact measurableSet_Ico
  exact hfl.comp ((measurable_pi_apply j).div_const _)

/-- Measurability of $E_k f$ for ANY function $f : \mathbb{R}^d \to \mathbb{C}$. -/
public theorem measurable_anisoDyadicAvg (d k : ℕ) (f : (Fin d → ℝ) → ℂ) :
    Measurable (anisoDyadicAvg d k f) := by
  have hcomp : anisoDyadicAvg d k f =
      (fun m : Fin d → ℤ => ⨍ y in anisoBox d k m, f y) ∘ anisoBoxIndex d k := rfl
  rw [hcomp]
  exact measurable_of_countable _ |>.comp (measurable_anisoBoxIndex d k)

public theorem integrableOn_anisoBox_of_memLp {d K : ℕ} (m : Fin d → ℤ) {f : (Fin d → ℝ) → ℂ}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : MemLp f p volume) :
    IntegrableOn f (anisoBox d K m) volume := by
  have : IsFiniteMeasure (volume.restrict (anisoBox d K m)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (volume_anisoBox_ne_top d K m).lt_top⟩
  exact (hf.restrict _).integrable hp

public theorem anisoDyadicAvg_add {d k : ℕ} {f₁ f₂ : (Fin d → ℝ) → ℂ}
    (h1 : ∀ m, IntegrableOn f₁ (anisoBox d k m) volume)
    (h2 : ∀ m, IntegrableOn f₂ (anisoBox d k m) volume) (x : Fin d → ℝ) :
    anisoDyadicAvg d k (f₁ + f₂) x = anisoDyadicAvg d k f₁ x + anisoDyadicAvg d k f₂ x := by
  simp only [anisoDyadicAvg_def, Pi.add_apply, setAverage_eq, ← smul_add]
  congr 1
  exact integral_add (h1 _) (h2 _)

end AnisoBoxGeometry

/-! ### 2. Lifting Finite Martingale Bounds to Anisotropic Dyadic Boxes -/

section AnisoDyadicLift

private abbrev BoxSubIdx (d K : ℕ) : Type := (j : Fin d) → Fin (2 ^ ((j.1 + 1) * K))

private def subBoxCoord (d K : ℕ) (m : Fin d → ℤ) (ω : BoxSubIdx d K) : Fin d → ℤ :=
  fun j => m j * (2 ^ ((j.1 + 1) * K) : ℤ) + (ω j).1

private lemma subBoxCoord_injective (d K : ℕ) (m : Fin d → ℤ) :
    Function.Injective (subBoxCoord d K m) := by
  intro ω₁ ω₂ h
  ext j
  have hj := congrFun h j
  dsimp only [subBoxCoord] at hj
  omega

private lemma anisoBox_zero_subBoxCoord_subset (d K : ℕ) (m : Fin d → ℤ) (ω : BoxSubIdx d K) :
    anisoBox d 0 (subBoxCoord d K m ω) ⊆ anisoBox d K m := by
  intro x hx j _
  have hj := hx j (Set.mem_univ j)
  dsimp only [anisoBox] at hj ⊢
  rw [anisoScale_zero, mul_one, mul_one] at hj
  rw [anisoScale_def]
  have hωlt : ((ω j).1 : ℝ) + 1 ≤ (2 : ℝ) ^ ((j.1 + 1) * K) := by
    have : (ω j).1 + 1 ≤ 2 ^ ((j.1 + 1) * K) := (ω j).2
    exact_mod_cast this
  have hωnn : (0 : ℝ) ≤ ((ω j).1 : ℝ) := Nat.cast_nonneg _
  have hsubR : (subBoxCoord d K m ω j : ℝ) =
      (m j : ℝ) * (2 : ℝ) ^ ((j.1 + 1) * K) + ((ω j).1 : ℝ) := by
    dsimp [subBoxCoord]; push_cast; ring
  rw [Set.mem_Ico, hsubR] at hj
  have hadd : ((m j : ℝ) + 1) * (2 : ℝ) ^ ((j.1 + 1) * K) =
      (m j : ℝ) * (2 : ℝ) ^ ((j.1 + 1) * K) + (2 : ℝ) ^ ((j.1 + 1) * K) := by ring
  exact Set.mem_Ico.mpr ⟨by linarith [hj.1], by linarith [hj.2, hωlt, hadd]⟩

private lemma anisoBox_eq_iUnion_subBoxCoord (d K : ℕ) (m : Fin d → ℤ) :
    anisoBox d K m = ⋃ ω : BoxSubIdx d K, anisoBox d 0 (subBoxCoord d K m ω) := by
  apply Set.Subset.antisymm
  · intro x hx
    have hω_prop : ∀ j : Fin d, ∃ r : Fin (2 ^ ((j.1 + 1) * K)),
        anisoBoxIndex d 0 x j = m j * (2 ^ ((j.1 + 1) * K) : ℤ) + r.1 := by
      intro j
      have hj := hx j (Set.mem_univ j)
      dsimp only [anisoBox] at hj
      rw [anisoScale_def] at hj
      have hidx : anisoBoxIndex d 0 x j = ⌊x j⌋ := by
        simp [anisoBoxIndex_def]
      rw [hidx]
      have hfl_ge : m j * (2 ^ ((j.1 + 1) * K) : ℤ) ≤ ⌊x j⌋ := by
        refine Int.le_floor.mpr ?_; push_cast; exact hj.1
      have hfl_lt : ⌊x j⌋ < (m j + 1) * (2 ^ ((j.1 + 1) * K) : ℤ) := by
        refine Int.floor_lt.mpr ?_; push_cast; exact hj.2
      have hdiff_lt : ⌊x j⌋ - m j * (2 ^ ((j.1 + 1) * K) : ℤ) <
          ((2 ^ ((j.1 + 1) * K) : ℕ) : ℤ) := by
        push_cast; linarith
      let rNat : ℕ := (⌊x j⌋ - m j * (2 ^ ((j.1 + 1) * K) : ℤ)).toNat
      have hr_eq : (rNat : ℤ) = ⌊x j⌋ - m j * (2 ^ ((j.1 + 1) * K) : ℤ) :=
        Int.toNat_of_nonneg (sub_nonneg.mpr hfl_ge)
      have hr_lt : rNat < 2 ^ ((j.1 + 1) * K) := Int.ofNat_lt.mp (hr_eq.trans_lt hdiff_lt)
      exact ⟨⟨rNat, hr_lt⟩, by linarith⟩
    choose ω hω using hω_prop
    refine Set.mem_iUnion.mpr ⟨ω, mem_anisoBox_iff.mpr (funext hω)⟩
  · exact Set.iUnion_subset (anisoBox_zero_subBoxCoord_subset d K m)

private def boxPart (d K : ℕ) (n : ℕ) (ω : BoxSubIdx d K) : Finset (BoxSubIdx d K) :=
  Finset.univ.filter fun ω' =>
    ∀ j : Fin d, (ω' j).1 / 2 ^ ((j.1 + 1) * (K - n)) = (ω j).1 / 2 ^ ((j.1 + 1) * (K - n))

private lemma isFinPartition_boxPart (d K n : ℕ) : IsFinPartition (boxPart d K n) := by
  refine ⟨fun ω => Finset.mem_filter.mpr ⟨Finset.mem_univ ω, fun _ => rfl⟩, fun ω ω' h => ?_⟩
  have heq := (Finset.mem_filter.mp h).2
  ext ω''
  simp only [boxPart, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h'' j => (h'' j).trans (heq j), fun h'' j => (h'' j).trans (heq j).symm⟩

private lemma boxPart_subset_succ (d K n : ℕ) (ω : BoxSubIdx d K) :
    boxPart d K (n + 1) ω ⊆ boxPart d K n ω := by
  intro ω' h
  have h' := (Finset.mem_filter.mp h).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ ω', fun j => ?_⟩
  have hle : K - (n + 1) ≤ K - n := Nat.sub_le_sub_left (Nat.le_succ n) K
  have hdiv_eq : 2 ^ ((j.1 + 1) * (K - n)) =
      2 ^ ((j.1 + 1) * (K - (n + 1))) * 2 ^ ((j.1 + 1) * ((K - n) - (K - (n + 1)))) := by
    rw [← pow_add, ← mul_add, Nat.add_sub_of_le hle]
  rw [hdiv_eq, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h' j]

private lemma card_boxPart (d K n : ℕ) (hn : n ≤ K) (ω : BoxSubIdx d K) :
    (boxPart d K n ω).card = 2 ^ (anisoDim d * (K - n)) := by
  let S : (j : Fin d) → Finset (Fin (2 ^ ((j.1 + 1) * K))) := fun j =>
    Finset.univ.filter fun r =>
      r.1 / 2 ^ ((j.1 + 1) * (K - n)) = (ω j).1 / 2 ^ ((j.1 + 1) * (K - n))
  have hpi : boxPart d K n ω = Fintype.piFinset S := by
    ext ω'; simp [boxPart, S, Fintype.mem_piFinset]
  rw [hpi, Fintype.card_piFinset]
  have hcard_j : ∀ j : Fin d, (S j).card = 2 ^ ((j.1 + 1) * (K - n)) := by
    intro j
    let step := 2 ^ ((j.1 + 1) * (K - n))
    have hstep_pos : 0 < step := by positivity
    let q := (ω j).1 / step
    have hstep_mul : step * 2 ^ ((j.1 + 1) * n) = 2 ^ ((j.1 + 1) * K) := by
      dsimp [step]; rw [← pow_add, ← mul_add, Nat.sub_add_cancel hn]
    have hq_lt : q < 2 ^ ((j.1 + 1) * n) := by
      have hωlt : (ω j).1 < step * 2 ^ ((j.1 + 1) * n) := (ω j).isLt.trans_eq hstep_mul.symm
      exact Nat.div_lt_of_lt_mul (Nat.mul_comm step _ ▸ hωlt)
    let f : Fin step → Fin (2 ^ ((j.1 + 1) * K)) := fun a =>
      ⟨q * step + a.1, by
        have h1 : q * step + a.1 < (q + 1) * step := by nlinarith [a.2]
        have h2 : (q + 1) * step ≤ 2 ^ ((j.1 + 1) * n) * step :=
          Nat.mul_le_mul_right step hq_lt
        linarith [hstep_mul]⟩
    have himg : S j = Finset.univ.image f := by
      ext r
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hr
        refine ⟨⟨r.1 % step, Nat.mod_lt _ hstep_pos⟩, Fin.ext ?_⟩
        dsimp only [f, q, step]
        rw [← hr, mul_comm]; exact Nat.div_add_mod r.1 (2 ^ ((j.1 + 1) * (K - n)))
      · rintro ⟨a, rfl⟩
        dsimp only [f, q, step]
        rw [mul_comm, Nat.mul_add_div hstep_pos, Nat.div_eq_of_lt a.2, add_zero]
    rw [himg, Finset.card_image_of_injective _ (fun a₁ a₂ h => by
      have := congrArg Fin.val h; dsimp [f] at this; exact Fin.ext (by omega)),
      Finset.card_univ, Fintype.card_fin]
  simp_rw [hcard_j]
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul, anisoDim_def]

private lemma floor_subBoxCoord_div {d K n : ℕ} (hn : n ≤ K) (m : Fin d → ℤ)
    (ω : BoxSubIdx d K) (j : Fin d) :
    ⌊(subBoxCoord d K m ω j : ℝ) / anisoScale j (K - n)⌋ =
      m j * (2 ^ ((j.1 + 1) * n) : ℤ) + ((ω j).1 / 2 ^ ((j.1 + 1) * (K - n)) : ℕ) := by
  let k := K - n
  let step : ℕ := 2 ^ ((j.1 + 1) * k)
  have hstep_pos : 0 < step := by positivity
  have hstepR : anisoScale j k = (step : ℝ) := by rw [anisoScale_def]; push_cast [step]; rfl
  have hpow_split : (2 ^ ((j.1 + 1) * K) : ℤ) = (2 ^ ((j.1 + 1) * n) : ℤ) * (step : ℤ) := by
    dsimp [step, k]; norm_cast; rw [← pow_add, ← mul_add, Nat.add_sub_of_le hn]
  have hdiv : subBoxCoord d K m ω j =
      (m j * (2 ^ ((j.1 + 1) * n) : ℤ) + ((ω j).1 / step : ℕ)) * (step : ℤ) +
        ((ω j).1 % step : ℕ) := by
    have hdm : ((ω j).1 : ℤ) = ((ω j).1 / step : ℕ) * (step : ℤ) + ((ω j).1 % step : ℕ) := by
      have h1 := Nat.div_add_mod (ω j).1 step
      have h2 : ((ω j).1 : ℤ) = (step : ℤ) * ((ω j).1 / step : ℕ) + ((ω j).1 % step : ℕ) := by
        exact_mod_cast h1.symm
      linarith
    have hsub_eq : subBoxCoord d K m ω j =
        m j * ((2 ^ ((j.1 + 1) * n) : ℤ) * (step : ℤ)) + ((ω j).1 : ℤ) := by
      dsimp [subBoxCoord]; rw [hpow_split]
    linarith [hsub_eq, hdm]
  change ⌊(subBoxCoord d K m ω j : ℝ) / anisoScale j k⌋ =
    m j * (2 ^ ((j.1 + 1) * n) : ℤ) + ((ω j).1 / step : ℕ)
  rw [hstepR, hdiv]
  refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
  · rw [le_div_iff₀ (Nat.cast_pos.mpr hstep_pos)]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    have hrem : (0 : ℝ) ≤ ((ω j).1 % step : ℕ) := Nat.cast_nonneg _
    linarith
  · rw [div_lt_iff₀ (Nat.cast_pos.mpr hstep_pos)]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    have hmod : (((ω j).1 % step : ℕ) : ℝ) < (step : ℝ) :=
      Nat.cast_lt.mpr (Nat.mod_lt _ hstep_pos)
    linarith

private lemma anisoDyadicAvg_eq_finCondAvg_boxPart {d K n : ℕ} (hn : n ≤ K) (m : Fin d → ℤ)
    {f : (Fin d → ℝ) → ℂ} (hf : IntegrableOn f (anisoBox d K m) volume)
    (ω : BoxSubIdx d K) {x : Fin d → ℝ} (hx : x ∈ anisoBox d 0 (subBoxCoord d K m ω)) :
    anisoDyadicAvg d (K - n) f x =
      finCondAvg (boxPart d K n)
        (fun ω' => ∫ y in anisoBox d 0 (subBoxCoord d K m ω'), f y) ω := by
  let k := K - n
  have hkK : k ≤ K := Nat.sub_le K n
  have hQ_eq : anisoBox d k (anisoBoxIndex d k x) =
      ⋃ ω' ∈ boxPart d K n ω, anisoBox d 0 (subBoxCoord d K m ω') := by
    have hxK : x ∈ anisoBox d K m := anisoBox_zero_subBoxCoord_subset d K m ω hx
    have hQk_sub : anisoBox d k (anisoBoxIndex d k x) ⊆ anisoBox d K m :=
      anisoBox_subset_of_le hkK (mem_anisoBox_self d k x) hxK
    have hx0_idx : anisoBoxIndex d k x =
        fun j => m j * (2 ^ ((j.1 + 1) * n) : ℤ) + ((ω j).1 / 2 ^ ((j.1 + 1) * k) : ℕ) := by
      let y₀ : Fin d → ℝ := fun j => (subBoxCoord d K m ω j : ℝ)
      have hy₀ : y₀ ∈ anisoBox d 0 (subBoxCoord d K m ω) := fun j _ => by
        dsimp only [y₀]; rw [anisoScale_zero, mul_one, mul_one]; exact ⟨le_rfl, by linarith⟩
      have hsub0 : anisoBox d 0 (subBoxCoord d K m ω) ⊆ anisoBox d k (anisoBoxIndex d k x) :=
        anisoBox_subset_of_le (Nat.zero_le k) hx (mem_anisoBox_self d k x)
      rw [← mem_anisoBox_iff.mp (hsub0 hy₀)]
      exact funext fun j => floor_subBoxCoord_div hn m ω j
    have hidx_eq : ∀ ω' : BoxSubIdx d K,
        anisoBox d 0 (subBoxCoord d K m ω') ⊆ anisoBox d k (anisoBoxIndex d k x) ↔
          ω' ∈ boxPart d K n ω := by
      intro ω'
      let y' : Fin d → ℝ := fun j => (subBoxCoord d K m ω' j : ℝ)
      have hy' : y' ∈ anisoBox d 0 (subBoxCoord d K m ω') := fun j _ => by
        dsimp only [y']; rw [anisoScale_zero, mul_one, mul_one]; exact ⟨le_rfl, by linarith⟩
      have hidx_y' : anisoBoxIndex d k y' =
          fun j => m j * (2 ^ ((j.1 + 1) * n) : ℤ) + ((ω' j).1 / 2 ^ ((j.1 + 1) * k) : ℕ) :=
        funext fun j => floor_subBoxCoord_div hn m ω' j
      constructor
      · intro hsub
        have hEq := mem_anisoBox_iff.mp (hsub hy')
        rw [hidx_y', hx0_idx] at hEq
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ ω', fun j => ?_⟩
        have hj := congrFun hEq j
        exact_mod_cast (add_left_cancel hj)
      · intro hmem
        have hmem' := (Finset.mem_filter.mp hmem).2
        have hEq : anisoBoxIndex d k y' = anisoBoxIndex d k x := by
          rw [hidx_y', hx0_idx]; ext j; simp only [k, hmem' j]
        exact anisoBox_subset_of_le (Nat.zero_le k) hy' (mem_anisoBox_iff.mpr hEq)
    apply Set.Subset.antisymm
    · intro y hy
      have hyK : y ∈ anisoBox d K m := hQk_sub hy
      rw [anisoBox_eq_iUnion_subBoxCoord] at hyK
      obtain ⟨ω', hω'⟩ := Set.mem_iUnion.mp hyK
      have hsub : anisoBox d 0 (subBoxCoord d K m ω') ⊆ anisoBox d k (anisoBoxIndex d k x) :=
        anisoBox_subset_of_le (Nat.zero_le k) hω' hy
      exact Set.mem_biUnion ((hidx_eq ω').mp hsub) hω'
    · exact Set.iUnion₂_subset fun ω' hω' => (hidx_eq ω').mpr hω'
  rw [anisoDyadicAvg_def, setAverage_eq, finCondAvg_def]
  have hvol_eq : volume.real (anisoBox d k (anisoBoxIndex d k x)) =
      ((boxPart d K n ω).card : ℝ) := by
    rw [Measure.real_def, volume_anisoBox, card_boxPart d K n hn ω,
      ENNReal.toReal_ofReal (by positivity)]
    push_cast; rfl
  rw [hvol_eq, Complex.real_smul]
  have hdisj : (boxPart d K n ω : Set (BoxSubIdx d K)).PairwiseDisjoint
      (fun ω' => anisoBox d 0 (subBoxCoord d K m ω')) := fun ω₁ _ ω₂ _ hne =>
    pairwiseDisjoint_anisoBox d 0 (fun h => hne (subBoxCoord_injective d K m h))
  rw [hQ_eq, integral_biUnion_finset (boxPart d K n ω)
    (fun ω' _ => measurableSet_anisoBox d 0 (subBoxCoord d K m ω')) hdisj
    (fun ω' _ => hf.mono_set (anisoBox_zero_subBoxCoord_subset d K m ω'))]
  simp only [Complex.ofReal_inv, Complex.ofReal_natCast]

/-- On a single level-$K$ box $Q_{K, m}$, the $L^p$ norm of level-$0$ averages is bounded by the
$L^p$ norm of $f$ on $Q_{K, m}$ ($p \ge 1$). -/
private lemma sum_norm_integral_subBoxCoord_rpow_le {d K : ℕ} (m : Fin d → ℤ)
    {f : (Fin d → ℝ) → ℂ} (hf : AEMeasurable (fun x => ‖f x‖ₑ) volume) {p : ℝ} (hp : 1 ≤ p) :
    ∑ ω : BoxSubIdx d K, ENNReal.ofReal (‖∫ y in anisoBox d 0 (subBoxCoord d K m ω), f y‖ ^ p) ≤
      ∫⁻ x in anisoBox d K m, ‖f x‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  rw [anisoBox_eq_iUnion_subBoxCoord,
    lintegral_iUnion (fun ω => measurableSet_anisoBox d 0 (subBoxCoord d K m ω))
      (fun ω₁ ω₂ hne => pairwiseDisjoint_anisoBox d 0
        (fun h => hne (subBoxCoord_injective d K m h))),
    tsum_eq_sum (s := Finset.univ) fun _ h => (h (Finset.mem_univ _)).elim]
  refine Finset.sum_le_sum fun ω _ => ?_
  let Q := anisoBox d 0 (subBoxCoord d K m ω)
  have hvolQ : volume Q = 1 := by
    rw [volume_anisoBox, mul_zero, pow_zero, ENNReal.ofReal_one]
  have h1 : ENNReal.ofReal ‖∫ y in Q, f y‖ ≤ ∫⁻ y in Q, ‖f y‖ₑ := by
    simpa only [ofReal_norm] using
      eNorm_integral_le_lintegral_eNorm (f := f) (μ := volume.restrict Q)
  have h2 : (∫⁻ y in Q, ‖f y‖ₑ) ^ p ≤ ∫⁻ y in Q, ‖f y‖ₑ ^ p := by
    rcases eq_or_lt_of_le hp with rfl | hp1
    · simp
    · let q : ℝ := p / (p - 1)
      have hconj : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp1).mpr rfl
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ := volume.restrict Q)
        (g := fun _ => (1 : ℝ≥0∞)) hconj hf.restrict aemeasurable_const
      simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, MeasurableSet.univ,
        Measure.restrict_apply, Set.univ_inter, hvolQ] at hhold
      have hpow := ENNReal.rpow_le_rpow hhold hp0.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
  calc ENNReal.ofReal (‖∫ y in Q, f y‖ ^ p)
      = ENNReal.ofReal ‖∫ y in Q, f y‖ ^ p :=
        (ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le).symm
    _ ≤ (∫⁻ y in Q, ‖f y‖ₑ) ^ p := ENNReal.rpow_le_rpow h1 hp0.le
    _ ≤ ∫⁻ y in Q, ‖f y‖ₑ ^ p := h2

public theorem anisoDyadicAvg_anisoDyadicAvg_zero {d k : ℕ} {f : (Fin d → ℝ) → ℂ}
    (hf : ∀ m : Fin d → ℤ, IntegrableOn f (anisoBox d k m) volume) (x : Fin d → ℝ) :
    anisoDyadicAvg d k (anisoDyadicAvg d 0 f) x = anisoDyadicAvg d k f x := by
  let m := anisoBoxIndex d k x
  have hbox : anisoBox d k m = ⋃ ω : BoxSubIdx d k, anisoBox d 0 (subBoxCoord d k m ω) :=
    anisoBox_eq_iUnion_subBoxCoord d k m
  have hconst : ∀ ω : BoxSubIdx d k, ∀ y ∈ anisoBox d 0 (subBoxCoord d k m ω),
      anisoDyadicAvg d 0 f y = ∫ z in anisoBox d 0 (subBoxCoord d k m ω), f z := fun ω y hy => by
    rw [anisoDyadicAvg_def, mem_anisoBox_iff.mp hy, setAverage_eq, Measure.real_def,
      volume_anisoBox, mul_zero, pow_zero, ENNReal.ofReal_one, ENNReal.toReal_one, inv_one,
      one_smul]
  have hint0 : ∀ ω : BoxSubIdx d k,
      IntegrableOn (anisoDyadicAvg d 0 f) (anisoBox d 0 (subBoxCoord d k m ω)) volume := fun ω =>
    (integrableOn_const (hs := volume_anisoBox_ne_top d 0 _)).congr_fun
      (fun y hy => (hconst ω y hy).symm) (measurableSet_anisoBox d 0 _)
  rw [anisoDyadicAvg_def, anisoDyadicAvg_def, setAverage_eq, setAverage_eq]
  congr 1
  change ∫ y in anisoBox d k m, anisoDyadicAvg d 0 f y = ∫ y in anisoBox d k m, f y
  rw [hbox,
    integral_iUnion_fintype (fun ω => measurableSet_anisoBox d 0 (subBoxCoord d k m ω))
      (fun ω₁ ω₂ hne => pairwiseDisjoint_anisoBox d 0
        (fun h => hne (subBoxCoord_injective d k m h))) hint0,
    integral_iUnion_fintype (fun ω => measurableSet_anisoBox d 0 (subBoxCoord d k m ω))
      (fun ω₁ ω₂ hne => pairwiseDisjoint_anisoBox d 0
        (fun h => hne (subBoxCoord_injective d k m h)))
      (fun ω => (hf m).mono_set (anisoBox_zero_subBoxCoord_subset d k m ω))]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [setIntegral_congr_fun (measurableSet_anisoBox d 0 _) (hconst ω), setIntegral_const,
    Measure.real_def, volume_anisoBox, mul_zero, pow_zero, ENNReal.ofReal_one, ENNReal.toReal_one,
    one_smul]

private lemma finCondAvg_boxPart_top (d K : ℕ) (c : BoxSubIdx d K → ℂ) (ω : BoxSubIdx d K) :
    finCondAvg (boxPart d K K) c ω = c ω := by
  have hsing : boxPart d K K ω = {ω} := by
    ext ω'
    simp only [boxPart, Nat.sub_self, mul_zero, pow_zero, Nat.div_one, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => funext fun j => Fin.ext (h j), fun h => by subst h; intro j; rfl⟩
  simp [finCondAvg_def, hsing]

private lemma enat_toENNReal_iSup {ι : Sort*} (g : ι → ℕ∞) :
    (⨆ i, g i).toENNReal = ⨆ i, (g i).toENNReal := by
  apply le_antisymm
  · cases h : (⨆ i, g i) with
    | top =>
      rw [ENat.toENNReal_top, top_le_iff]
      by_contra hne
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hne
      have hle : ∀ i, g i ≤ (n : ℕ∞) := fun i => by
        have h1 : (g i).toENNReal ≤ (n : ℝ≥0∞) :=
          (le_iSup (fun j => (g j).toENNReal) i).trans hn.le
        cases hgi : g i with
        | top =>
          rw [hgi, ENat.toENNReal_top, top_le_iff] at h1
          exact (ENNReal.natCast_ne_top n h1).elim
        | coe m =>
          rw [hgi, ENat.toENNReal_coe, Nat.cast_le] at h1
          exact Nat.cast_le.mpr h1
      have htop : (⊤ : ℕ∞) ≤ (n : ℕ∞) := h ▸ iSup_le hle
      exact ENat.natCast_ne_top n (top_unique htop)
    | coe k =>
      have hle : (k : ℕ∞) ≤ ⨆ i, g i := h.symm.le
      rw [ENat.toENNReal_coe]
      by_contra hgt
      push Not at hgt
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp at hgt
      have hlt_all : ∀ i, g i ≤ ((k - 1 : ℕ) : ℕ∞) := fun i => by
        have hi : (g i).toENNReal < (k : ℝ≥0∞) :=
          (le_iSup (fun j => (g j).toENNReal) i).trans_lt hgt
        cases hgi : g i with
        | top => simp [hgi] at hi
        | coe m =>
          rw [hgi, ENat.toENNReal_coe, Nat.cast_lt] at hi
          exact Nat.cast_le.mpr (Nat.le_sub_one_of_lt hi)
      have hcontr := hle.trans (iSup_le hlt_all)
      rw [Nat.cast_le] at hcontr; omega
  · exact iSup_le fun i => ENat.toENNReal_mono (le_iSup g i)

private lemma lintegral_le_mul_of_anisoBox_le {d : ℕ} (K : ℕ) {c : ℝ≥0∞}
    {u v : (Fin d → ℝ) → ℝ≥0∞}
    (h : ∀ m : Fin d → ℤ, ∫⁻ x in anisoBox d K m, u x ≤ c * ∫⁻ x in anisoBox d K m, v x) :
    ∫⁻ x, u x ≤ c * ∫⁻ x, v x := by
  rw [← setLIntegral_univ, ← iUnion_anisoBox d K,
    lintegral_iUnion (measurableSet_anisoBox d K) (pairwiseDisjoint_anisoBox d K),
    ← setLIntegral_univ (f := v), ← iUnion_anisoBox d K,
    lintegral_iUnion (measurableSet_anisoBox d K) (pairwiseDisjoint_anisoBox d K),
    ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum h

private lemma setLIntegral_anisoBox_eq_sum_subBoxCoord {d K : ℕ} (m : Fin d → ℤ)
    (u : (Fin d → ℝ) → ℝ≥0∞) :
    ∫⁻ x in anisoBox d K m, u x =
      ∑ ω : BoxSubIdx d K, ∫⁻ x in anisoBox d 0 (subBoxCoord d K m ω), u x := by
  rw [anisoBox_eq_iUnion_subBoxCoord d K m,
    lintegral_iUnion (fun ω => measurableSet_anisoBox d 0 (subBoxCoord d K m ω))
      (fun ω₁ ω₂ hne => pairwiseDisjoint_anisoBox d 0
        (fun h => hne (subBoxCoord_injective d K m h))),
    tsum_eq_sum (s := Finset.univ) fun _ h => (h (Finset.mem_univ _)).elim]

/-- **Anisotropic dyadic maximal inequality** for all $1 < p < \infty$. -/
public theorem lintegral_maximalSup_anisoDyadicAvg_rpow_le {d : ℕ} {p : ℝ} (hp : 1 < p)
    {f : (Fin d → ℝ) → ℂ} (hf_meas : Measurable f)
    (hfloc : ∀ K m, IntegrableOn f (anisoBox d K m) volume) :
    ∫⁻ x, maximalSupFunctional Set.univ (fun k => anisoDyadicAvg d k f) x ^ p ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x, ‖f x‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hmon : ∀ x, maximalSupFunctional Set.univ (fun k => anisoDyadicAvg d k f) x ^ p =
      ⨆ K : ℕ, maximalSupFunctional (Iic K) (fun k => anisoDyadicAvg d k f) x ^ p := fun x => by
    rw [← ENNReal.iSup_rpow_of_nonneg hp0.le]
    congr 1
    simp only [maximalSupFunctional_apply, maximalSupSeminorm_def]
    apply le_antisymm
    · refine iSup_le fun k => iSup_le fun _ => ?_
      exact le_iSup_of_le k (le_iSup_of_le k (le_iSup_of_le (Set.mem_Iic.mpr le_rfl) le_rfl))
    · exact iSup_le fun K => iSup_le fun k => iSup_le fun _ =>
        le_iSup_of_le k (le_iSup_of_le (Set.mem_univ k) le_rfl)
  simp_rw [hmon]
  rw [lintegral_iSup
    (f := fun K x => maximalSupFunctional (Iic K) (fun k => anisoDyadicAvg d k f) x ^ p)
    (fun K => (measurable_maximalSupFunctional (Iic K)
      (fun k _ => measurable_anisoDyadicAvg d k f)).pow_const p)
    (fun K₁ K₂ hK x => ENNReal.rpow_le_rpow (iSup_le fun k => iSup_le fun hk =>
      le_iSup_of_le k (le_iSup_of_le (hk.trans hK) le_rfl)) hp0.le)]
  refine iSup_le fun K => lintegral_le_mul_of_anisoBox_le K fun m => ?_
  let c : BoxSubIdx d K → ℂ := fun ω => ∫ y in anisoBox d 0 (subBoxCoord d K m ω), f y
  have hcell : ∀ ω : BoxSubIdx d K, ∀ x ∈ anisoBox d 0 (subBoxCoord d K m ω),
      maximalSupFunctional (Iic K) (fun k => anisoDyadicAvg d k f) x ^ p =
        ENNReal.ofReal ((Finset.sup' (Finset.range (K + 1)) Finset.nonempty_range_add_one
          (fun n => ‖finCondAvg (boxPart d K n) c ω‖)) ^ p) := fun ω x hx => by
    have hsup_eq : maximalSupFunctional (Iic K) (fun k => anisoDyadicAvg d k f) x =
        ENNReal.ofReal (Finset.sup' (Finset.range (K + 1)) Finset.nonempty_range_add_one
          (fun n => ‖finCondAvg (boxPart d K n) c ω‖)) := by
      simp only [maximalSupFunctional_apply, maximalSupSeminorm_def]
      apply le_antisymm
      · refine iSup_le fun k => iSup_le fun hk => ?_
        have hkn : K - k ≤ K := Nat.sub_le K k
        have havg := anisoDyadicAvg_eq_finCondAvg_boxPart hkn m (hfloc K m) ω hx
        rw [Nat.sub_sub_self hk] at havg
        rw [havg]
        exact ENNReal.ofReal_le_ofReal (Finset.le_sup'
          (f := fun n => ‖finCondAvg (boxPart d K n) c ω‖)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)))
      · obtain ⟨n, hn, hEq⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one
          (fun n => ‖finCondAvg (boxPart d K n) c ω‖)
        rw [hEq]
        have hnK : n ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        have havg := anisoDyadicAvg_eq_finCondAvg_boxPart hnK m (hfloc K m) ω hx
        rw [← havg]
        exact le_iSup_of_le (K - n) (le_iSup_of_le (Nat.sub_le K n) le_rfl)
    rw [hsup_eq, ENNReal.ofReal_rpow_of_nonneg
      ((norm_nonneg _).trans (Finset.le_sup' (f := fun n => ‖finCondAvg (boxPart d K n) c ω‖)
        (Finset.mem_range.mpr (Nat.succ_pos K)))) hp0.le]
  rw [setLIntegral_anisoBox_eq_sum_subBoxCoord m]
  have hlhs_eq : ∑ ω : BoxSubIdx d K,
      ∫⁻ x in anisoBox d 0 (subBoxCoord d K m ω),
        maximalSupFunctional (Iic K) (fun k => anisoDyadicAvg d k f) x ^ p =
      ENNReal.ofReal (∑ ω : BoxSubIdx d K,
        (Finset.sup' (Finset.range (K + 1)) Finset.nonempty_range_add_one
          (fun n => ‖finCondAvg (boxPart d K n) c ω‖)) ^ p) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun ω _ =>
      Real.rpow_nonneg ((norm_nonneg _).trans
        (Finset.le_sup' (f := fun n => ‖finCondAvg (boxPart d K n) c ω‖)
          (Finset.mem_range.mpr (Nat.succ_pos K)))) _]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [setLIntegral_congr_fun (measurableSet_anisoBox d 0 _) (hcell ω),
      setLIntegral_const, volume_anisoBox, mul_zero, pow_zero, ENNReal.ofReal_one, mul_one]
  rw [hlhs_eq]
  have hdoob := finite_doob_maximal_rpow_le (isFinPartition_boxPart d K)
    (boxPart_subset_succ d K) c K hp
  simp_rw [finCondAvg_boxPart_top] at hdoob
  calc ENNReal.ofReal (∑ ω : BoxSubIdx d K,
          (Finset.sup' (Finset.range (K + 1)) Finset.nonempty_range_add_one
            (fun n => ‖finCondAvg (boxPart d K n) c ω‖)) ^ p)
      ≤ ENNReal.ofReal ((p / (p - 1)) ^ p * ∑ ω : BoxSubIdx d K, ‖c ω‖ ^ p) :=
        ENNReal.ofReal_le_ofReal hdoob
    _ = ENNReal.ofReal ((p / (p - 1)) ^ p) *
          ∑ ω : BoxSubIdx d K, ENNReal.ofReal (‖c ω‖ ^ p) := by
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_sum_of_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _]
    _ ≤ ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x in anisoBox d K m, ‖f x‖ₑ ^ p :=
        mul_le_mul_right
          (sum_norm_integral_subBoxCoord_rpow_le m hf_meas.eNorm.aemeasurable hp.le) _

/-- **Anisotropic dyadic martingale $\lambda$-jump inequality** for $2 \le p < \infty$. -/
public theorem lintegral_jump_anisoDyadicAvg_rpow_le_of_two_le {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {lam : ℝ} (hlam : 0 < lam) {f : (Fin d → ℝ) → ℂ} (hf_meas : Measurable f)
    (hfloc : ∀ K m, IntegrableOn f (anisoBox d K m) volume) :
    ∫⁻ x, (ENNReal.ofReal lam *
        ((jumpCountingFunctional Set.univ lam (fun k => anisoDyadicAvg d k f) x).toENNReal) ^
          (1 / 2 : ℝ)) ^ p ≤
      ENNReal.ofReal ((2 * p * (1 + 2 * (p / (p - 1)))) ^ p) * ∫⁻ x, ‖f x‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  have hjump_iSup : ∀ x,
      jumpCountingFunctional Set.univ lam (fun k => anisoDyadicAvg d k f) x =
        ⨆ K : ℕ, jumpCountingFunctional (Iic K) lam (fun k => anisoDyadicAvg d k f) x := by
    intro x
    apply le_antisymm
    · simp only [jumpCountingFunctional_apply, jumpCountingFunction_def]
      refine iSup_le fun J => iSup_le fun hJ => iSup_le fun s => iSup_le fun t =>
        iSup_le fun hc => ?_
      let K := t ⟨J - 1, by omega⟩
      refine le_iSup_of_le K (le_iSup_of_le J (le_iSup_of_le hJ (le_iSup_of_le s
        (le_iSup_of_le t (le_iSup_of_le ?_ le_rfl)))))
      refine ⟨fun j => ?_, hc.2.1, hc.2.2.1, hc.2.2.2⟩
      have htj : t j ≤ K := by
        rcases eq_or_lt_of_le (show j.1 ≤ J - 1 by omega) with heq | hlt
        · have : j = ⟨J - 1, by omega⟩ := Fin.ext heq; rw [this]
        · exact ((hc.2.2.1 j ⟨J - 1, by omega⟩ hlt).trans (hc.2.1 ⟨J - 1, by omega⟩).le)
      exact ⟨(hc.2.1 j).le.trans htj, htj⟩
    · refine iSup_le fun K => ?_
      simp only [jumpCountingFunctional_apply, jumpCountingFunction_def]
      refine iSup_le fun J => iSup_le fun hJ => iSup_le fun s => iSup_le fun t =>
        iSup_le fun hc => le_iSup_of_le J (le_iSup_of_le hJ (le_iSup_of_le s
          (le_iSup_of_le t (le_iSup_of_le ⟨fun _ => ⟨trivial, trivial⟩, hc.2.1, hc.2.2.1,
            hc.2.2.2⟩ le_rfl))))
  have hmon_fun : ∀ x,
      (ENNReal.ofReal lam *
        ((jumpCountingFunctional Set.univ lam (fun k => anisoDyadicAvg d k f) x).toENNReal) ^
          (1 / 2 : ℝ)) ^ p =
      ⨆ K : ℕ, (ENNReal.ofReal lam *
        ((jumpCountingFunctional (Iic K) lam (fun k => anisoDyadicAvg d k f) x).toENNReal) ^
          (1 / 2 : ℝ)) ^ p := by
    intro x
    rw [hjump_iSup x, enat_toENNReal_iSup, ENNReal.iSup_rpow_of_nonneg (by norm_num),
      ENNReal.mul_iSup, ENNReal.iSup_rpow_of_nonneg hp0.le]
  simp_rw [hmon_fun]
  have hmonoK : Monotone fun K x => (ENNReal.ofReal lam *
      ((jumpCountingFunctional (Iic K) lam (fun k => anisoDyadicAvg d k f) x).toENNReal) ^
        (1 / 2 : ℝ)) ^ p := fun K₁ K₂ hK x => by
    refine ENNReal.rpow_le_rpow (mul_le_mul_right (ENNReal.rpow_le_rpow
      (ENat.toENNReal_mono ?_) (by norm_num)) _) hp0.le
    simp only [jumpCountingFunctional_apply, jumpCountingFunction_def]
    refine iSup_le fun J => iSup_le fun hJ => iSup_le fun s => iSup_le fun t =>
      iSup_le fun hc => le_iSup_of_le J (le_iSup_of_le hJ (le_iSup_of_le s
        (le_iSup_of_le t (le_iSup_of_le ⟨fun j => ⟨(hc.1 j).1.trans hK, (hc.1 j).2.trans hK⟩,
          hc.2.1, hc.2.2.1, hc.2.2.2⟩ le_rfl))))
  have hmeasK : ∀ K : ℕ, Measurable fun x => (ENNReal.ofReal lam *
      ((jumpCountingFunctional (Iic K) lam (fun k => anisoDyadicAvg d k f) x).toENNReal) ^
        (1 / 2 : ℝ)) ^ p := fun K =>
    ((((measurable_of_countable ENat.toENNReal).comp (measurable_jumpCountingFunctional (Iic K) lam
      (fun k _ => measurable_anisoDyadicAvg d k f))).pow_const _).const_mul _).pow_const p
  rw [lintegral_iSup
    (f := fun K x => (ENNReal.ofReal lam *
      ((jumpCountingFunctional (Iic K) lam (fun k => anisoDyadicAvg d k f) x).toENNReal) ^
        (1 / 2 : ℝ)) ^ p)
    hmeasK hmonoK]
  refine iSup_le fun K => lintegral_le_mul_of_anisoBox_le K fun m => ?_
  let c : BoxSubIdx d K → ℂ := fun ω => ∫ y in anisoBox d 0 (subBoxCoord d K m ω), f y
  have hrev_jump : ∀ a : ℕ → ℂ,
      jumpCountingFunction (Iic K) lam (fun k => a (K - k)) =
        jumpCountingFunction (Iic K) lam a := by
    have hone : ∀ b : ℕ → ℂ,
        jumpCountingFunction (Iic K) lam (fun k => b (K - k)) ≤
          jumpCountingFunction (Iic K) lam b := by
      intro b
      simp only [jumpCountingFunction_def]
      refine iSup_le fun J => iSup_le fun hJ => iSup_le fun s => iSup_le fun t =>
        iSup_le fun hc => ?_
      let s' : Fin J → ℕ := fun j => K - t ⟨J - 1 - j.1, by omega⟩
      let t' : Fin J → ℕ := fun j => K - s ⟨J - 1 - j.1, by omega⟩
      refine le_iSup_of_le J (le_iSup_of_le hJ (le_iSup_of_le s'
        (le_iSup_of_le t' (le_iSup_of_le ?_ le_rfl))))
      refine ⟨fun j => ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩, fun j => ?_, fun i j hij => ?_,
        fun j => ?_⟩
      · have h1 : t ⟨J - 1 - j.1, by omega⟩ ≤ K := (hc.1 ⟨J - 1 - j.1, by omega⟩).2
        have h2 := hc.2.1 ⟨J - 1 - j.1, by omega⟩
        dsimp [s', t']; omega
      · have hlt : (⟨J - 1 - j.1, by omega⟩ : Fin J) < ⟨J - 1 - i.1, by omega⟩ :=
          Fin.mk_lt_mk.mpr (by omega)
        have h1 := hc.2.2.1 _ _ hlt
        have h2 : s ⟨J - 1 - i.1, by omega⟩ ≤ K := (hc.1 ⟨J - 1 - i.1, by omega⟩).1
        dsimp [s', t']; omega
      · dsimp only [s', t']
        rw [norm_sub_rev]
        exact hc.2.2.2 ⟨J - 1 - j.1, by omega⟩
    intro a
    refine le_antisymm (hone a) ?_
    have h2 := hone (fun k => a (K - k))
    have heq : jumpCountingFunction (Iic K) lam (fun k => a (K - (K - k))) =
        jumpCountingFunction (Iic K) lam a := by
      simp only [jumpCountingFunction_def]
      refine iSup_congr fun J => iSup_congr fun _ => iSup_congr fun s => iSup_congr fun t => ?_
      have hiff : IsJumpChain (Iic K) lam (fun k => a (K - (K - k))) J s t ↔
          IsJumpChain (Iic K) lam a J s t := by
        simp only [isJumpChain_iff]
        exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, fun j => by
            have := h4 j
            rwa [Nat.sub_sub_self (h1 j).1, Nat.sub_sub_self (h1 j).2] at this⟩,
          fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, fun j => by
            rw [Nat.sub_sub_self (h1 j).1, Nat.sub_sub_self (h1 j).2]; exact h4 j⟩⟩
      simp only [hiff]
    exact heq ▸ h2
  have hcell : ∀ ω : BoxSubIdx d K, ∀ x ∈ anisoBox d 0 (subBoxCoord d K m ω),
      jumpCountingFunctional (Iic K) lam (fun k => anisoDyadicAvg d k f) x =
        jumpCountingFunction (Iic K) lam (fun n => finCondAvg (boxPart d K n) c ω) :=
    fun ω x hx => by
      rw [jumpCountingFunctional_apply, ← hrev_jump (fun n => finCondAvg (boxPart d K n) c ω)]
      have hfun :
          jumpCountingFunctional (Iic K) lam (fun k (_ : Unit) => anisoDyadicAvg d k f x) () =
          jumpCountingFunctional (Iic K) lam
            (fun k (_ : Unit) => finCondAvg (boxPart d K (K - k)) c ω) () :=
        congrFun (jumpCountingFunctional_eq_of_eqOn fun k hk _ => by
          have havg := anisoDyadicAvg_eq_finCondAvg_boxPart (Nat.sub_le K k) m (hfloc K m) ω hx
          rwa [Nat.sub_sub_self hk] at havg) ()
      simpa only [jumpCountingFunctional_apply] using hfun
  rw [setLIntegral_anisoBox_eq_sum_subBoxCoord m]
  have hlhs : ∑ ω : BoxSubIdx d K,
      ∫⁻ x in anisoBox d 0 (subBoxCoord d K m ω),
        (ENNReal.ofReal lam *
          ((jumpCountingFunctional (Iic K) lam (fun k => anisoDyadicAvg d k f) x).toENNReal) ^
            (1 / 2 : ℝ)) ^ p =
      ∑ ω : BoxSubIdx d K,
        (ENNReal.ofReal lam *
          ((jumpCountingFunction (Iic K) lam
            (fun n => finCondAvg (boxPart d K n) c ω)).toENNReal) ^ (1 / 2 : ℝ)) ^ p := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [setLIntegral_congr_fun (measurableSet_anisoBox d 0 _) (fun x hx => by rw [hcell ω x hx]),
      setLIntegral_const, volume_anisoBox, mul_zero, pow_zero, ENNReal.ofReal_one, mul_one]
  rw [hlhs]
  have hfin := finite_martingale_jump_rpow_le (isFinPartition_boxPart d K)
    (boxPart_subset_succ d K) c K hp hlam
  simp_rw [finCondAvg_boxPart_top] at hfin
  exact hfin.trans (mul_le_mul_right
    (sum_norm_integral_subBoxCoord_rpow_le m hf_meas.eNorm.aemeasurable (by linarith)) _)

/-- **Anisotropic dyadic martingale oscillation inequality** for $2 \le p < \infty$. -/
public theorem lintegral_oscillation_anisoDyadicAvg_rpow_le_of_two_le {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {J : ℕ} {seq : Fin (J + 1) → ℕ} (hseq : StrictMono seq)
    {f : (Fin d → ℝ) → ℂ} (hf_meas : Measurable f)
    (hfloc : ∀ K m, IntegrableOn f (anisoBox d K m) volume) :
    ∫⁻ x, oscillationFunctional Set.univ J seq (fun k => anisoDyadicAvg d k f) x ^ p ≤
      ENNReal.ofReal ((8 * p * (1 + 2 * (p / (p - 1)))) ^ p) * ∫⁻ x, ‖f x‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  let K := seq (Fin.last J)
  let t : Fin (J + 1) → ℕ := fun i => K - seq ⟨J - i.1, by omega⟩
  have ht : StrictMono t := fun i₁ i₂ hlt => by
    dsimp [t]
    have hlt' : (⟨J - i₂.1, by omega⟩ : Fin (J + 1)) < ⟨J - i₁.1, by omega⟩ :=
      Fin.mk_lt_mk.mpr (by omega)
    have h1 := hseq hlt'
    have h2 : seq ⟨J - i₁.1, by omega⟩ ≤ K := hseq.monotone (Fin.le_last _)
    omega
  have htK : t (Fin.last J) ≤ K := Nat.sub_le _ _
  refine lintegral_le_mul_of_anisoBox_le K fun m => ?_
  let c : BoxSubIdx d K → ℂ := fun ω => ∫ y in anisoBox d 0 (subBoxCoord d K m ω), f y
  let oscSq : BoxSubIdx d K → ℝ := fun ω =>
    ∑ i : Fin J, (Finset.sup' (Finset.Icc (t i.castSucc) (t i.succ))
      (Finset.nonempty_Icc.mpr (ht Fin.castSucc_lt_succ).le)
      (fun n => ‖finCondAvg (boxPart d K n) c ω -
        finCondAvg (boxPart d K (t i.castSucc)) c ω‖)) ^ 2
  have hcell : ∀ ω : BoxSubIdx d K, ∀ x ∈ anisoBox d 0 (subBoxCoord d K m ω),
      oscillationFunctional Set.univ J seq (fun k => anisoDyadicAvg d k f) x ^ p ≤
        ENNReal.ofReal ((2 : ℝ) ^ p * oscSq ω ^ (p / 2)) := by
    intro ω x hx
    have hosc_le : oscillationFunctional Set.univ J seq (fun k => anisoDyadicAvg d k f) x ≤
        ENNReal.ofReal (2 * oscSq ω ^ (1 / 2 : ℝ)) := by
      rw [oscillationFunctional_apply, oscillationOperator_def]
      have hsum_le : ∑ j : Fin J,
          ⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ (Set.univ : Set ℕ)),
            ENNReal.ofReal ‖anisoDyadicAvg d N f x - anisoDyadicAvg d (seq j.castSucc) f x‖ ^
              (2 : ℝ) ≤
          ENNReal.ofReal (4 * oscSq ω) := by
        rw [show 4 * oscSq ω = ∑ j : Fin J, 4 *
            (Finset.sup' (Finset.Icc (t (⟨J - 1 - j.1, by omega⟩ : Fin J).castSucc)
              (t (⟨J - 1 - j.1, by omega⟩ : Fin J).succ))
              (Finset.nonempty_Icc.mpr (ht Fin.castSucc_lt_succ).le)
              (fun n => ‖finCondAvg (boxPart d K n) c ω -
                finCondAvg (boxPart d K
                  (t (⟨J - 1 - j.1, by omega⟩ : Fin J).castSucc)) c ω‖)) ^ 2 by
          rw [Finset.mul_sum]
          refine Finset.sum_nbij (fun i : Fin J => (⟨J - 1 - i.1, by omega⟩ : Fin J))
            (fun _ _ => Finset.mem_univ _)
            (fun i₁ _ i₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
            (fun j _ => ⟨⟨J - 1 - j.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
            (fun i _ => by
              have hinv : (⟨J - 1 - (J - 1 - i.1), by omega⟩ : Fin J) = i :=
                Fin.ext (by dsimp; omega)
              simp only [hinv])]
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg (by norm_num) (sq_nonneg _)]
        refine Finset.sum_le_sum fun j _ => ?_
        let i : Fin J := ⟨J - 1 - j.1, by omega⟩
        have hti0 : t i.castSucc = K - seq j.succ := by
          dsimp [t, i]; congr 2; ext; dsimp; omega
        have hti1 : t i.succ = K - seq j.castSucc := by
          dsimp [t, i]; congr 2; ext; dsimp; omega
        refine iSup_le fun N => iSup_le fun ⟨hN1, hN2, _⟩ => ?_
        have hNK : N ≤ K := hN2.le.trans (hseq.monotone (Fin.le_last _))
        have hseqjK : seq j.castSucc ≤ K := hN1.trans hNK
        have havgN : anisoDyadicAvg d N f x = finCondAvg (boxPart d K (K - N)) c ω := by
          have := anisoDyadicAvg_eq_finCondAvg_boxPart (Nat.sub_le K N) m (hfloc K m) ω hx
          rwa [Nat.sub_sub_self hNK] at this
        have havgS : anisoDyadicAvg d (seq j.castSucc) f x =
            finCondAvg (boxPart d K (t i.succ)) c ω := by
          rw [hti1]
          have := anisoDyadicAvg_eq_finCondAvg_boxPart (Nat.sub_le K (seq j.castSucc)) m
            (hfloc K m) ω hx
          rwa [Nat.sub_sub_self hseqjK] at this
        rw [havgN, havgS, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
          Real.rpow_two]
        refine ENNReal.ofReal_le_ofReal ?_
        have hmemN : K - N ∈ Finset.Icc (t i.castSucc) (t i.succ) := by
          rw [Finset.mem_Icc, hti0, hti1]
          have hsuccK : seq j.succ ≤ K := hseq.monotone (Fin.le_last _)
          exact ⟨by omega, by omega⟩
        have hmem1 : t i.succ ∈ Finset.Icc (t i.castSucc) (t i.succ) :=
          Finset.right_mem_Icc.mpr (ht Fin.castSucc_lt_succ).le
        let Ssup := Finset.sup' (Finset.Icc (t i.castSucc) (t i.succ))
          (Finset.nonempty_Icc.mpr (ht Fin.castSucc_lt_succ).le)
          (fun n => ‖finCondAvg (boxPart d K n) c ω -
            finCondAvg (boxPart d K (t i.castSucc)) c ω‖)
        have htri : ‖finCondAvg (boxPart d K (K - N)) c ω -
            finCondAvg (boxPart d K (t i.succ)) c ω‖ ≤ 2 * Ssup := by
          calc _ = ‖(finCondAvg (boxPart d K (K - N)) c ω -
                      finCondAvg (boxPart d K (t i.castSucc)) c ω) -
                    (finCondAvg (boxPart d K (t i.succ)) c ω -
                      finCondAvg (boxPart d K (t i.castSucc)) c ω)‖ := by ring_nf
            _ ≤ ‖finCondAvg (boxPart d K (K - N)) c ω -
                    finCondAvg (boxPart d K (t i.castSucc)) c ω‖ +
                  ‖finCondAvg (boxPart d K (t i.succ)) c ω -
                    finCondAvg (boxPart d K (t i.castSucc)) c ω‖ := norm_sub_le _ _
            _ ≤ Ssup + Ssup := add_le_add
                (Finset.le_sup' (f := fun n =>
                  ‖finCondAvg (boxPart d K n) c ω -
                    finCondAvg (boxPart d K (t i.castSucc)) c ω‖) hmemN)
                (Finset.le_sup' (f := fun n =>
                  ‖finCondAvg (boxPart d K n) c ω -
                    finCondAvg (boxPart d K (t i.castSucc)) c ω‖) hmem1)
            _ = 2 * Ssup := by ring
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        linarith [show (2 * Ssup) ^ 2 = 4 * Ssup ^ 2 by ring]
      have hosc_nn : 0 ≤ oscSq ω := Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc (∑ j : Fin J,
              ⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ (Set.univ : Set ℕ)),
                ENNReal.ofReal ‖anisoDyadicAvg d N f x - anisoDyadicAvg d (seq j.castSucc) f x‖ ^
                  (2 : ℝ)) ^ (1 / 2 : ℝ)
          ≤ ENNReal.ofReal (4 * oscSq ω) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow hsum_le (by norm_num)
        _ = ENNReal.ofReal ((4 * oscSq ω) ^ (1 / 2 : ℝ)) :=
            ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by norm_num) hosc_nn) (by norm_num)
        _ = ENNReal.ofReal (2 * oscSq ω ^ (1 / 2 : ℝ)) := by
            congr 1
            rw [Real.mul_rpow (by norm_num) hosc_nn,
              show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by
                rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
                norm_num]
    have hosc_nn : 0 ≤ oscSq ω := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc oscillationFunctional Set.univ J seq (fun k => anisoDyadicAvg d k f) x ^ p
        ≤ ENNReal.ofReal (2 * oscSq ω ^ (1 / 2 : ℝ)) ^ p := ENNReal.rpow_le_rpow hosc_le hp0.le
      _ = ENNReal.ofReal ((2 * oscSq ω ^ (1 / 2 : ℝ)) ^ p) :=
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hosc_nn _))
            hp0.le
      _ = ENNReal.ofReal ((2 : ℝ) ^ p * oscSq ω ^ (p / 2)) := by
          congr 1
          rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg hosc_nn _), ← Real.rpow_mul hosc_nn,
            one_div_mul_eq_div]
  rw [setLIntegral_anisoBox_eq_sum_subBoxCoord m]
  have hfin := finite_martingale_osc_forward_rpow_le (isFinPartition_boxPart d K)
    (boxPart_subset_succ d K) c K J t ht htK hp
  simp_rw [finCondAvg_boxPart_top] at hfin
  have hC_nn : 0 ≤ 4 * p * (1 + 2 * (p / (p - 1))) := by positivity
  calc ∑ ω : BoxSubIdx d K,
        ∫⁻ x in anisoBox d 0 (subBoxCoord d K m ω),
          oscillationFunctional Set.univ J seq (fun k => anisoDyadicAvg d k f) x ^ p
      ≤ ∑ ω : BoxSubIdx d K,
          ∫⁻ _x in anisoBox d 0 (subBoxCoord d K m ω),
            ENNReal.ofReal ((2 : ℝ) ^ p * oscSq ω ^ (p / 2)) :=
        Finset.sum_le_sum fun ω _ => setLIntegral_mono' (measurableSet_anisoBox d 0 _) (hcell ω)
    _ = ENNReal.ofReal ((2 : ℝ) ^ p * ∑ ω : BoxSubIdx d K, oscSq ω ^ (p / 2)) := by
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun ω _ =>
          mul_nonneg (by positivity)
            (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _)]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [setLIntegral_const, volume_anisoBox, mul_zero, pow_zero, ENNReal.ofReal_one, mul_one]
    _ ≤ ENNReal.ofReal ((8 * p * (1 + 2 * (p / (p - 1)))) ^ p *
          ∑ ω : BoxSubIdx d K, ‖c ω‖ ^ p) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc (2 : ℝ) ^ p * ∑ ω : BoxSubIdx d K, oscSq ω ^ (p / 2)
            ≤ (2 : ℝ) ^ p * ((4 * p * (1 + 2 * (p / (p - 1)))) ^ p *
                ∑ ω : BoxSubIdx d K, ‖c ω‖ ^ p) :=
              mul_le_mul_of_nonneg_left hfin (by positivity)
          _ = (8 * p * (1 + 2 * (p / (p - 1)))) ^ p * ∑ ω : BoxSubIdx d K, ‖c ω‖ ^ p := by
              rw [← mul_assoc, ← Real.mul_rpow zero_le_two hC_nn]; ring_nf
    _ = ENNReal.ofReal ((8 * p * (1 + 2 * (p / (p - 1)))) ^ p) *
          ∑ ω : BoxSubIdx d K, ENNReal.ofReal (‖c ω‖ ^ p) := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
          ENNReal.ofReal_sum_of_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _]
    _ ≤ ENNReal.ofReal ((8 * p * (1 + 2 * (p / (p - 1)))) ^ p) *
          ∫⁻ x in anisoBox d K m, ‖f x‖ₑ ^ p :=
        mul_le_mul_right
          (sum_norm_integral_subBoxCoord_rpow_le m hf_meas.eNorm.aemeasurable (by linarith)) _

end AnisoDyadicLift

end MeasureTheory.ContinuousPolyVar
