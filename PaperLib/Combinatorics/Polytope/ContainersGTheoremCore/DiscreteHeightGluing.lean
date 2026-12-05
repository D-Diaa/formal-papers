module

public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.VariationalEntropy
public import PaperLib.Combinatorics.Tiling.Lozenge.KasteleynCorrelation
public import PaperLib.Combinatorics.Tiling.Lozenge.Lattice
public import PaperLib.Combinatorics.Tiling.Lozenge.SurfaceTension
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.ENat.Lattice

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Discrete Height Gluing, Thurston Bijection, and Continuum Strict Slack

Discrete and continuum height-function gluing infrastructure for planar lozenge tilings under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Discrete asymmetric slope gauge and global McShane extension**: `discreteAsymGauge`, bridge
   to `asymmetricSlopeGauge`, characterizations of `IsDiscreteHeightOn` on `Set.univ` and lattice
   boxes, and unconstrained / clamped discrete McShane extension theorems.
2. **Domain-internal discrete heights and non-convex McShane extension**: `IsDomainHeight`,
   `DomainAdj`, `domainGraph`, directed shortest-path distance `domainAsymDist : ℕ∞`, and
   unconstrained / clamped McShane extension on arbitrary (possibly non-convex) `LozengeDomain`s.
3. **Thurston height-to-dimer bijection and patchwork cardinality bounds**: unique reconstruction
   `existsUnique_dimerCovering_of_isDomainHeight`, bijection `dimerCoveringEquivDomainHeight`,
   upper-bound cover restriction injectivity, and lower-bound clamped patchwork gluing.
4. **Continuum strict-slack lemmas at liquid differentiability points**: strict slack for
   `asymmetricSlopeGauge` globally and along open straight segments in any open domain `R`.
5. **Concrete witnesses**: Thurston bijection on `unitHexagonDomain` recovering both distinct
   dimer coverings, plus a concrete witness of discrete McShane extension.
-/

public section

namespace PaperLib.Combinatorics.LozengeTiling
open PaperLib _root_.Combinatorics.LozengeTiling

open Combinatorics.Grid Filter MeasureTheory Real Set SimpleGraph Topology

/-! ### 1. Discrete Asymmetric Gauge, Lattice Closure, and Global McShane Extension -/

/-- Integer asymmetric slope gauge `max 0 (max p.1 (p.1 - p.2))` on `ℤ × ℤ`. -/
def discreteAsymGauge (p : ℤ × ℤ) : ℤ := max 0 (max p.1 (p.1 - p.2))

theorem discreteAsymGauge_def (p : ℤ × ℤ) :
    discreteAsymGauge p = max 0 (max p.1 (p.1 - p.2)) := by rfl

@[simp, grind =] theorem discreteAsymGauge_zero : discreteAsymGauge (0 : ℤ × ℤ) = 0 := by
  simp [discreteAsymGauge_def]

theorem discreteAsymGauge_nonneg (p : ℤ × ℤ) : 0 ≤ discreteAsymGauge p := by
  rw [discreteAsymGauge_def]; exact le_max_left 0 _

theorem discreteAsymGauge_add_le (p q : ℤ × ℤ) :
    discreteAsymGauge (p + q) ≤ discreteAsymGauge p + discreteAsymGauge q := by
  simp only [discreteAsymGauge_def, Prod.fst_add, Prod.snd_add]; omega

@[simp, grind =] theorem discreteAsymGauge_one_zero : discreteAsymGauge (1, 0) = 1 := by
  simp [discreteAsymGauge_def]

@[simp, grind =] theorem discreteAsymGauge_zero_neg_one : discreteAsymGauge (0, -1) = 1 := by
  simp [discreteAsymGauge_def]

@[simp, grind =] theorem discreteAsymGauge_one_one : discreteAsymGauge (1, 1) = 1 := by
  simp [discreteAsymGauge_def]

@[simp, grind =] theorem discreteAsymGauge_neg_one_zero : discreteAsymGauge (-1, 0) = 0 := by
  simp [discreteAsymGauge_def]

@[simp, grind =] theorem discreteAsymGauge_zero_one : discreteAsymGauge (0, 1) = 0 := by
  simp [discreteAsymGauge_def]

@[simp, grind =] theorem discreteAsymGauge_neg_one_neg_one : discreteAsymGauge (-1, -1) = 0 := by
  simp [discreteAsymGauge_def]

/-- Exact bridge casting `discreteAsymGauge (u - v)` to `asymmetricSlopeGauge`. -/
theorem discreteAsymGauge_cast_eq_asymmetricSlopeGauge (u v : ℤ × ℤ) :
    ((discreteAsymGauge (u - v) : ℤ) : ℝ) =
      asymmetricSlopeGauge (toShiftedReal u - toShiftedReal v) := by
  rw [discreteAsymGauge_def, toShiftedReal_sub, asymmetricSlopeGauge_def]
  simp only [Prod.fst_sub, Prod.snd_sub, Int.cast_max, Int.cast_zero, Int.cast_sub]

/-- Pointwise maximum preserves `IsDiscreteHeightOn`. -/
theorem IsDiscreteHeightOn.max {V : Set (ℤ × ℤ)} {H₁ H₂ : (ℤ × ℤ) → ℤ}
    (h₁ : IsDiscreteHeightOn V H₁) (h₂ : IsDiscreteHeightOn V H₂) :
    IsDiscreteHeightOn V (fun v ↦ max (H₁ v) (H₂ v)) := by
  rw [isDiscreteHeightOn_iff] at h₁ h₂ ⊢
  intro v hv
  exact ⟨fun h ↦ by have := (h₁ v hv).1 h; have := (h₂ v hv).1 h; omega,
    fun h ↦ by have := (h₁ v hv).2.1 h; have := (h₂ v hv).2.1 h; omega,
    fun h ↦ by have := (h₁ v hv).2.2 h; have := (h₂ v hv).2.2 h; omega⟩

/-- Pointwise minimum preserves `IsDiscreteHeightOn`. -/
theorem IsDiscreteHeightOn.min {V : Set (ℤ × ℤ)} {H₁ H₂ : (ℤ × ℤ) → ℤ}
    (h₁ : IsDiscreteHeightOn V H₁) (h₂ : IsDiscreteHeightOn V H₂) :
    IsDiscreteHeightOn V (fun v ↦ min (H₁ v) (H₂ v)) := by
  rw [isDiscreteHeightOn_iff] at h₁ h₂ ⊢
  intro v hv
  exact ⟨fun h ↦ by have := (h₁ v hv).1 h; have := (h₂ v hv).1 h; omega,
    fun h ↦ by have := (h₁ v hv).2.1 h; have := (h₂ v hv).2.1 h; omega,
    fun h ↦ by have := (h₁ v hv).2.2 h; have := (h₂ v hv).2.2 h; omega⟩

private lemma isDiscreteHeightOn_of_adj_gauge {V : Set (ℤ × ℤ)} {H : (ℤ × ℤ) → ℤ}
    (hb : ∀ u ∈ V, ∀ v ∈ V, triangularLatticeGraph.Adj u v →
      H u - H v ≤ discreteAsymGauge (u - v)) : IsDiscreteHeightOn V H := by
  rw [isDiscreteHeightOn_iff]
  intro v hv
  have step : ∀ d : ℤ × ℤ, triangularNorm d = 1 →
      discreteAsymGauge d = 1 → discreteAsymGauge (-d) = 0 →
      v + d ∈ V → H (v + d) - H v = 0 ∨ H (v + d) - H v = 1 := fun d hn hd1 hd0 hvd ↦ by
    have hadj : triangularLatticeGraph.Adj (v + d) v := by
      rw [triangularLatticeGraph_adj, triangularDist_def, add_sub_cancel_left]; exact hn
    have h1 := hb (v + d) hvd v hv hadj; have h2 := hb v hv (v + d) hvd hadj.symm
    rw [add_sub_cancel_left, hd1] at h1; rw [sub_add_cancel_left, hd0] at h2; omega
  exact ⟨step (1, 0) (by decide) discreteAsymGauge_one_zero discreteAsymGauge_neg_one_zero,
    step (0, -1) (by decide) discreteAsymGauge_zero_neg_one discreteAsymGauge_zero_one,
    step (1, 1) (by decide) discreteAsymGauge_one_one discreteAsymGauge_neg_one_neg_one⟩

/-- Global characterization of discrete height functions on `ℤ × ℤ`. -/
theorem isDiscreteHeightOn_univ_iff_sub_le_discreteAsymGauge {H : (ℤ × ℤ) → ℤ} :
    IsDiscreteHeightOn Set.univ H ↔
      ∀ u v : ℤ × ℤ, H u - H v ≤ discreteAsymGauge (u - v) := by
  refine ⟨fun hH u v ↦ ?_, fun hb ↦ isDiscreteHeightOn_of_adj_gauge fun u _ v _ _ ↦ hb u v⟩
  have hreal := hH.sub_le_asymmetricSlopeGauge_univ u v
  rw [← discreteAsymGauge_cast_eq_asymmetricSlopeGauge] at hreal; exact_mod_cast hreal

private lemma discreteHeight_box_iter {a₁ b₁ a₂ b₂ : ℤ} {H : (ℤ × ℤ) → ℤ} {d : ℤ × ℤ} {c : ℤ}
    (hstep : ∀ p ∈ (Icc a₁ b₁ ×ˢ Icc a₂ b₂ : Set (ℤ × ℤ)), p + d ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂ →
      H (p + d) - H p ≤ c)
    (k : ℕ) (p : ℤ × ℤ) (hp : p ∈ (Icc a₁ b₁ ×ˢ Icc a₂ b₂ : Set (ℤ × ℤ)))
    (hpk : p + (k : ℤ) • d ∈ (Icc a₁ b₁ ×ˢ Icc a₂ b₂ : Set (ℤ × ℤ))) :
    H (p + (k : ℤ) • d) - H p ≤ (k : ℤ) * c := by
  have hseg : ∀ j : ℕ, j ≤ k → p + (j : ℤ) • d ∈ (Icc a₁ b₁ ×ˢ Icc a₂ b₂ : Set (ℤ × ℤ)) := by
    intro j hj
    rcases hp with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; rcases hpk with ⟨⟨k1, k2⟩, ⟨k3, k4⟩⟩
    simp only [Set.mem_prod, Set.mem_Icc, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at k1 k2 k3 k4 ⊢
    have hj0 : (0 : ℤ) ≤ j := Nat.cast_nonneg j
    have hjk : (j : ℤ) ≤ k := Nat.cast_le.mpr hj
    exact ⟨⟨by rcases le_or_gt d.1 0 with hd | hd <;> nlinarith,
            by rcases le_or_gt d.1 0 with hd | hd <;> nlinarith⟩,
           ⟨by rcases le_or_gt d.2 0 with hd | hd <;> nlinarith,
            by rcases le_or_gt d.2 0 with hd | hd <;> nlinarith⟩⟩
  induction k with
  | zero => simp
  | succ m ih =>
    have hsplit : p + ((m + 1 : ℕ) : ℤ) • d = (p + (m : ℤ) • d) + d := by
      push_cast; rw [add_smul, one_smul, add_assoc]
    rw [hsplit]
    have h1 := hstep _ (hseg m (Nat.le_succ m)) (hsplit ▸ hpk)
    have h2 := ih (hseg m (Nat.le_succ m)) (fun j hj ↦ hseg j (hj.trans (Nat.le_succ m)))
    push_cast; linarith

/-- On any coordinate lattice box `Icc a₁ b₁ ×ˢ Icc a₂ b₂`, `IsDiscreteHeightOn` is equivalent to
the pairwise `discreteAsymGauge` bound. -/
theorem isDiscreteHeightOn_box_iff_sub_le_discreteAsymGauge
    {a₁ b₁ a₂ b₂ : ℤ} {H : (ℤ × ℤ) → ℤ} :
    IsDiscreteHeightOn (Icc a₁ b₁ ×ˢ Icc a₂ b₂ : Set (ℤ × ℤ)) H ↔
      ∀ u ∈ (Icc a₁ b₁ ×ˢ Icc a₂ b₂ : Set (ℤ × ℤ)),
        ∀ v ∈ (Icc a₁ b₁ ×ˢ Icc a₂ b₂ : Set (ℤ × ℤ)),
          H u - H v ≤ discreteAsymGauge (u - v) := by
  set B : Set (ℤ × ℤ) := Icc a₁ b₁ ×ˢ Icc a₂ b₂
  refine ⟨fun hH u hu v hv ↦ ?_,
    fun hb ↦ isDiscreteHeightOn_of_adj_gauge fun u hu v hv _ ↦ hb u hu v hv⟩
  rw [isDiscreteHeightOn_iff] at hH
  have h10 : ∀ p ∈ B, p + (1, 0) ∈ B → H (p + (1, 0)) - H p ≤ 1 := fun p hp hpd ↦ by
    rcases (hH p hp).1 hpd with h | h <;> omega
  have h0m1 : ∀ p ∈ B, p + (0, -1) ∈ B → H (p + (0, -1)) - H p ≤ 1 := fun p hp hpd ↦ by
    rcases (hH p hp).2.1 hpd with h | h <;> omega
  have h11 : ∀ p ∈ B, p + (1, 1) ∈ B → H (p + (1, 1)) - H p ≤ 1 := fun p hp hpd ↦ by
    rcases (hH p hp).2.2 hpd with h | h <;> omega
  have hm10 : ∀ p ∈ B, p + (-1, 0) ∈ B → H (p + (-1, 0)) - H p ≤ 0 := fun p hp hpd ↦ by
    have ha : p + (-1, 0) + (1, 0) = p := by ext <;> simp
    have h := (hH _ hpd).1 (ha.symm ▸ hp); rw [ha] at h; rcases h with h | h <;> omega
  have h01 : ∀ p ∈ B, p + (0, 1) ∈ B → H (p + (0, 1)) - H p ≤ 0 := fun p hp hpd ↦ by
    have ha : p + (0, 1) + (0, -1) = p := by ext <;> simp
    have h := (hH _ hpd).2.1 (ha.symm ▸ hp); rw [ha] at h; rcases h with h | h <;> omega
  have hm1m1 : ∀ p ∈ B, p + (-1, -1) ∈ B → H (p + (-1, -1)) - H p ≤ 0 := fun p hp hpd ↦ by
    have ha : p + (-1, -1) + (1, 1) = p := by ext <;> simp
    have h := (hH _ hpd).2.2 (ha.symm ▸ hp); rw [ha] at h; rcases h with h | h <;> omega
  have two_seg : ∀ (d₁ d₂ : ℤ × ℤ) (c₁ c₂ : ℤ) (k₁ k₂ : ℕ),
      (∀ p ∈ B, p + d₁ ∈ B → H (p + d₁) - H p ≤ c₁) →
      (∀ p ∈ B, p + d₂ ∈ B → H (p + d₂) - H p ≤ c₂) →
      v + (k₁ : ℤ) • d₁ ∈ B → u = (v + (k₁ : ℤ) • d₁) + (k₂ : ℤ) • d₂ →
      H u - H v ≤ (k₁ : ℤ) * c₁ + (k₂ : ℤ) * c₂ := fun d₁ d₂ c₁ c₂ k₁ k₂ s1 s2 hm hu_eq ↦ by
    have t1 := discreteHeight_box_iter s1 k₁ v hv hm
    have t2 := discreteHeight_box_iter s2 k₂ (v + (k₁ : ℤ) • d₁) hm (hu_eq ▸ hu)
    rw [← hu_eq] at t2; linarith
  rcases hu with ⟨⟨hu1a, hu1b⟩, ⟨hu2a, hu2b⟩⟩; rcases hv with ⟨⟨hv1a, hv1b⟩, ⟨hv2a, hv2b⟩⟩
  set a : ℤ := u.1 - v.1; set b : ℤ := u.2 - v.2
  rw [discreteAsymGauge_def, Prod.fst_sub, Prod.snd_sub]
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · by_cases hab : b ≤ a
      · obtain ⟨k₁, hk₁⟩ := Int.eq_ofNat_of_zero_le hb
        obtain ⟨k₂, hk₂⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
        have := two_seg (1, 1) (1, 0) 1 1 k₁ k₂ h11 h10
          ⟨⟨by simp; omega, by simp; omega⟩, ⟨by simp; omega, by simp; omega⟩⟩
          (by ext <;> (simp; omega)); omega
      · obtain ⟨k₁, hk₁⟩ := Int.eq_ofNat_of_zero_le ha
        obtain ⟨k₂, hk₂⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b - a by omega)
        have := two_seg (1, 1) (0, 1) 1 0 k₁ k₂ h11 h01
          ⟨⟨by simp; omega, by simp; omega⟩, ⟨by simp; omega, by simp; omega⟩⟩
          (by ext <;> (simp; omega)); omega
    · obtain ⟨k₁, hk₁⟩ := Int.eq_ofNat_of_zero_le ha
      obtain ⟨k₂, hk₂⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -b by omega)
      have := two_seg (1, 0) (0, -1) 1 1 k₁ k₂ h10 h0m1
        ⟨⟨by simp; omega, by simp; omega⟩, ⟨by simp; omega, by simp; omega⟩⟩
        (by ext <;> (simp; omega)); omega
  · by_cases hb : 0 ≤ b
    · obtain ⟨k₁, hk₁⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -a by omega)
      obtain ⟨k₂, hk₂⟩ := Int.eq_ofNat_of_zero_le hb
      have := two_seg (-1, 0) (0, 1) 0 0 k₁ k₂ hm10 h01
        ⟨⟨by simp; omega, by simp; omega⟩, ⟨by simp; omega, by simp; omega⟩⟩
        (by ext <;> (simp; omega)); omega
    · by_cases hab : b ≤ a
      · obtain ⟨k₁, hk₁⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -a by omega)
        obtain ⟨k₂, hk₂⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
        have := two_seg (-1, -1) (0, -1) 0 1 k₁ k₂ hm1m1 h0m1
          ⟨⟨by simp; omega, by simp; omega⟩, ⟨by simp; omega, by simp; omega⟩⟩
          (by ext <;> (simp; omega)); omega
      · obtain ⟨k₁, hk₁⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -b by omega)
        obtain ⟨k₂, hk₂⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b - a by omega)
        have := two_seg (-1, -1) (-1, 0) 0 0 k₁ k₂ hm1m1 hm10
          ⟨⟨by simp; omega, by simp; omega⟩, ⟨by simp; omega, by simp; omega⟩⟩
          (by ext <;> (simp; omega)); omega

/-- **Discrete McShane extension theorem**: extends `g` from nonempty finite `S` to `Set.univ`. -/
theorem exists_isDiscreteHeightOn_univ_extending
    {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) {g : (ℤ × ℤ) → ℤ}
    (hg : ∀ u ∈ S, ∀ v ∈ S, g u - g v ≤ discreteAsymGauge (u - v)) :
    ∃ H : (ℤ × ℤ) → ℤ, IsDiscreteHeightOn Set.univ H ∧ ∀ u ∈ S, H u = g u := by
  let H : (ℤ × ℤ) → ℤ := fun x ↦ S.inf' hS (fun v ↦ g v + discreteAsymGauge (x - v))
  refine ⟨H, isDiscreteHeightOn_univ_iff_sub_le_discreteAsymGauge.mpr fun u w ↦ ?_, fun u hu ↦ ?_⟩
  · obtain ⟨v, hv, hvw⟩ := Finset.exists_mem_eq_inf' hS (fun v ↦ g v + discreteAsymGauge (w - v))
    have hu : H u ≤ g v + discreteAsymGauge (u - v) :=
      Finset.inf'_le (fun v ↦ g v + discreteAsymGauge (u - v)) hv
    have htri : discreteAsymGauge (u - v) ≤
        discreteAsymGauge (u - w) + discreteAsymGauge (w - v) := by
      rw [show u - v = (u - w) + (w - v) by abel]; exact discreteAsymGauge_add_le _ _
    have hHw : H w = g v + discreteAsymGauge (w - v) := hvw; omega
  · exact le_antisymm
      ((Finset.inf'_le (fun v ↦ g v + discreteAsymGauge (u - v)) hu).trans (by simp))
      (Finset.le_inf' hS _ fun v hv ↦ by have := hg u hu v hv; omega)

/-- **Clamped discrete McShane extension theorem**: extends `g` between `H_lo ≤ H_hi` on `ℤ × ℤ`. -/
theorem exists_isDiscreteHeightOn_univ_extending_between
    {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) {g H_lo H_hi : (ℤ × ℤ) → ℤ}
    (hg : ∀ u ∈ S, ∀ v ∈ S, g u - g v ≤ discreteAsymGauge (u - v))
    (hlo : IsDiscreteHeightOn Set.univ H_lo) (hhi : IsDiscreteHeightOn Set.univ H_hi)
    (hlohi : ∀ x : ℤ × ℤ, H_lo x ≤ H_hi x)
    (hbetween : ∀ u ∈ S, H_lo u ≤ g u ∧ g u ≤ H_hi u) :
    ∃ H : (ℤ × ℤ) → ℤ, IsDiscreteHeightOn Set.univ H ∧ (∀ u ∈ S, H u = g u) ∧
      ∀ x : ℤ × ℤ, H_lo x ≤ H x ∧ H x ≤ H_hi x := by
  obtain ⟨H₀, hH₀, hH₀_eq⟩ := exists_isDiscreteHeightOn_univ_extending hS hg
  refine ⟨fun x ↦ max (H_lo x) (min (H_hi x) (H₀ x)), hlo.max (hhi.min hH₀), fun u hu ↦ ?_,
    fun x ↦ ⟨le_max_left _ _, max_le (hlohi x) (min_le_left _ _)⟩⟩
  obtain ⟨h1, h2⟩ := hbetween u hu; dsimp only; rw [hH₀_eq u hu, min_eq_right h2, max_eq_right h1]

/-! ### 2. Domain-Internal Height Predicate, Directed Path Distance, and Non-Convex Extension -/

/-- Intrinsic discrete height predicate on a `LozengeDomain`: `H` satisfies `IsDiscreteHeightOn`
on every white triangle and every blue triangle of `D`. -/
def IsDomainHeight (D : LozengeDomain) (H : (ℤ × ℤ) → ℤ) : Prop :=
  (∀ w ∈ D.whiteTriangles, IsDiscreteHeightOn (whiteTriangleVertices w : Set (ℤ × ℤ)) H) ∧
  (∀ b ∈ D.blueTriangles, IsDiscreteHeightOn (blueTriangleVertices b : Set (ℤ × ℤ)) H)

@[grind =] theorem isDomainHeight_iff {D : LozengeDomain} {H : (ℤ × ℤ) → ℤ} :
    IsDomainHeight D H ↔
      (∀ w ∈ D.whiteTriangles, IsDiscreteHeightOn (whiteTriangleVertices w : Set (ℤ × ℤ)) H) ∧
      (∀ b ∈ D.blueTriangles, IsDiscreteHeightOn (blueTriangleVertices b : Set (ℤ × ℤ)) H) := by
  rfl

theorem IsDomainHeight.max {D : LozengeDomain} {H₁ H₂ : (ℤ × ℤ) → ℤ}
    (h₁ : IsDomainHeight D H₁) (h₂ : IsDomainHeight D H₂) :
    IsDomainHeight D (fun v ↦ max (H₁ v) (H₂ v)) :=
  ⟨fun w hw ↦ (h₁.1 w hw).max (h₂.1 w hw), fun b hb ↦ (h₁.2 b hb).max (h₂.2 b hb)⟩

theorem IsDomainHeight.min {D : LozengeDomain} {H₁ H₂ : (ℤ × ℤ) → ℤ}
    (h₁ : IsDomainHeight D H₁) (h₂ : IsDomainHeight D H₂) :
    IsDomainHeight D (fun v ↦ min (H₁ v) (H₂ v)) :=
  ⟨fun w hw ↦ (h₁.1 w hw).min (h₂.1 w hw), fun b hb ↦ (h₁.2 b hb).min (h₂.2 b hb)⟩

theorem isDomainHeight_of_isDiscreteHeightOn_vertices {D : LozengeDomain} {H : (ℤ × ℤ) → ℤ}
    (hH : IsDiscreteHeightOn (D.vertices : Set (ℤ × ℤ)) H) : IsDomainHeight D H :=
  ⟨fun _ hw ↦ hH.mono (Finset.coe_subset.mpr (D.subset_vertices_of_mem_white hw)),
    fun _ hb ↦ hH.mono (Finset.coe_subset.mpr (D.subset_vertices_of_mem_blue hb))⟩

/-- Domain edge adjacency: two distinct vertices belong to a common triangle of `D`. -/
def DomainAdj (D : LozengeDomain) (u v : ℤ × ℤ) : Prop :=
  u ≠ v ∧
    ((∃ w ∈ D.whiteTriangles, u ∈ whiteTriangleVertices w ∧ v ∈ whiteTriangleVertices w) ∨
      (∃ b ∈ D.blueTriangles, u ∈ blueTriangleVertices b ∧ v ∈ blueTriangleVertices b))

private lemma domainAdj_symm {D : LozengeDomain} {u v : ℤ × ℤ} (h : DomainAdj D u v) :
    DomainAdj D v u :=
  ⟨h.1.symm, h.2.imp (fun ⟨w, hw, hu, hv⟩ ↦ ⟨w, hw, hv, hu⟩)
    (fun ⟨b, hb, hu, hv⟩ ↦ ⟨b, hb, hv, hu⟩)⟩

private lemma domainAdj_triangularAdj {D : LozengeDomain} {u v : ℤ × ℤ} (h : DomainAdj D u v) :
    triangularLatticeGraph.Adj u v :=
  h.2.elim (fun ⟨_, _, hu, hv⟩ ↦ whiteTriangleVertices_pairwise_adj hu hv h.1)
    (fun ⟨_, _, hu, hv⟩ ↦ blueTriangleVertices_pairwise_adj hu hv h.1)

/-- Simple graph on `ℤ × ℤ` whose edges are the triangle edges of `D`. -/
def domainGraph (D : LozengeDomain) : SimpleGraph (ℤ × ℤ) where
  Adj := DomainAdj D
  symm := ⟨fun _ _ h ↦ domainAdj_symm h⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =] theorem domainGraph_adj (D : LozengeDomain) (u v : ℤ × ℤ) :
    (domainGraph D).Adj u v ↔ DomainAdj D u v := by rfl

/-- Characterization of `IsDomainHeight D H` via `discreteAsymGauge` across domain edges. -/
theorem isDomainHeight_iff_sub_le_discreteAsymGauge_of_domainAdj {D : LozengeDomain}
    {H : (ℤ × ℤ) → ℤ} :
    IsDomainHeight D H ↔
      ∀ u v : ℤ × ℤ, DomainAdj D u v → H u - H v ≤ discreteAsymGauge (u - v) := by
  constructor
  · intro hH u v hadj
    rcases hadj.2 with ⟨w, hw, hu, hv⟩ | ⟨b, hb, hu, hv⟩
    · have hr := (hH.1 w hw).sub_le_asymmetricSlopeGauge_of_adj (Finset.mem_coe.mpr hu)
        (Finset.mem_coe.mpr hv) (domainAdj_triangularAdj hadj)
      rw [← discreteAsymGauge_cast_eq_asymmetricSlopeGauge] at hr; exact_mod_cast hr
    · have hr := (hH.2 b hb).sub_le_asymmetricSlopeGauge_of_adj (Finset.mem_coe.mpr hu)
        (Finset.mem_coe.mpr hv) (domainAdj_triangularAdj hadj)
      rw [← discreteAsymGauge_cast_eq_asymmetricSlopeGauge] at hr; exact_mod_cast hr
  · intro hb
    exact ⟨fun w hw ↦ isDiscreteHeightOn_of_adj_gauge fun u hu v hv hadj ↦
        hb u v ⟨hadj.ne, Or.inl ⟨w, hw, Finset.mem_coe.mp hu, Finset.mem_coe.mp hv⟩⟩,
      fun b hb' ↦ isDiscreteHeightOn_of_adj_gauge fun u hu v hv hadj ↦
        hb u v ⟨hadj.ne, Or.inr ⟨b, hb', Finset.mem_coe.mp hu, Finset.mem_coe.mp hv⟩⟩⟩

private def walkAsymCost {D : LozengeDomain} : ∀ {v u : ℤ × ℤ}, (domainGraph D).Walk v u → ℕ
  | _, _, .nil => 0
  | x, _, .cons (v := y) _ q => (discreteAsymGauge (y - x)).toNat + walkAsymCost q

private lemma walkAsymCost_append {D : LozengeDomain} {v w u : ℤ × ℤ}
    (p : (domainGraph D).Walk v w) (q : (domainGraph D).Walk w u) :
    walkAsymCost (p.append q) = walkAsymCost p + walkAsymCost q := by
  induction p with
  | nil => simp [walkAsymCost]
  | cons _ _ ih => simp [walkAsymCost, ih, add_assoc]

private lemma discreteAsymGauge_le_walkAsymCost {D : LozengeDomain} {v u : ℤ × ℤ}
    (p : (domainGraph D).Walk v u) : discreteAsymGauge (u - v) ≤ (walkAsymCost p : ℤ) := by
  induction p with
  | nil => simp [walkAsymCost]
  | @cons x y z _ _ ih =>
    have hnn := discreteAsymGauge_nonneg (y - x)
    have htri : discreteAsymGauge (z - x) ≤
        discreteAsymGauge (z - y) + discreteAsymGauge (y - x) := by
      rw [show z - x = (z - y) + (y - x) by abel]; exact discreteAsymGauge_add_le _ _
    simp only [walkAsymCost, Nat.cast_add, Int.toNat_of_nonneg hnn]; omega

/-- Directed asymmetric shortest-path distance from `v` to `u` inside `D`. -/
noncomputable def domainAsymDist (D : LozengeDomain) (u v : ℤ × ℤ) : ℕ∞ :=
  ⨅ (p : (domainGraph D).Walk v u), (walkAsymCost p : ℕ∞)

@[simp, grind =] theorem domainAsymDist_self (D : LozengeDomain) (u : ℤ × ℤ) :
    domainAsymDist D u u = 0 :=
  le_antisymm ((iInf_le (fun p : (domainGraph D).Walk u u ↦ (walkAsymCost p : ℕ∞)) .nil).trans
    (by simp [walkAsymCost])) bot_le

theorem domainAsymDist_triangle (D : LozengeDomain) (u v w : ℤ × ℤ) :
    domainAsymDist D u w ≤ domainAsymDist D u v + domainAsymDist D v w := by
  simp only [domainAsymDist, ENat.iInf_add]
  refine le_iInf fun q ↦ ?_; rw [ENat.add_iInf]
  refine le_iInf fun p ↦ (iInf_le _ (p.append q)).trans ?_
  rw [walkAsymCost_append, Nat.cast_add, add_comm]

theorem discreteAsymGauge_le_domainAsymDist (D : LozengeDomain) (u v : ℤ × ℤ) :
    ((discreteAsymGauge (u - v)).toNat : ℕ∞) ≤ domainAsymDist D u v :=
  le_iInf fun p ↦ Nat.cast_le.mpr (Int.toNat_le.mpr (discreteAsymGauge_le_walkAsymCost p))

theorem domainAsymDist_le_of_domainAdj {D : LozengeDomain} {u v : ℤ × ℤ} (h : DomainAdj D u v) :
    domainAsymDist D u v ≤ ((discreteAsymGauge (u - v)).toNat : ℕ∞) := by
  let p : (domainGraph D).Walk v u := SimpleGraph.Walk.cons (domainAdj_symm h) .nil
  exact (iInf_le (fun r : (domainGraph D).Walk v u ↦ (walkAsymCost r : ℕ∞)) p).trans
    (by simp [p, walkAsymCost])

theorem domainAsymDist_ne_top_iff {D : LozengeDomain} {u v : ℤ × ℤ} :
    domainAsymDist D u v ≠ ⊤ ↔ (domainGraph D).Reachable v u := by
  refine ⟨fun hne ↦ by_contra fun hnr ↦ ?_, fun ⟨p⟩ ↦
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (iInf_le _ p)⟩
  have : IsEmpty ((domainGraph D).Walk v u) := ⟨fun p ↦ hnr ⟨p⟩⟩
  exact hne (by simp [domainAsymDist])

theorem IsDomainHeight.sub_le_of_domainAsymDist_eq {D : LozengeDomain} {H : (ℤ × ℤ) → ℤ}
    (hH : IsDomainHeight D H) {u v : ℤ × ℤ} {d : ℕ} (hd : domainAsymDist D u v = d) :
    H u - H v ≤ (d : ℤ) := by
  have hwalk : ∀ {v' u' : ℤ × ℤ} (p : (domainGraph D).Walk v' u'),
      H u' - H v' ≤ (walkAsymCost p : ℤ) := fun p ↦ by
    induction p with
    | nil => simp [walkAsymCost]
    | @cons x y z hxy _ ih =>
      have hstep := (isDomainHeight_iff_sub_le_discreteAsymGauge_of_domainAdj.mp hH) y x hxy.symm
      have hnn := discreteAsymGauge_nonneg (y - x)
      simp only [walkAsymCost, Nat.cast_add, Int.toNat_of_nonneg hnn]; omega
  have : Nonempty ((domainGraph D).Walk v u) :=
    ⟨(domainAsymDist_ne_top_iff.mp (hd ▸ ENat.natCast_ne_top d)).some⟩
  obtain ⟨p, hp⟩ := ENat.exists_eq_iInf (f := fun p : (domainGraph D).Walk v u ↦
    (walkAsymCost p : ℕ∞))
  simpa [Nat.cast_inj.mp (hp.trans hd)] using hwalk p

/-- Every vertex of a finite `LozengeDomain` is reachable in `domainGraph D` from a boundary
vertex. -/
theorem exists_boundary_reachable_in_domainGraph (D : LozengeDomain) {x : ℤ × ℤ}
    (hx : x ∈ D.vertices) : ∃ v ∈ D.boundaryVertices, (domainGraph D).Reachable v x := by
  classical
  by_contra hnone; push Not at hnone
  let S : Finset (ℤ × ℤ) :=
    D.vertices.filter fun u ↦ ∀ v ∈ D.boundaryVertices, ¬ (domainGraph D).Reachable v u
  obtain ⟨m, hmS, hmax⟩ := Finset.exists_max_image S Prod.fst ⟨x, Finset.mem_filter.mpr ⟨hx, hnone⟩⟩
  obtain ⟨hmV, hmNo⟩ := Finset.mem_filter.mp hmS
  have hint : D.IsInteriorVertex m := by_contra fun hnot ↦
    hmNo m (LozengeDomain.mem_boundaryVertices.mpr ⟨hmV, hnot⟩) (SimpleGraph.Reachable.refl m)
  have hm1_in_w : (m.1 + 1, m.2) ∈ whiteTriangleVertices m :=
    mem_whiteTriangleVertices.mpr (Or.inr (Or.inr rfl))
  have hadj : DomainAdj D m (m.1 + 1, m.2) :=
    ⟨by intro h; have := congrArg Prod.fst h; simp at this,
      Or.inl ⟨m, hint.1, mem_whiteTriangleVertices.mpr (Or.inr (Or.inl rfl)), hm1_in_w⟩⟩
  have hle := hmax (m.1 + 1, m.2) (Finset.mem_filter.mpr
    ⟨D.subset_vertices_of_mem_white hint.1 hm1_in_w,
      fun v hv hr ↦ hmNo v hv (hr.trans (SimpleGraph.Adj.reachable (domainAdj_symm hadj)))⟩)
  simp at hle

/-- **Non-convex domain McShane extension theorem**. -/
theorem exists_isDomainHeight_extending (D : LozengeDomain)
    {S : Finset (ℤ × ℤ)} {g : (ℤ × ℤ) → ℤ}
    (hreach : ∀ x ∈ D.vertices, ∃ v ∈ S, (domainGraph D).Reachable v x)
    (hg : ∀ u ∈ S, ∀ v ∈ S, ∀ d : ℕ, domainAsymDist D u v = d → g u - g v ≤ (d : ℤ)) :
    ∃ H : (ℤ × ℤ) → ℤ, IsDomainHeight D H ∧ ∀ u ∈ S, H u = g u := by
  classical
  let R : (ℤ × ℤ) → Finset (ℤ × ℤ) := fun x ↦ S.filter fun v ↦ (domainGraph D).Reachable v x
  let H : (ℤ × ℤ) → ℤ := fun x ↦
    if h : (R x).Nonempty then
      (R x).inf' h fun v ↦ g v + ((domainAsymDist D x v).toNat : ℤ)
    else g x
  have hR_ne : ∀ {x}, x ∈ D.vertices → (R x).Nonempty := fun hx ↦
    let ⟨v, hvS, hrv⟩ := hreach _ hx; ⟨v, Finset.mem_filter.mpr ⟨hvS, hrv⟩⟩
  refine ⟨H, isDomainHeight_iff_sub_le_discreteAsymGauge_of_domainAdj.mpr fun x y hadj ↦ ?_,
    fun u hu ↦ ?_⟩
  · have hxV : x ∈ D.vertices := hadj.2.elim
      (fun ⟨_, hw, hx, _⟩ ↦ D.subset_vertices_of_mem_white hw hx)
      (fun ⟨_, hb, hx, _⟩ ↦ D.subset_vertices_of_mem_blue hb hx)
    have hyV : y ∈ D.vertices := hadj.2.elim
      (fun ⟨_, hw, _, hy⟩ ↦ D.subset_vertices_of_mem_white hw hy)
      (fun ⟨_, hb, _, hy⟩ ↦ D.subset_vertices_of_mem_blue hb hy)
    have hRx := hR_ne hxV; have hRy := hR_ne hyV
    obtain ⟨v, hvRy, hvy⟩ := Finset.exists_mem_eq_inf' hRy
      (fun v ↦ g v + ((domainAsymDist D y v).toNat : ℤ))
    obtain ⟨hvS, hrvy⟩ := Finset.mem_filter.mp hvRy
    have hrvx : (domainGraph D).Reachable v x :=
      hrvy.trans (SimpleGraph.Adj.reachable (domainAdj_symm hadj))
    have hvRx : v ∈ R x := Finset.mem_filter.mpr ⟨hvS, hrvx⟩
    have hHx : H x = (R x).inf' hRx fun v ↦ g v + ((domainAsymDist D x v).toNat : ℤ) := by
      simp only [H, hRx, ↓reduceDIte]
    have hHy : H y = g v + ((domainAsymDist D y v).toNat : ℤ) := by
      simp only [H, hRy, ↓reduceDIte, hvy]
    have hx_le : H x ≤ g v + ((domainAsymDist D x v).toNat : ℤ) :=
      hHx ▸ Finset.inf'_le (fun v ↦ g v + ((domainAsymDist D x v).toNat : ℤ)) hvRx
    have htri_nat : (domainAsymDist D x v).toNat ≤
        (discreteAsymGauge (x - y)).toNat + (domainAsymDist D y v).toNat := by
      refine Nat.cast_le.mp (?_ : ((domainAsymDist D x v).toNat : ℕ∞) ≤
        (((discreteAsymGauge (x - y)).toNat + (domainAsymDist D y v).toNat : ℕ) : ℕ∞))
      rw [Nat.cast_add, ENat.natCast_toNat (domainAsymDist_ne_top_iff.mpr hrvx),
        ENat.natCast_toNat (domainAsymDist_ne_top_iff.mpr hrvy)]
      exact (domainAsymDist_triangle D x y v).trans
        (add_le_add (domainAsymDist_le_of_domainAdj hadj) le_rfl)
    have hnn := discreteAsymGauge_nonneg (x - y); omega
  · have huRu : u ∈ R u := Finset.mem_filter.mpr ⟨hu, SimpleGraph.Reachable.refl u⟩
    have hRu : (R u).Nonempty := ⟨u, huRu⟩
    have hHu : H u = (R u).inf' hRu fun v ↦ g v + ((domainAsymDist D u v).toNat : ℤ) := by
      simp only [H, hRu, ↓reduceDIte]
    rw [hHu]
    refine le_antisymm
      ((Finset.inf'_le (fun v ↦ g v + ((domainAsymDist D u v).toNat : ℤ)) huRu).trans (by simp))
      (Finset.le_inf' hRu _ fun v hvRu ↦ ?_)
    obtain ⟨hvS, hrvu⟩ := Finset.mem_filter.mp hvRu
    have hguv := hg u hu v hvS (domainAsymDist D u v).toNat
      (ENat.natCast_toNat (domainAsymDist_ne_top_iff.mpr hrvu)).symm
    omega

/-- Domain McShane extension whenever `D.boundaryVertices ⊆ S`. -/
theorem exists_isDomainHeight_extending_of_boundary_subset (D : LozengeDomain)
    {S : Finset (ℤ × ℤ)} {g : (ℤ × ℤ) → ℤ} (hbd : D.boundaryVertices ⊆ S)
    (hg : ∀ u ∈ S, ∀ v ∈ S, ∀ d : ℕ, domainAsymDist D u v = d → g u - g v ≤ (d : ℤ)) :
    ∃ H : (ℤ × ℤ) → ℤ, IsDomainHeight D H ∧ ∀ u ∈ S, H u = g u :=
  exists_isDomainHeight_extending D
    (fun _ hx ↦ let ⟨v, hv, hr⟩ := exists_boundary_reachable_in_domainGraph D hx; ⟨v, hbd hv, hr⟩)
    hg

/-- Euclidean specialization of `exists_isDomainHeight_extending_of_boundary_subset`. -/
theorem exists_isDomainHeight_extending_of_discreteAsymGauge (D : LozengeDomain)
    {S : Finset (ℤ × ℤ)} {g : (ℤ × ℤ) → ℤ} (hbd : D.boundaryVertices ⊆ S)
    (hg : ∀ u ∈ S, ∀ v ∈ S, g u - g v ≤ discreteAsymGauge (u - v)) :
    ∃ H : (ℤ × ℤ) → ℤ, IsDomainHeight D H ∧ ∀ u ∈ S, H u = g u := by
  refine exists_isDomainHeight_extending_of_boundary_subset D hbd fun u hu v hv d hd ↦ ?_
  have hnat : (discreteAsymGauge (u - v)).toNat ≤ d :=
    Nat.cast_le.mp (hd ▸ discreteAsymGauge_le_domainAsymDist D u v)
  have hnn := discreteAsymGauge_nonneg (u - v); have := hg u hu v hv; omega

/-- **Clamped non-convex domain McShane extension theorem**. -/
theorem exists_isDomainHeight_extending_between (D : LozengeDomain)
    {S : Finset (ℤ × ℤ)} {g H_lo H_hi : (ℤ × ℤ) → ℤ} (hbd : D.boundaryVertices ⊆ S)
    (hg : ∀ u ∈ S, ∀ v ∈ S, ∀ d : ℕ, domainAsymDist D u v = d → g u - g v ≤ (d : ℤ))
    (hlo : IsDomainHeight D H_lo) (hhi : IsDomainHeight D H_hi)
    (hlohi : ∀ x ∈ D.vertices, H_lo x ≤ H_hi x)
    (hbetween : ∀ u ∈ S, H_lo u ≤ g u ∧ g u ≤ H_hi u) :
    ∃ H : (ℤ × ℤ) → ℤ, IsDomainHeight D H ∧ (∀ u ∈ S, H u = g u) ∧
      ∀ x ∈ D.vertices, H_lo x ≤ H x ∧ H x ≤ H_hi x := by
  obtain ⟨H₀, hH₀, hH₀_eq⟩ := exists_isDomainHeight_extending_of_boundary_subset D hbd hg
  refine ⟨fun x ↦ max (H_lo x) (min (H_hi x) (H₀ x)), hlo.max (hhi.min hH₀), fun u hu ↦ ?_,
    fun x hx ↦ ⟨le_max_left _ _, max_le (hlohi x hx) (min_le_left _ _)⟩⟩
  obtain ⟨h1, h2⟩ := hbetween u hu; dsimp only; rw [hH₀_eq u hu, min_eq_right h2, max_eq_right h1]

/-! ### 3. Thurston Height-to-Dimer Bijection and Patchwork Cardinality Bounds -/

/-- Every height function compatible with a dimer covering `M` of `D` is an intrinsic domain
height on `D`. -/
theorem isDomainHeight_of_isHeightCompatible {D : LozengeDomain} {M : DimerCovering D}
    {H : (ℤ × ℤ) → ℤ} (h : D.IsHeightCompatible M H) : IsDomainHeight D H := by
  refine ⟨fun w hw ↦ (isDiscreteHeightOn_lozengeVertices_of_compatible (h ⟨w, hw⟩)).mono
      (Finset.coe_subset.mpr (by rw [lozengeVertices_def]; exact Finset.subset_union_left)),
    fun b hb ↦ ?_⟩
  let w := M.1.symm ⟨b, hb⟩
  have hmw : (M.1 w).1 = b := congrArg Subtype.val (M.1.apply_symm_apply ⟨b, hb⟩)
  have hc := isDiscreteHeightOn_lozengeVertices_of_compatible (h w)
  rw [hmw] at hc
  exact hc.mono (Finset.coe_subset.mpr
    (by rw [lozengeVertices_def]; exact Finset.subset_union_right))

/-- On an edge-closed `LozengeDomain`, height compatibility implies
`IsDiscreteHeightOn D.vertices H`. -/
theorem isDiscreteHeightOn_vertices_of_isHeightCompatible {D : LozengeDomain} {M : DimerCovering D}
    {H : (ℤ × ℤ) → ℤ} (h : D.IsHeightCompatible M H)
    (hedge : ∀ u ∈ D.vertices, ∀ v ∈ D.vertices,
      triangularLatticeGraph.Adj u v → DomainAdj D u v) :
    IsDiscreteHeightOn (D.vertices : Set (ℤ × ℤ)) H :=
  isDiscreteHeightOn_of_adj_gauge fun u hu v hv hadj ↦
    (isDomainHeight_iff_sub_le_discreteAsymGauge_of_domainAdj.mp
      (isDomainHeight_of_isHeightCompatible h)) u v
      (hedge u (Finset.mem_coe.mp hu) v (Finset.mem_coe.mp hv) hadj)

/-- Two height functions compatible with the same dimer covering `M` and agreeing on
`D.boundaryVertices` agree on all of `D.vertices`. -/
theorem eq_on_vertices_of_isHeightCompatible_of_eq_on_boundary {D : LozengeDomain}
    {M : DimerCovering D} {H₁ H₂ : (ℤ × ℤ) → ℤ}
    (h₁ : D.IsHeightCompatible M H₁) (h₂ : D.IsHeightCompatible M H₂)
    (hbd : ∀ v ∈ D.boundaryVertices, H₁ v = H₂ v) :
    ∀ v ∈ D.vertices, H₁ v = H₂ v := by
  by_contra hne; push Not at hne; obtain ⟨x, hxV, hxne⟩ := hne
  let S : Finset (ℤ × ℤ) := D.vertices.filter fun u ↦ H₁ u ≠ H₂ u
  obtain ⟨m, hmS, hmax⟩ := Finset.exists_max_image S Prod.fst ⟨x, Finset.mem_filter.mpr ⟨hxV, hxne⟩⟩
  obtain ⟨hmV, hmne⟩ := Finset.mem_filter.mp hmS
  have hint : D.IsInteriorVertex m := by_contra fun hnot ↦
    hmne (hbd m (LozengeDomain.mem_boundaryVertices.mpr ⟨hmV, hnot⟩))
  have hmw : m ∈ D.whiteTriangles := hint.1
  have hdiff : H₁ (m.1 + 1, m.2) - H₁ m = H₂ (m.1 + 1, m.2) - H₂ m := by
    rcases (isLozengeHeightCompatible_def m (M.1 ⟨m, hmw⟩).1 H₁).mp (h₁ ⟨m, hmw⟩) with
      ⟨hb1, _, h1, _⟩ | ⟨hb1, _, _, h1⟩ | ⟨hb1, _, _, h1⟩ <;>
    rcases (isLozengeHeightCompatible_def m (M.1 ⟨m, hmw⟩).1 H₂).mp (h₂ ⟨m, hmw⟩) with
      ⟨hb2, _, h2, _⟩ | ⟨hb2, _, _, h2⟩ | ⟨hb2, _, _, h2⟩ <;>
    first
    | omega
    | (rw [hb1] at hb2; have := congrArg Prod.fst hb2; have := congrArg Prod.snd hb2; omega)
  have hle := hmax (m.1 + 1, m.2) (Finset.mem_filter.mpr
    ⟨D.subset_vertices_of_mem_white hmw (mem_whiteTriangleVertices.mpr (Or.inr (Or.inr rfl))),
      by omega⟩)
  simp at hle

private def matchBlue (H : (ℤ × ℤ) → ℤ) (w : ℤ × ℤ) : ℤ × ℤ :=
  if H (w.1 + 1, w.2) = H w then w
  else if H (w.1, w.2 - 1) = H w then (w.1, w.2 - 1)
  else (w.1 - 1, w.2 - 1)

private def matchWhite (H : (ℤ × ℤ) → ℤ) (b : ℤ × ℤ) : ℤ × ℤ :=
  if H (b.1 + 1, b.2) = H b then b
  else if H (b.1 + 1, b.2 + 1) = H b + 1 then (b.1, b.2 + 1)
  else (b.1 + 1, b.2 + 1)

private lemma white_triangle_cases {w : ℤ × ℤ} {H : (ℤ × ℤ) → ℤ}
    (hw : IsDiscreteHeightOn (whiteTriangleVertices w : Set (ℤ × ℤ)) H) :
    (matchBlue H w = w ∧ H (w.1 + 1, w.2) = H w ∧ H (w.1, w.2 - 1) = H w) ∨
    (matchBlue H w = (w.1, w.2 - 1) ∧ H (w.1 + 1, w.2) = H w + 1 ∧ H (w.1, w.2 - 1) = H w) ∨
    (matchBlue H w = (w.1 - 1, w.2 - 1) ∧ H (w.1 + 1, w.2) = H w + 1 ∧
      H (w.1, w.2 - 1) = H w + 1) := by
  rw [isDiscreteHeightOn_iff] at hw
  have h0 : w ∈ (whiteTriangleVertices w : Set (ℤ × ℤ)) :=
    Finset.mem_coe.mpr (mem_whiteTriangleVertices.mpr (Or.inr (Or.inl rfl)))
  have h1 : (w.1 + 1, w.2) ∈ (whiteTriangleVertices w : Set (ℤ × ℤ)) :=
    Finset.mem_coe.mpr (mem_whiteTriangleVertices.mpr (Or.inr (Or.inr rfl)))
  have h2 : (w.1, w.2 - 1) ∈ (whiteTriangleVertices w : Set (ℤ × ℤ)) :=
    Finset.mem_coe.mpr (mem_whiteTriangleVertices.mpr (Or.inl rfl))
  have e1 : w + (1, 0) = (w.1 + 1, w.2) := by ext <;> simp
  have e2 : w + (0, -1) = (w.1, w.2 - 1) := by ext <;> simp [sub_eq_add_neg]
  have e3 : (w.1, w.2 - 1) + (1, 1) = (w.1 + 1, w.2) := by ext <;> simp
  have a := (hw w h0).1 (e1.symm ▸ h1); rw [e1] at a
  have b := (hw w h0).2.1 (e2.symm ▸ h2); rw [e2] at b
  have c := (hw (w.1, w.2 - 1) h2).2.2 (e3.symm ▸ h1); rw [e3] at c
  rcases a with ha | ha <;> rcases b with hb | hb
  · exact Or.inl ⟨by simp [matchBlue, show H (w.1 + 1, w.2) = H w by omega], by omega, by omega⟩
  · omega
  · exact Or.inr (Or.inl ⟨by simp [matchBlue, show H (w.1 + 1, w.2) ≠ H w by omega,
      show H (w.1, w.2 - 1) = H w by omega], by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by simp [matchBlue, show H (w.1 + 1, w.2) ≠ H w by omega,
      show H (w.1, w.2 - 1) ≠ H w by omega], by omega, by omega⟩)

private lemma blue_triangle_cases {b : ℤ × ℤ} {H : (ℤ × ℤ) → ℤ}
    (hb : IsDiscreteHeightOn (blueTriangleVertices b : Set (ℤ × ℤ)) H) :
    (matchWhite H b = b ∧ H (b.1 + 1, b.2) = H b ∧ H (b.1 + 1, b.2 + 1) = H b) ∨
    (matchWhite H b = (b.1, b.2 + 1) ∧ H (b.1 + 1, b.2) = H b + 1 ∧
      H (b.1 + 1, b.2 + 1) = H b + 1) ∨
    (matchWhite H b = (b.1 + 1, b.2 + 1) ∧ H (b.1 + 1, b.2) = H b + 1 ∧
      H (b.1 + 1, b.2 + 1) = H b) := by
  rw [isDiscreteHeightOn_iff] at hb
  have h0 : b ∈ (blueTriangleVertices b : Set (ℤ × ℤ)) :=
    Finset.mem_coe.mpr (mem_blueTriangleVertices.mpr (Or.inl rfl))
  have h1 : (b.1 + 1, b.2) ∈ (blueTriangleVertices b : Set (ℤ × ℤ)) :=
    Finset.mem_coe.mpr (mem_blueTriangleVertices.mpr (Or.inr (Or.inl rfl)))
  have h2 : (b.1 + 1, b.2 + 1) ∈ (blueTriangleVertices b : Set (ℤ × ℤ)) :=
    Finset.mem_coe.mpr (mem_blueTriangleVertices.mpr (Or.inr (Or.inr rfl)))
  have e1 : b + (1, 0) = (b.1 + 1, b.2) := by ext <;> simp
  have e2 : (b.1 + 1, b.2 + 1) + (0, -1) = (b.1 + 1, b.2) := by ext <;> simp
  have e3 : b + (1, 1) = (b.1 + 1, b.2 + 1) := by ext <;> simp
  have a := (hb b h0).1 (e1.symm ▸ h1); rw [e1] at a
  have c := (hb b h0).2.2 (e3.symm ▸ h2); rw [e3] at c
  have d := (hb (b.1 + 1, b.2 + 1) h2).2.1 (e2.symm ▸ h1); rw [e2] at d
  rcases a with ha | ha <;> rcases c with hc | hc
  · exact Or.inl ⟨by simp [matchWhite, show H (b.1 + 1, b.2) = H b by omega], by omega, by omega⟩
  · omega
  · exact Or.inr (Or.inr ⟨by simp [matchWhite, show H (b.1 + 1, b.2) ≠ H b by omega,
      show H (b.1 + 1, b.2 + 1) ≠ H b + 1 by omega], by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨by simp [matchWhite, show H (b.1 + 1, b.2) ≠ H b by omega,
      show H (b.1 + 1, b.2 + 1) = H b + 1 by omega], by omega, by omega⟩)

private lemma matchBlue_mem_blueTriangles {D : LozengeDomain} {M₀ : DimerCovering D}
    {H₀ H : (ℤ × ℤ) → ℤ} (hM₀ : D.IsHeightCompatible M₀ H₀)
    (hH : IsDomainHeight D H) (hbd : ∀ v ∈ D.boundaryVertices, H v = H₀ v)
    {w : ℤ × ℤ} (hw : w ∈ D.whiteTriangles) : matchBlue H w ∈ D.blueTriangles := by
  by_contra hnot
  have hc₀ := hM₀ ⟨w, hw⟩; have hmem₀ := (M₀.1 ⟨w, hw⟩).2
  rcases white_triangle_cases (hH.1 w hw) with ⟨hmb, h1, _⟩ | ⟨hmb, h1, h2⟩ | ⟨hmb, _, h2⟩
  · rw [hmb] at hnot
    have hu1 : w ∈ D.boundaryVertices := LozengeDomain.mem_boundaryVertices.mpr
      ⟨D.subset_vertices_of_mem_white hw (mem_whiteTriangleVertices.mpr (Or.inr (Or.inl rfl))),
        fun hi ↦ hnot hi.2.2.2.1⟩
    have hu2 : (w.1 + 1, w.2) ∈ D.boundaryVertices := LozengeDomain.mem_boundaryVertices.mpr
      ⟨D.subset_vertices_of_mem_white hw (mem_whiteTriangleVertices.mpr (Or.inr (Or.inr rfl))),
        fun hi ↦ hnot (by simpa using hi.2.2.2.2.1)⟩
    have hM0w := (isLozengeHeightCompatible_typeIII_iff hc₀).mpr (by rw [← hbd _ hu1, ← hbd _ hu2,
      h1])
    rw [hM0w] at hmem₀; exact hnot hmem₀
  · rw [hmb] at hnot
    have hu1 : (w.1, w.2 - 1) ∈ D.boundaryVertices := LozengeDomain.mem_boundaryVertices.mpr
      ⟨D.subset_vertices_of_mem_white hw (mem_whiteTriangleVertices.mpr (Or.inl rfl)),
        fun hi ↦ hnot hi.2.2.2.1⟩
    have hu2 : (w.1 + 1, w.2) ∈ D.boundaryVertices := LozengeDomain.mem_boundaryVertices.mpr
      ⟨D.subset_vertices_of_mem_white hw (mem_whiteTriangleVertices.mpr (Or.inr (Or.inr rfl))),
        fun hi ↦ hnot (by simpa using hi.2.2.2.2.2)⟩
    have hM0w := (isLozengeHeightCompatible_typeI_iff hc₀).mpr
      (by rw [← hbd _ hu1, ← hbd _ hu2]; omega)
    rw [hM0w] at hmem₀; exact hnot hmem₀
  · rw [hmb] at hnot
    have hu1 : (w.1, w.2 - 1) ∈ D.boundaryVertices := LozengeDomain.mem_boundaryVertices.mpr
      ⟨D.subset_vertices_of_mem_white hw (mem_whiteTriangleVertices.mpr (Or.inl rfl)),
        fun hi ↦ hnot hi.2.2.2.2.1⟩
    have hu2 : w ∈ D.boundaryVertices := LozengeDomain.mem_boundaryVertices.mpr
      ⟨D.subset_vertices_of_mem_white hw (mem_whiteTriangleVertices.mpr (Or.inr (Or.inl rfl))),
        fun hi ↦ hnot hi.2.2.2.2.2⟩
    have hM0w := (isLozengeHeightCompatible_typeII_iff hc₀).mpr
      (by rw [← hbd _ hu1, ← hbd _ hu2]; omega)
    rw [hM0w] at hmem₀; exact hnot hmem₀

private lemma lozenge_white_of_blue {w b : ℤ × ℤ} {H₀ : (ℤ × ℤ) → ℤ}
    (hc : IsLozengeHeightCompatible w b H₀) :
    (H₀ (b.1 + 1, b.2) = H₀ b → w = b) ∧
    (H₀ (b.1 + 1, b.2 + 1) = H₀ b + 1 → w = (b.1, b.2 + 1)) ∧
    (H₀ (b.1 + 1, b.2) - H₀ (b.1 + 1, b.2 + 1) = 1 → w = (b.1 + 1, b.2 + 1)) := by
  rcases w with ⟨wx, wy⟩; rcases b with ⟨bx, by_⟩
  rcases (isLozengeHeightCompatible_def (wx, wy) (bx, by_) H₀).mp hc with
    ⟨heq, a1, a2, a3⟩ | ⟨heq, a1, a2, a3⟩ | ⟨heq, a1, a2, a3⟩ <;>
    (simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩;
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      first | (ext <;> simp <;> omega) | (simp at a1 a2 a3 h; omega))

private lemma matchWhite_mem_whiteTriangles {D : LozengeDomain} {M₀ : DimerCovering D}
    {H₀ H : (ℤ × ℤ) → ℤ} (hM₀ : D.IsHeightCompatible M₀ H₀)
    (hH : IsDomainHeight D H) (hbd : ∀ v ∈ D.boundaryVertices, H v = H₀ v)
    {b : ℤ × ℤ} (hb : b ∈ D.blueTriangles) : matchWhite H b ∈ D.whiteTriangles := by
  by_contra hnot
  let w₀ := M₀.1.symm ⟨b, hb⟩
  have hmw₀ : (M₀.1 w₀).1 = b := congrArg Subtype.val (M₀.1.apply_symm_apply ⟨b, hb⟩)
  have hc₀ : IsLozengeHeightCompatible w₀.1 b H₀ := by rw [← hmw₀]; exact hM₀ w₀
  have ⟨hl1, hl2, hl3⟩ := lozenge_white_of_blue hc₀
  rcases blue_triangle_cases (hH.2 b hb) with ⟨hmw, h1, _⟩ | ⟨hmw, _, h2⟩ | ⟨hmw, h1, h2⟩
  · rw [hmw] at hnot
    have hu1 : b ∈ D.boundaryVertices := LozengeDomain.mem_boundaryVertices.mpr
      ⟨D.subset_vertices_of_mem_blue hb (mem_blueTriangleVertices.mpr (Or.inl rfl)),
        fun hi ↦ hnot hi.1⟩
    have hu2 : (b.1 + 1, b.2) ∈ D.boundaryVertices := LozengeDomain.mem_boundaryVertices.mpr
      ⟨D.subset_vertices_of_mem_blue hb (mem_blueTriangleVertices.mpr (Or.inr (Or.inl rfl))),
        fun hi ↦ hnot (by simpa using hi.2.2.1)⟩
    have hw := hl1 (by rw [← hbd _ hu1, ← hbd _ hu2, h1]); exact hnot (hw ▸ w₀.2)
  · rw [hmw] at hnot
    have hu1 : b ∈ D.boundaryVertices := LozengeDomain.mem_boundaryVertices.mpr
      ⟨D.subset_vertices_of_mem_blue hb (mem_blueTriangleVertices.mpr (Or.inl rfl)),
        fun hi ↦ hnot hi.2.1⟩
    have hu2 : (b.1 + 1, b.2 + 1) ∈ D.boundaryVertices := LozengeDomain.mem_boundaryVertices.mpr
      ⟨D.subset_vertices_of_mem_blue hb (mem_blueTriangleVertices.mpr (Or.inr (Or.inr rfl))),
        fun hi ↦ hnot (by simpa using hi.2.2.1)⟩
    have hw := hl2 (by rw [← hbd _ hu1, ← hbd _ hu2, h2]); exact hnot (hw ▸ w₀.2)
  · rw [hmw] at hnot
    have hu1 : (b.1 + 1, b.2) ∈ D.boundaryVertices := LozengeDomain.mem_boundaryVertices.mpr
      ⟨D.subset_vertices_of_mem_blue hb (mem_blueTriangleVertices.mpr (Or.inr (Or.inl rfl))),
        fun hi ↦ hnot hi.2.1⟩
    have hu2 : (b.1 + 1, b.2 + 1) ∈ D.boundaryVertices := LozengeDomain.mem_boundaryVertices.mpr
      ⟨D.subset_vertices_of_mem_blue hb (mem_blueTriangleVertices.mpr (Or.inr (Or.inr rfl))),
        fun hi ↦ hnot hi.1⟩
    have hw := hl3 (by rw [← hbd _ hu1, ← hbd _ hu2]; omega); exact hnot (hw ▸ w₀.2)

/-- **Thurston height-to-dimer reconstruction**: every intrinsic domain height `H` matching a
reference compatible height `H₀` on `D.boundaryVertices` determines a unique dimer covering. -/
theorem existsUnique_dimerCovering_of_isDomainHeight {D : LozengeDomain}
    {M₀ : DimerCovering D} {H₀ H : (ℤ × ℤ) → ℤ}
    (hM₀ : D.IsHeightCompatible M₀ H₀) (hH : IsDomainHeight D H)
    (hbd : ∀ v ∈ D.boundaryVertices, H v = H₀ v) :
    ∃! M : DimerCovering D, D.IsHeightCompatible M H := by
  have hmb_mem : ∀ w : D.whiteTriangles, matchBlue H w.1 ∈ D.blueTriangles := fun w ↦
    matchBlue_mem_blueTriangles hM₀ hH hbd w.2
  have hmw_mem : ∀ b : D.blueTriangles, matchWhite H b.1 ∈ D.whiteTriangles := fun b ↦
    matchWhite_mem_whiteTriangles hM₀ hH hbd b.2
  have hleft_compat : ∀ w : D.whiteTriangles,
      matchWhite H (matchBlue H w.1) = w.1 ∧ IsLozengeHeightCompatible w.1 (matchBlue H w.1) H := by
    rintro ⟨⟨wx, wy⟩, hw⟩; dsimp only
    have hb_cases := blue_triangle_cases (hH.2 _ (hmb_mem ⟨(wx, wy), hw⟩))
    rcases white_triangle_cases (hH.1 (wx, wy) hw) with
      ⟨hmb, h1, h2⟩ | ⟨hmb, h1, h2⟩ | ⟨hmb, h1, h2⟩
    · rw [hmb] at hb_cases ⊢; dsimp only at hb_cases h1 h2 ⊢
      rcases hb_cases with ⟨hw', _, b2⟩ | ⟨_, b1, _⟩ | ⟨_, b1, _⟩
      · exact ⟨hw', Or.inl ⟨rfl, h2, h1, b2⟩⟩
      · omega
      · omega
    · rw [hmb] at hb_cases ⊢; dsimp only at hb_cases h1 h2 ⊢
      simp only [sub_add_cancel] at hb_cases
      rcases hb_cases with ⟨_, _, b2⟩ | ⟨hw', b1, _⟩ | ⟨_, _, b2⟩
      · omega
      · exact ⟨hw', Or.inr (Or.inl ⟨rfl, h2, by dsimp only; omega, h1⟩)⟩
      · omega
    · rw [hmb] at hb_cases ⊢; dsimp only at hb_cases h1 h2 ⊢
      simp only [sub_add_cancel] at hb_cases
      rcases hb_cases with ⟨_, b1, b2⟩ | ⟨_, b1, b2⟩ | ⟨hw', _, b2⟩
      · omega
      · omega
      · exact ⟨hw', Or.inr (Or.inr ⟨rfl, by dsimp only; omega, h2, h1⟩)⟩
  have hright : ∀ b : D.blueTriangles, matchBlue H (matchWhite H b.1) = b.1 := by
    rintro ⟨⟨bx, by_⟩, hb⟩; dsimp only
    have hw_cases := white_triangle_cases (hH.1 _ (hmw_mem ⟨(bx, by_), hb⟩))
    rcases blue_triangle_cases (hH.2 (bx, by_) hb) with
      ⟨hmw, h1, _⟩ | ⟨hmw, _, h2⟩ | ⟨hmw, h1, h2⟩
    · rw [hmw] at hw_cases ⊢; dsimp only at hw_cases h1 ⊢
      rcases hw_cases with ⟨hb', _, _⟩ | ⟨_, a1, _⟩ | ⟨_, a1, _⟩
      · exact hb'
      · omega
      · omega
    · rw [hmw] at hw_cases ⊢; dsimp only at hw_cases h2 ⊢
      simp only [add_sub_cancel_right] at hw_cases
      rcases hw_cases with ⟨_, a1, a2⟩ | ⟨hb', _, _⟩ | ⟨_, a1, a2⟩
      · omega
      · exact hb'
      · omega
    · rw [hmw] at hw_cases ⊢; dsimp only at hw_cases h1 h2 ⊢
      simp only [add_sub_cancel_right] at hw_cases
      rcases hw_cases with ⟨_, _, a2⟩ | ⟨_, _, a2⟩ | ⟨hb', _, _⟩
      · omega
      · omega
      · exact hb'
  let e : D.whiteTriangles ≃ D.blueTriangles :=
    ⟨fun w ↦ ⟨matchBlue H w.1, hmb_mem w⟩, fun b ↦ ⟨matchWhite H b.1, hmw_mem b⟩,
      fun w ↦ Subtype.ext (hleft_compat w).1, fun b ↦ Subtype.ext (hright b)⟩
  refine ⟨⟨e, fun w ↦ (hleft_compat w).2.dualAdj⟩, fun w ↦ (hleft_compat w).2,
    fun M' hM' ↦ Subtype.ext (Equiv.ext fun w ↦ Subtype.ext ?_)⟩
  change (M'.1 w).1 = matchBlue H w.1
  rcases white_triangle_cases (hH.1 w.1 w.2) with ⟨hmb, h1, _⟩ | ⟨hmb, h1, h2⟩ | ⟨hmb, _, h2⟩
  · rw [hmb]; exact (isLozengeHeightCompatible_typeIII_iff (hM' w)).mpr h1
  · rw [hmb]; exact (isLozengeHeightCompatible_typeI_iff (hM' w)).mpr (by omega)
  · rw [hmb]; exact (isLozengeHeightCompatible_typeII_iff (hM' w)).mpr (by omega)

/-- Corollary of Thurston reconstruction for `IsDiscreteHeightOn D.vertices H`. -/
theorem existsUnique_dimerCovering_of_isDiscreteHeightOn {D : LozengeDomain}
    {M₀ : DimerCovering D} {H₀ H : (ℤ × ℤ) → ℤ}
    (hM₀ : D.IsHeightCompatible M₀ H₀)
    (hH : IsDiscreteHeightOn (D.vertices : Set (ℤ × ℤ)) H)
    (hbd : ∀ v ∈ D.boundaryVertices, H v = H₀ v) :
    ∃! M : DimerCovering D, D.IsHeightCompatible M H :=
  existsUnique_dimerCovering_of_isDomainHeight hM₀
    (isDomainHeight_of_isDiscreteHeightOn_vertices hH) hbd

private lemma isHeightCompatible_congr_on_vertices {D : LozengeDomain} {M : DimerCovering D}
    {H₁ H₂ : (ℤ × ℤ) → ℤ} (heq : ∀ v ∈ D.vertices, H₁ v = H₂ v)
    (h : D.IsHeightCompatible M H₁) : D.IsHeightCompatible M H₂ := by
  intro w
  have hw := fun u hu ↦ heq u (D.subset_vertices_of_mem_white w.2 hu)
  have hb := fun u hu ↦ heq u (D.subset_vertices_of_mem_blue (M.1 w).2 hu)
  have e0 := hw w.1 (mem_whiteTriangleVertices.mpr (Or.inr (Or.inl rfl)))
  have e1 := hw (w.1.1, w.1.2 - 1) (mem_whiteTriangleVertices.mpr (Or.inl rfl))
  have e2 := hw (w.1.1 + 1, w.1.2) (mem_whiteTriangleVertices.mpr (Or.inr (Or.inr rfl)))
  rcases (isLozengeHeightCompatible_def w.1 (M.1 w).1 H₁).mp (h w) with
    ⟨hbm, a1, a2, a3⟩ | ⟨hbm, a1, a2, a3⟩ | ⟨hbm, a1, a2, a3⟩
  · have e3 := hb (w.1.1 + 1, w.1.2 + 1)
      (by rw [hbm]; exact mem_blueTriangleVertices.mpr (Or.inr (Or.inr rfl)))
    exact Or.inl ⟨hbm, by omega, by omega, by omega⟩
  · have e3 := hb (w.1.1 + 1, w.1.2 - 1)
      (by rw [hbm]; exact mem_blueTriangleVertices.mpr (Or.inr (Or.inl rfl)))
    exact Or.inr (Or.inl ⟨hbm, by omega, by omega, by omega⟩)
  · have e3 := hb (w.1.1 - 1, w.1.2 - 1)
      (by rw [hbm]; exact mem_blueTriangleVertices.mpr (Or.inl rfl))
    exact Or.inr (Or.inr ⟨hbm, by omega, by omega, by omega⟩)

/-- Restricted domain height functions `f : D.vertices → ℤ` matching `h_disc` on
`D.boundaryVertices`. -/
def DomainHeightSet (D : LozengeDomain) (h_disc : (ℤ × ℤ) → ℤ) : Set (D.vertices → ℤ) :=
  {f | ∃ H : (ℤ × ℤ) → ℤ, (∀ v : D.vertices, H v.1 = f v) ∧
    IsDomainHeight D H ∧ ∀ v ∈ D.boundaryVertices, H v = h_disc v}

@[simp, grind =]
theorem mem_domainHeightSet {D : LozengeDomain} {h_disc : (ℤ × ℤ) → ℤ} {f : D.vertices → ℤ} :
    f ∈ DomainHeightSet D h_disc ↔
      ∃ H : (ℤ × ℤ) → ℤ, (∀ v : D.vertices, H v.1 = f v) ∧
        IsDomainHeight D H ∧ ∀ v ∈ D.boundaryVertices, H v = h_disc v := by rfl

/-- Explicit Thurston bijection `DimerCovering D ≃ DomainHeightSet D h_disc`. -/
noncomputable def dimerCoveringEquivDomainHeight {D : LozengeDomain} {h_disc : (ℤ × ℤ) → ℤ}
    (htil : D.IsTileable)
    (hcompat : ∀ M : DimerCovering D,
      ∃ H : (ℤ × ℤ) → ℤ, D.IsHeightCompatible M H ∧ ∀ v ∈ D.boundaryVertices, H v = h_disc v) :
    DimerCovering D ≃ DomainHeightSet D h_disc := by
  classical
  let M₀ : DimerCovering D := htil.some
  have hM₀_spec := (hcompat M₀).choose_spec
  let toFun : DimerCovering D → DomainHeightSet D h_disc := fun M ↦
    ⟨fun v ↦ (hcompat M).choose v.1, ⟨(hcompat M).choose, fun _ ↦ rfl,
      isDomainHeight_of_isHeightCompatible (hcompat M).choose_spec.1, (hcompat M).choose_spec.2⟩⟩
  let invFun : DomainHeightSet D h_disc → DimerCovering D := fun f ↦
    (existsUnique_dimerCovering_of_isDomainHeight hM₀_spec.1 f.2.choose_spec.2.1
      (fun v hv ↦ (f.2.choose_spec.2.2 v hv).trans (hM₀_spec.2 v hv).symm)).choose
  refine ⟨toFun, invFun, fun M ↦ ?_, fun f ↦ Subtype.ext (funext fun v ↦ ?_)⟩
  · have huniq := existsUnique_dimerCovering_of_isDomainHeight hM₀_spec.1
      (toFun M).2.choose_spec.2.1
      (fun v hv ↦ ((toFun M).2.choose_spec.2.2 v hv).trans (hM₀_spec.2 v hv).symm)
    exact huniq.unique huniq.choose_spec.1 (isHeightCompatible_congr_on_vertices
      (fun v hv ↦ ((toFun M).2.choose_spec.1 ⟨v, hv⟩).symm) (hcompat M).choose_spec.1)
  · have hf := f.2.choose_spec
    have huniq := existsUnique_dimerCovering_of_isDomainHeight hM₀_spec.1 hf.2.1
      (fun u hu ↦ (hf.2.2 u hu).trans (hM₀_spec.2 u hu).symm)
    have hM_spec := (hcompat (invFun f)).choose_spec
    exact (eq_on_vertices_of_isHeightCompatible_of_eq_on_boundary hM_spec.1 huniq.choose_spec.1
      (fun u hu ↦ (hM_spec.2 u hu).trans (hf.2.2 u hu).symm) v.1 v.2).trans (hf.1 v)

/-- Cardinality equality between dimer coverings and domain height functions matching `h_disc`. -/
theorem card_dimerCovering_eq_natCard_domainHeightSet {D : LozengeDomain} {h_disc : (ℤ × ℤ) → ℤ}
    (htil : D.IsTileable)
    (hcompat : ∀ M : DimerCovering D,
      ∃ H : (ℤ × ℤ) → ℤ, D.IsHeightCompatible M H ∧ ∀ v ∈ D.boundaryVertices, H v = h_disc v) :
    Fintype.card (DimerCovering D) = Nat.card (DomainHeightSet D h_disc) := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (dimerCoveringEquivDomainHeight htil hcompat)

/-- **Upper-bound cover restriction injectivity**: restricting canonical heights to any cover
`U : ι → Finset (ℤ × ℤ)` of `D.vertices` is injective on `DimerCovering D`. -/
theorem injective_height_restrict_of_cover {ι : Type*} {D : LozengeDomain}
    {h_disc : (ℤ × ℤ) → ℤ} (htil : D.IsTileable)
    (hcompat : ∀ M : DimerCovering D,
      ∃ H : (ℤ × ℤ) → ℤ, D.IsHeightCompatible M H ∧ ∀ v ∈ D.boundaryVertices, H v = h_disc v)
    (U : ι → Finset (ℤ × ℤ)) (hU_sub : ∀ i, U i ⊆ D.vertices)
    (hcover : ∀ v ∈ D.vertices, ∃ i, v ∈ U i) :
    Function.Injective (fun (M : DimerCovering D) (i : ι) (v : U i) ↦
      (dimerCoveringEquivDomainHeight htil hcompat M).1 ⟨v.1, hU_sub i v.2⟩) := by
  intro M₁ M₂ heq
  apply (dimerCoveringEquivDomainHeight htil hcompat).injective
  apply Subtype.ext; ext ⟨v, hv⟩
  obtain ⟨i, hvi⟩ := hcover v hv
  exact congrFun (congrFun heq i) ⟨v, hvi⟩

/-- **Lower-bound patchwork gluing (clamped)**: gluing compatible patch-height families `ℱ i` on
`B i ⊆ D.vertices` between `H_lo ≤ H_hi` embeds `∏ i, (ℱ i).card` into clamped dimer coverings. -/
theorem card_pi_le_card_dimerCovering_clamped {ι : Type*} [Fintype ι]
    {D : LozengeDomain} {M₀ : DimerCovering D} {H₀ h_disc H_lo H_hi : (ℤ × ℤ) → ℤ}
    (hM₀ : D.IsHeightCompatible M₀ H₀) (hbd₀ : ∀ v ∈ D.boundaryVertices, H₀ v = h_disc v)
    (hlo : IsDomainHeight D H_lo) (hhi : IsDomainHeight D H_hi)
    (hlohi : ∀ x ∈ D.vertices, H_lo x ≤ H_hi x)
    (hbd_bet : ∀ v ∈ D.boundaryVertices, H_lo v ≤ h_disc v ∧ h_disc v ≤ H_hi v)
    (B : ι → Finset (ℤ × ℤ)) (hB_sub : ∀ i, B i ⊆ D.vertices)
    (ℱ : ∀ i, Finset (B i → ℤ))
    (hℱ_bet : ∀ i, ∀ f ∈ ℱ i, ∀ v : B i, H_lo v.1 ≤ f v ∧ f v ≤ H_hi v.1)
    (hglue : ∀ (F : ∀ i, {f // f ∈ ℱ i}),
      let S : Finset (ℤ × ℤ) := D.boundaryVertices ∪ Finset.univ.biUnion B
      ∃ g : (ℤ × ℤ) → ℤ,
        (∀ v ∈ D.boundaryVertices, g v = h_disc v) ∧
        (∀ i (v : B i), g v.1 = (F i).1 v) ∧
        (∀ u ∈ S, ∀ v ∈ S, ∀ d : ℕ, domainAsymDist D u v = d → g u - g v ≤ (d : ℤ))) :
    ∏ i : ι, (ℱ i).card ≤
      Nat.card {M : DimerCovering D // ∃ H : (ℤ × ℤ) → ℤ,
        D.IsHeightCompatible M H ∧ (∀ v ∈ D.boundaryVertices, H v = h_disc v) ∧
        ∀ x ∈ D.vertices, H_lo x ≤ H x ∧ H x ≤ H_hi x} := by
  classical
  let S : Finset (ℤ × ℤ) := D.boundaryVertices ∪ Finset.univ.biUnion B
  have hbdS : D.boundaryVertices ⊆ S := Finset.subset_union_left
  have hBiS : ∀ i, B i ⊆ S := fun i ↦
    (Finset.subset_biUnion_of_mem B (Finset.mem_univ i)).trans Finset.subset_union_right
  have hex : ∀ (F : ∀ i, {f // f ∈ ℱ i}),
      ∃ M : DimerCovering D, ∃ H : (ℤ × ℤ) → ℤ, D.IsHeightCompatible M H ∧
        (∀ v ∈ D.boundaryVertices, H v = h_disc v) ∧ (∀ i (v : B i), H v.1 = (F i).1 v) ∧
        (∀ x ∈ D.vertices, H_lo x ≤ H x ∧ H x ≤ H_hi x) := fun F ↦ by
    obtain ⟨g, hg_bd, hg_B, hg_dist⟩ := hglue F
    have hbet : ∀ u ∈ S, H_lo u ≤ g u ∧ g u ≤ H_hi u := fun u hu ↦ by
      rcases Finset.mem_union.mp hu with hub | huB
      · rw [hg_bd u hub]; exact hbd_bet u hub
      · obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp huB
        rw [hg_B i ⟨u, hui⟩]; exact hℱ_bet i (F i).1 (F i).2 ⟨u, hui⟩
    obtain ⟨H, hH_dom, hH_eq, hH_bet⟩ :=
      exists_isDomainHeight_extending_between D hbdS hg_dist hlo hhi hlohi hbet
    have hH_bd : ∀ v ∈ D.boundaryVertices, H v = h_disc v := fun v hv ↦
      (hH_eq v (hbdS hv)).trans (hg_bd v hv)
    obtain ⟨M, hMH, _⟩ := existsUnique_dimerCovering_of_isDomainHeight hM₀ hH_dom
      (fun v hv ↦ (hH_bd v hv).trans (hbd₀ v hv).symm)
    exact ⟨M, H, hMH, hH_bd, fun i v ↦ (hH_eq v.1 (hBiS i v.2)).trans (hg_B i v), hH_bet⟩
  let Target := {M : DimerCovering D // ∃ H : (ℤ × ℤ) → ℤ,
    D.IsHeightCompatible M H ∧ (∀ v ∈ D.boundaryVertices, H v = h_disc v) ∧
    ∀ x ∈ D.vertices, H_lo x ≤ H x ∧ H x ≤ H_hi x}
  let Φ : (∀ i, {f // f ∈ ℱ i}) → Target := fun F ↦
    ⟨(hex F).choose, (hex F).choose_spec.choose, (hex F).choose_spec.choose_spec.1,
      (hex F).choose_spec.choose_spec.2.1, (hex F).choose_spec.choose_spec.2.2.2⟩
  have hΦ_inj : Function.Injective Φ := fun F₁ F₂ hF ↦ by
    have hM_eq : (hex F₁).choose = (hex F₂).choose := congrArg Subtype.val hF
    have h1 := (hex F₁).choose_spec.choose_spec; have h2 := (hex F₂).choose_spec.choose_spec
    have h2' : D.IsHeightCompatible (hex F₁).choose (hex F₂).choose_spec.choose := by
      rw [hM_eq]; exact h2.1
    have heqV := eq_on_vertices_of_isHeightCompatible_of_eq_on_boundary h1.1 h2'
      (fun v hv ↦ (h1.2.1 v hv).trans (h2.2.1 v hv).symm)
    funext i; apply Subtype.ext; funext v
    rw [← h1.2.2.1 i v, ← h2.2.2.1 i v]; exact heqV v.1 (hB_sub i v.2)
  have hcard_le := Nat.card_le_card_of_injective Φ hΦ_inj
  have hcard_pi : Nat.card (∀ i, {f // f ∈ ℱ i}) = ∏ i : ι, (ℱ i).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_pi]
    exact Finset.prod_congr rfl fun i _ ↦ Fintype.card_coe (ℱ i)
  exact hcard_pi ▸ hcard_le

/-! ### 4. Continuum Strict-Slack Lemmas at Liquid Differentiability Points -/

/-- Positive homogeneity of `asymmetricSlopeGauge`. -/
theorem asymmetricSlopeGauge_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (v : ℝ × ℝ) :
    asymmetricSlopeGauge (c • v) = c * asymmetricSlopeGauge v := by
  simp only [asymmetricSlopeGauge_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← mul_sub,
    mul_max_of_nonneg _ _ hc, mul_zero]

/-- Subadditivity of `asymmetricSlopeGauge`. -/
theorem asymmetricSlopeGauge_add_le (u v : ℝ × ℝ) :
    asymmetricSlopeGauge (u + v) ≤ asymmetricSlopeGauge u + asymmetricSlopeGauge v := by
  simp only [asymmetricSlopeGauge_def, Prod.fst_add, Prod.snd_add]
  have hu0 : (0 : ℝ) ≤ max 0 (max u.1 (u.1 - u.2)) := le_max_left _ _
  have hu1 : u.1 ≤ max 0 (max u.1 (u.1 - u.2)) := (le_max_left _ _).trans (le_max_right _ _)
  have hu2 : u.1 - u.2 ≤ max 0 (max u.1 (u.1 - u.2)) := (le_max_right _ _).trans (le_max_right _ _)
  have hv0 : (0 : ℝ) ≤ max 0 (max v.1 (v.1 - v.2)) := le_max_left _ _
  have hv1 : v.1 ≤ max 0 (max v.1 (v.1 - v.2)) := (le_max_left _ _).trans (le_max_right _ _)
  have hv2 : v.1 - v.2 ≤ max 0 (max v.1 (v.1 - v.2)) := (le_max_right _ _).trans (le_max_right _ _)
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

/-- Strict support inequality in `liquidSlopeTriangle`: for every `p ∈ liquidSlopeTriangle` and
every nonzero `v ≠ 0`, `p.1 * v.1 + p.2 * v.2 < asymmetricSlopeGauge v`. -/
theorem inner_lt_asymmetricSlopeGauge_of_mem_liquidSlopeTriangle
    {p : ℝ × ℝ} (hp : p ∈ liquidSlopeTriangle) {v : ℝ × ℝ} (hv : v ≠ 0) :
    p.1 * v.1 + p.2 * v.2 < asymmetricSlopeGauge v := by
  rcases hp with ⟨hs0, hs1, _, ht0, hst⟩
  have hle := inner_le_asymmetricSlopeGauge
    (liquidSlopeTriangle_subset_closedSlopeTriangle ⟨hs0, hs1, by linarith, ht0, hst⟩) v
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  set M := asymmetricSlopeGauge v
  have hM0 : 0 ≤ M := asymmetricSlopeGauge_nonneg v
  have hv1 : v.1 ≤ M := (le_max_left _ _).trans (le_max_right 0 _)
  have hv12 : v.1 - v.2 ≤ M := (le_max_right _ _).trans (le_max_right 0 _)
  have hsum : (1 - p.1) * M + (p.1 + p.2) * (M - v.1) + (-p.2) * (M - (v.1 - v.2)) = 0 := by
    linarith
  have hM_zero : M = 0 := by nlinarith
  exact hv (Prod.ext (by change v.1 = 0; nlinarith) (by change v.2 = 0; nlinarith))

private lemma ae_differentiableAt_and_grad_of_isAdmissible {R : Set (ℝ × ℝ)} (hopen : IsOpen R)
    {H : (ℝ × ℝ) → ℝ} (hH : IsAdmissibleHeight R H) :
    ∀ᵐ u ∂(volume.restrict R), DifferentiableAt ℝ H u ∧ gradientPair H u ∈ closedSlopeTriangle := by
  have hlip : LipschitzOnWith 2 H (closure R) :=
    LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      exact_mod_cast (hH.1 u hu v hv).trans (triangularRealNorm_le_two_mul_norm (u - v))
  obtain ⟨G, hG_lip, hHG⟩ := hlip.extend_real
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  filter_upwards [ae_restrict_of_ae (hG_lip.ae_differentiableAt_of_real (μ := volume)),
    ae_restrict_mem hopen.measurableSet, hH.2] with u hdiff hu hgrad
  exact ⟨(Filter.EventuallyEq.differentiableAt_iff (by
    filter_upwards [hopen.mem_nhds hu] with x hx; exact hHG (subset_closure hx))).mpr hdiff, hgrad⟩

private lemma fderiv_apply_eq_inner_gradientPair {H : (ℝ × ℝ) → ℝ} {z : ℝ × ℝ} (d : ℝ × ℝ) :
    fderiv ℝ H z d = (gradientPair H z).1 * d.1 + (gradientPair H z).2 * d.2 := by
  have hd : d = d.1 • ((1 : ℝ), (0 : ℝ)) + d.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hd]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, gradientPair_fst, gradientPair_snd]
  ring

/-- Along any closed straight segment in an open region `R`, an admissible height `H` satisfies
`H u - H v ≤ asymmetricSlopeGauge (u - v)`. -/
theorem IsAdmissibleHeight.sub_le_asymmetricSlopeGauge_of_segment
    {R : Set (ℝ × ℝ)} (hopen : IsOpen R) {H : (ℝ × ℝ) → ℝ} (hH : IsAdmissibleHeight R H)
    {u v : ℝ × ℝ} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, v + t • (u - v) ∈ R) :
    H u - H v ≤ asymmetricSlopeGauge (u - v) := by
  set d : ℝ × ℝ := u - v; let γ : ℝ → ℝ × ℝ := fun t ↦ v + t • d
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨r, hr_pos, hr_sub⟩ := (isCompact_Icc.image hγ_cont).exists_thickening_subset_open hopen
    (by rintro _ ⟨t, ht, rfl⟩; exact hseg t ht)
  have hr_tube : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Metric.ball (0 : ℝ × ℝ) r, γ t + y ∈ R :=
    fun t ht y hy ↦ hr_sub (Metric.mem_thickening_iff.mpr
      ⟨γ t, ⟨t, ht, rfl⟩, by simpa [dist_eq_norm] using Metric.mem_ball.mp hy⟩)
  let Bad : Set (ℝ × ℝ) :=
    R ∩ {x | ¬ (DifferentiableAt ℝ H x ∧ gradientPair H x ∈ closedSlopeTriangle)}
  have hBad_null : volume Bad = 0 := by
    have h1 := ae_iff.mp (ae_differentiableAt_and_grad_of_isAdmissible hopen hH)
    rw [Measure.restrict_apply' hopen.measurableSet, Set.inter_comm] at h1; exact h1
  obtain ⟨Bad', hBad_sub, hBad'_meas, hBad'_null⟩ := exists_measurable_superset_of_null hBad_null
  have hcont_add : Continuous (fun p : ℝ × (ℝ × ℝ) ↦ γ p.1 + p.2) :=
    (hγ_cont.comp continuous_fst).add continuous_snd
  have hprod_ae : ∀ᵐ p ∂((volume.restrict (Icc (0 : ℝ) 1)).prod (volume : Measure (ℝ × ℝ))),
      γ p.1 + p.2 ∉ Bad' :=
    (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × (ℝ × ℝ) ↦ γ p.1 + p.2 ∉ Bad')
      (hBad'_meas.preimage hcont_add.measurable).compl).mpr <| by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t _
      have hshift : volume ((fun y ↦ γ t + y) ⁻¹' Bad') = 0 := by
        have : (volume : Measure (ℝ × ℝ)).IsAddLeftInvariant := by
          rw [Measure.volume_eq_prod]; infer_instance
        rw [(measurePreserving_add_left (volume : Measure (ℝ × ℝ)) (γ t)).measure_preimage
          hBad'_meas.nullMeasurableSet]
        exact hBad'_null
      exact ae_iff.mpr (by simpa [Set.preimage] using hshift)
  have hae_y : ∀ᵐ y : ℝ × ℝ ∂volume, ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
      γ t + y ∉ Bad' :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod_ae)
  have hlip_H : LipschitzOnWith 2 H (closure R) :=
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      exact_mod_cast (hH.1 a ha b hb).trans (triangularRealNorm_le_two_mul_norm (a - b))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ : ℝ := min r (ε / 4); have hδ_pos : 0 < δ := lt_min hr_pos (by linarith)
  have hex_y : ∃ y ∈ Metric.ball (0 : ℝ × ℝ) δ,
      ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), γ t + y ∉ Bad' := by
    by_contra hnone
    have hsub : Metric.ball (0 : ℝ × ℝ) δ ⊆
        {y | ¬ ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), γ t + y ∉ Bad'} := fun y hy hy_ae ↦
      hnone ⟨y, hy, hy_ae⟩
    exact (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hδ_pos⟩).ne'
      (measure_mono_null hsub (ae_iff.mp hae_y))
  obtain ⟨y, hy_ball, hy_ae⟩ := hex_y
  have hy_r : y ∈ Metric.ball (0 : ℝ × ℝ) r := Metric.ball_subset_ball (min_le_left _ _) hy_ball
  let g : ℝ → ℝ := fun t ↦ H (γ t + y)
  have hg_lip : LipschitzOnWith (2 * ‖d‖₊) g (Icc (0 : ℝ) 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
    have h1 := hlip_H.dist_le_mul (γ t₁ + y) (subset_closure (hr_tube t₁ ht₁ y hy_r))
      (γ t₂ + y) (subset_closure (hr_tube t₂ ht₂ y hy_r))
    have hdist : dist (γ t₁ + y) (γ t₂ + y) = ‖d‖ * dist t₁ t₂ := by
      simp only [γ, dist_eq_norm, add_sub_add_right_eq_sub, add_sub_add_left_eq_sub,
        ← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm]
    rw [hdist] at h1
    rw [NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm, mul_assoc]; exact h1
  have hsub_uIcc : uIcc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := uIcc_of_le zero_le_one
  have hftc : ∫ t in Ioc (0 : ℝ) 1, deriv g t = g 1 - g 0 := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    exact (hsub_uIcc ▸ hg_lip).absolutelyContinuousOnInterval.integral_deriv_eq_sub
  have hderiv_le : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), deriv g t ≤ asymmetricSlopeGauge d := by
    filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hy_ae,
      ae_restrict_mem measurableSet_Ioc] with t ht ht_mem
    have hgood : DifferentiableAt ℝ H (γ t + y) ∧ gradientPair H (γ t + y) ∈ closedSlopeTriangle :=
      by_contra fun hbad ↦ ht (hBad_sub ⟨hr_tube t (Ioc_subset_Icc_self ht_mem) y hy_r, hbad⟩)
    have hγy : HasDerivAt (fun s : ℝ ↦ γ s + y) d t := by
      simpa [γ] using (((hasDerivAt_id t).smul_const d).const_add v).add_const y
    have hcomp : HasDerivAt g (fderiv ℝ H (γ t + y) d) t :=
      hgood.1.hasFDerivAt.comp_hasDerivAt t hγy
    rw [hcomp.deriv, fderiv_apply_eq_inner_gradientPair]
    exact inner_le_asymmetricSlopeGauge hgood.2 d
  have hint_deriv : IntegrableOn (deriv g) (Ioc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (hsub_uIcc ▸ hg_lip).absolutelyContinuousOnInterval.intervalIntegrable_deriv
  have hint_le : H (u + y) - H (v + y) ≤ asymmetricSlopeGauge d := by
    have h1 : g 1 - g 0 ≤ asymmetricSlopeGauge d := by
      rw [← hftc]
      calc ∫ t in Ioc (0 : ℝ) 1, deriv g t
          ≤ ∫ _ in Ioc (0 : ℝ) 1, asymmetricSlopeGauge d :=
            MeasureTheory.setIntegral_mono_ae_restrict hint_deriv
              (integrableOn_const (by simp)) hderiv_le
        _ = asymmetricSlopeGauge d := by simp
    simpa [g, γ, d] using h1
  have hy_norm : ‖y‖ < ε / 4 := by
    simpa [dist_zero_right] using
      Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _) hy_ball)
  have hdu : |H (u + y) - H u| ≤ 2 * ‖y‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using hlip_H.dist_le_mul (u + y)
      (subset_closure (by simpa [γ, d] using hr_tube 1 ⟨zero_le_one, le_rfl⟩ y hy_r))
      u (subset_closure (by simpa [d] using hseg 1 ⟨zero_le_one, le_rfl⟩))
  have hdv : |H (v + y) - H v| ≤ 2 * ‖y‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using hlip_H.dist_le_mul (v + y)
      (subset_closure (by simpa [γ] using hr_tube 0 ⟨le_rfl, zero_le_one⟩ y hy_r))
      v (subset_closure (by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩))
  rw [abs_le] at hdu hdv; linarith

/-- Along any open straight segment in `R` with endpoints in `closure R`, an admissible height `H`
satisfies `H u - H v ≤ asymmetricSlopeGauge (u - v)`. -/
theorem IsAdmissibleHeight.sub_le_asymmetricSlopeGauge_of_openSegment
    {R : Set (ℝ × ℝ)} (hopen : IsOpen R) {H : (ℝ × ℝ) → ℝ} (hH : IsAdmissibleHeight R H)
    {u v : ℝ × ℝ} (hu : u ∈ closure R) (hv : v ∈ closure R)
    (hseg : ∀ t ∈ Ioo (0 : ℝ) 1, v + t • (u - v) ∈ R) :
    H u - H v ≤ asymmetricSlopeGauge (u - v) := by
  have hlip : LipschitzOnWith 2 H (closure R) :=
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      exact_mod_cast (hH.1 a ha b hb).trans (triangularRealNorm_le_two_mul_norm (a - b))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set d := u - v
  by_cases hd0 : d = 0
  · have huv : u = v := sub_eq_zero.mp hd0; subst huv; simp [d]; linarith
  set δ : ℝ := min (1 / 4) (ε / (4 * ‖d‖ + 1))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
  let v' := v + δ • d; let u' := v + (1 - δ) • d
  have hinner := hH.sub_le_asymmetricSlopeGauge_of_segment hopen (u := u') (v := v') fun t ht ↦ by
    rw [show v' + t • (u' - v') = v + (δ + t * (1 - 2 * δ)) • d by simp only [v', u']; module]
    exact hseg _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  rw [show u' - v' = (1 - 2 * δ) • d by simp only [u', v']; module,
    asymmetricSlopeGauge_smul_of_nonneg (by linarith)] at hinner
  have hinner' : H u' - H v' ≤ asymmetricSlopeGauge d := by
    have := asymmetricSlopeGauge_nonneg d; nlinarith
  have hdu : |H u - H u'| ≤ 2 * (δ * ‖d‖) := by
    have h1 := hlip.dist_le_mul u hu u' (subset_closure (hseg (1 - δ) ⟨by linarith, by linarith⟩))
    rw [show dist u u' = δ * ‖d‖ by
      rw [dist_eq_norm, show u - u' = δ • d by simp only [u', d]; module, norm_smul,
        Real.norm_eq_abs, abs_of_pos hδ_pos], Real.dist_eq] at h1; simpa using h1
  have hdv : |H v' - H v| ≤ 2 * (δ * ‖d‖) := by
    have h1 := hlip.dist_le_mul v' (subset_closure (hseg δ ⟨hδ_pos, by linarith⟩)) v hv
    rw [show dist v' v = δ * ‖d‖ by
      rw [dist_eq_norm, show v' - v = δ • d by simp only [v']; module, norm_smul,
        Real.norm_eq_abs, abs_of_pos hδ_pos], Real.dist_eq] at h1; simpa using h1
  have hmul : δ * (4 * ‖d‖ + 1) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  rw [abs_le] at hdu hdv; nlinarith

private lemma strict_slack_core {H : (ℝ × ℝ) → ℝ} {z w : ℝ × ℝ}
    (hdiff : DifferentiableAt ℝ H z) (hliq : gradientPair H z ∈ liquidSlopeTriangle)
    (hzw : z ≠ w) (ht₀ : ∃ t₀ > 0, t₀ ≤ 1 ∧
      ∀ t ∈ Ioo (0 : ℝ) t₀,
        H w - H (z + t • (w - z)) ≤ (1 - t) * asymmetricSlopeGauge (w - z) ∧
        H (z + t • (w - z)) - H w ≤ (1 - t) * asymmetricSlopeGauge (z - w))
    (hle_zw : H z - H w ≤ asymmetricSlopeGauge (z - w))
    (hle_wz : H w - H z ≤ asymmetricSlopeGauge (w - z)) :
    H z - H w < asymmetricSlopeGauge (z - w) ∧ H w - H z < asymmetricSlopeGauge (w - z) := by
  set d := w - z; have hd_ne : d ≠ 0 := sub_ne_zero.mpr hzw.symm
  let φ : ℝ → ℝ := fun t ↦ H (z + t • d)
  have hφ_deriv : HasDerivAt φ ((gradientPair H z).1 * d.1 + (gradientPair H z).2 * d.2) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ z + t • d) d (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add z
    have hdiff0 : HasFDerivAt H (fderiv ℝ H z) (z + (0 : ℝ) • d) := by simpa using hdiff.hasFDerivAt
    have hcomp := hdiff0.comp_hasDerivAt (0 : ℝ) hline
    rwa [fderiv_apply_eq_inner_gradientPair] at hcomp
  have hsl_tend : Tendsto (fun t : ℝ ↦ (φ t - φ 0) / t) (𝓝[>] 0)
      (𝓝 ((gradientPair H z).1 * d.1 + (gradientPair H z).2 * d.2)) := by
    have h2 : Tendsto (slope φ 0) (𝓝[>] 0)
        (𝓝 ((gradientPair H z).1 * d.1 + (gradientPair H z).2 * d.2)) :=
      (hasDerivAt_iff_tendsto_slope.mp hφ_deriv).mono_left
        (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    rw [slope_def_field]; ring
  obtain ⟨t₀, ht₀_pos, _, htube⟩ := ht₀
  refine ⟨lt_of_le_of_ne hle_zw fun heq ↦ ?_, lt_of_le_of_ne hle_wz fun heq ↦ ?_⟩
  · have hlt := inner_lt_asymmetricSlopeGauge_of_mem_liquidSlopeTriangle hliq
      (neg_ne_zero.mpr hd_ne)
    have hneg_eq : (gradientPair H z).1 * (-d).1 + (gradientPair H z).2 * (-d).2 =
        -((gradientPair H z).1 * d.1 + (gradientPair H z).2 * d.2) := by simp; ring
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (φ t - φ 0) / t ≤ -asymmetricSlopeGauge (z - w) := by
      filter_upwards [Ioo_mem_nhdsGT ht₀_pos] with t ht
      have hbd := (htube t ht).2; have hφ0 : φ 0 = H z := by simp [φ]
      rw [div_le_iff₀ ht.1, hφ0]; linarith
    have hle_lim := le_of_tendsto hsl_tend hev
    rw [show z - w = -d by simp only [d]; abel] at hle_lim; linarith
  · have hlt := inner_lt_asymmetricSlopeGauge_of_mem_liquidSlopeTriangle hliq hd_ne
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), asymmetricSlopeGauge (w - z) ≤ (φ t - φ 0) / t := by
      filter_upwards [Ioo_mem_nhdsGT ht₀_pos] with t ht
      have hbd := (htube t ht).1; have hφ0 : φ 0 = H z := by simp [φ]
      rw [le_div_iff₀ ht.1, hφ0]; linarith
    have hle_lim := ge_of_tendsto hsl_tend hev; linarith

/-- **Global continuum strict-slack lemma** at a liquid differentiability point `z ∈ R`. -/
theorem strict_slack_of_differentiableAt_liquidSlopeTriangle
    {R : Set (ℝ × ℝ)} (hopen : IsOpen R) {H : (ℝ × ℝ) → ℝ}
    (hH_gauge : ∀ u ∈ closure R, ∀ v ∈ closure R, H u - H v ≤ asymmetricSlopeGauge (u - v))
    {z : ℝ × ℝ} (hz : z ∈ R) (hdiff : DifferentiableAt ℝ H z)
    (hliq : gradientPair H z ∈ liquidSlopeTriangle)
    {w : ℝ × ℝ} (hw : w ∈ closure R) (hzw : z ≠ w) :
    H z - H w < asymmetricSlopeGauge (z - w) ∧ H w - H z < asymmetricSlopeGauge (w - z) := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen z hz
  set d := w - z; have hnd : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzw.symm)
  refine strict_slack_core hdiff hliq hzw ⟨min 1 (r / ‖d‖), lt_min zero_lt_one (div_pos hr_pos hnd),
    min_le_left _ _, fun t ht ↦ ?_⟩ (hH_gauge z (subset_closure hz) w hw)
    (hH_gauge w hw z (subset_closure hz))
  have hut : z + t • d ∈ closure R := subset_closure (hr_sub (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht.1]
    exact (lt_div_iff₀ hnd).mp (lt_of_lt_of_le ht.2 (min_le_right _ _))))
  have h1t : 0 ≤ 1 - t := by linarith [ht.2.le.trans (min_le_left 1 (r / ‖d‖))]
  exact ⟨by simpa [show w - (z + t • d) = (1 - t) • (w - z) by simp only [d]; module,
      asymmetricSlopeGauge_smul_of_nonneg h1t] using hH_gauge w hw (z + t • d) hut,
    by simpa [show (z + t • d) - w = (1 - t) • (z - w) by simp only [d]; module,
      asymmetricSlopeGauge_smul_of_nonneg h1t] using hH_gauge (z + t • d) hut w hw⟩

/-- **Local open-segment strict-slack lemma** (works on arbitrary non-convex open domains `R`). -/
theorem strict_slack_of_segment_differentiableAt_liquidSlopeTriangle
    {R : Set (ℝ × ℝ)} (hopen : IsOpen R) {H : (ℝ × ℝ) → ℝ} (hH : IsAdmissibleHeight R H)
    {z : ℝ × ℝ} (hz : z ∈ R) (hdiff : DifferentiableAt ℝ H z)
    (hliq : gradientPair H z ∈ liquidSlopeTriangle)
    {w : ℝ × ℝ} (hw : w ∈ closure R) (hzw : z ≠ w)
    (hseg : ∀ t ∈ Ioo (0 : ℝ) 1, z + t • (w - z) ∈ R) :
    H z - H w < asymmetricSlopeGauge (z - w) ∧ H w - H z < asymmetricSlopeGauge (w - z) := by
  have hseg_rev : ∀ t ∈ Ioo (0 : ℝ) 1, w + t • (z - w) ∈ R := fun t ht ↦ by
    rw [show w + t • (z - w) = z + (1 - t) • (w - z) by module]
    exact hseg (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine strict_slack_core hdiff hliq hzw ⟨1, zero_lt_one, le_rfl, fun t ht ↦ ?_⟩
    (hH.sub_le_asymmetricSlopeGauge_of_openSegment hopen (subset_closure hz) hw hseg_rev)
    (hH.sub_le_asymmetricSlopeGauge_of_openSegment hopen hw (subset_closure hz) hseg)
  set u := z + t • (w - z); have hu : u ∈ closure R := subset_closure (hseg t ht)
  have h1t : 0 ≤ 1 - t := by linarith [ht.2]
  exact ⟨by
      have h1 := hH.sub_le_asymmetricSlopeGauge_of_openSegment hopen hw hu fun s hs ↦ by
        rw [show u + s • (w - u) = z + (t + s * (1 - t)) • (w - z) by simp only [u]; module]
        exact hseg _ ⟨by nlinarith [ht.1, hs.1], by nlinarith [ht.2, hs.2]⟩
      simpa [show w - u = (1 - t) • (w - z) by simp only [u]; module,
        asymmetricSlopeGauge_smul_of_nonneg h1t] using h1,
    by
      have h2 := hH.sub_le_asymmetricSlopeGauge_of_openSegment hopen hu hw fun s hs ↦ by
        rw [show w + s • (u - w) = z + (1 - s * (1 - t)) • (w - z) by simp only [u]; module]
        exact hseg _ ⟨by nlinarith [ht.1, hs.2], by nlinarith [ht.2, hs.1]⟩
      simpa [show u - w = (1 - t) • (z - w) by simp only [u]; module,
        asymmetricSlopeGauge_smul_of_nonneg h1t] using h2⟩

/-! ### 5. Concrete Non-Degenerate Witnesses -/

/-- Positive witness on `unitHexagonDomain`: `existsUnique_dimerCovering_of_isDiscreteHeightOn`
reconstructs two distinct dimer coverings from the two unit-hexagon heights `H₁, H₂`. -/
private theorem unitHexagonDomain_thurston_bijection_witness :
    ∃ (M₁ M₂ : DimerCovering unitHexagonDomain) (H₁ H₂ : (ℤ × ℤ) → ℤ),
      M₁ ≠ M₂ ∧ H₁ (0, 0) = 1 ∧ H₂ (0, 0) = 0 ∧
      (∀ v ∈ unitHexagonDomain.boundaryVertices, H₁ v = H₂ v) ∧
      unitHexagonDomain.IsHeightCompatible M₁ H₁ ∧
      unitHexagonDomain.IsHeightCompatible M₂ H₂ := by
  obtain ⟨H₁, H₂, h10, h20, _, hd2, ⟨c1a, c1b, c1c⟩, ⟨c2a, c2b, c2c⟩⟩ :=
    exists_compatible_discreteHeight_unitHexagon
  have hW : unitHexagonDomain.whiteTriangles = {(0, 0), (0, 1), (-1, 0)} := by decide
  have hB : unitHexagonDomain.blueTriangles = {(0, 0), (-1, 0), (-1, -1)} := by decide
  have hV : unitHexagonDomain.vertices = unitHexagon := by rw [unitHexagon_eq]; decide
  have hBd : unitHexagonDomain.boundaryVertices =
      {(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)} := by
    rw [LozengeDomain.ext hW hB (y := ⟨{(0, 0), (0, 1), (-1, 0)}, {(0, 0), (-1, 0), (-1, -1)}⟩)]
    decide
  have hbd_eq : ∀ v ∈ unitHexagonDomain.boundaryVertices, H₁ v = H₂ v := by
    rcases (isLozengeHeightCompatible_def (-1, 0) (-1, -1) H₁).mp c1a with
      ⟨h, _⟩ | ⟨_, a1, a2, a3⟩ | ⟨h, _⟩; · simp at h
    swap; · simp at h
    rcases (isLozengeHeightCompatible_def (0, 1) (-1, 0) H₁).mp c1b with
      ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, b1, b2, b3⟩; · simp at h
    · simp at h
    rcases (isLozengeHeightCompatible_def (0, 0) (0, 0) H₁).mp c1c with
      ⟨_, d1, d2, d3⟩ | ⟨h, _⟩ | ⟨h, _⟩; swap; · simp at h
    swap; · simp at h
    rcases (isLozengeHeightCompatible_def (-1, 0) (-1, 0) H₂).mp c2a with
      ⟨_, e1, e2, e3⟩ | ⟨h, _⟩ | ⟨h, _⟩; swap; · simp at h
    swap; · simp at h
    rcases (isLozengeHeightCompatible_def (0, 1) (0, 0) H₂).mp c2b with
      ⟨h, _⟩ | ⟨_, f1, f2, f3⟩ | ⟨h, _⟩; · simp at h
    swap; · simp at h
    rcases (isLozengeHeightCompatible_def (0, 0) (-1, -1) H₂).mp c2c with
      ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, g1, g2, g3⟩; · simp at h
    · simp at h
    norm_num at a1 a2 a3 b1 b2 b3 d1 d2 d3 e1 e2 e3 f1 f2 f3 g1 g2 g3
    intro v hv; rw [hBd] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hw0 : ((0 : ℤ), (0 : ℤ)) ∈ unitHexagonDomain.whiteTriangles := by rw [hW]; simp
  have hw1 : ((0 : ℤ), (1 : ℤ)) ∈ unitHexagonDomain.whiteTriangles := by rw [hW]; simp
  have hw2 : ((-1 : ℤ), (0 : ℤ)) ∈ unitHexagonDomain.whiteTriangles := by rw [hW]; simp
  have hb0 : ((0 : ℤ), (0 : ℤ)) ∈ unitHexagonDomain.blueTriangles := by rw [hB]; simp
  have hb1 : ((-1 : ℤ), (0 : ℤ)) ∈ unitHexagonDomain.blueTriangles := by rw [hB]; simp
  have hb2 : ((-1 : ℤ), (-1 : ℤ)) ∈ unitHexagonDomain.blueTriangles := by rw [hB]; simp
  let fW : unitHexagonDomain.whiteTriangles → unitHexagonDomain.blueTriangles := fun w ↦
    if w.1 = (0, 0) then ⟨(0, 0), hb0⟩ else if w.1 = (0, 1) then ⟨(-1, 0), hb1⟩ else ⟨(-1, -1), hb2⟩
  let fB : unitHexagonDomain.blueTriangles → unitHexagonDomain.whiteTriangles := fun b ↦
    if b.1 = (0, 0) then ⟨(0, 0), hw0⟩ else if b.1 = (-1, 0) then ⟨(0, 1), hw1⟩ else ⟨(-1, 0), hw2⟩
  have hmemW : ∀ w : unitHexagonDomain.whiteTriangles,
      w.1 = (0, 0) ∨ w.1 = (0, 1) ∨ w.1 = (-1, 0) := fun w ↦ by
    have : w.1 ∈ ({(0, 0), (0, 1), (-1, 0)} : Finset (ℤ × ℤ)) := hW ▸ w.2; simpa using this
  have hmemB : ∀ b : unitHexagonDomain.blueTriangles,
      b.1 = (0, 0) ∨ b.1 = (-1, 0) ∨ b.1 = (-1, -1) := fun b ↦ by
    have : b.1 ∈ ({(0, 0), (-1, 0), (-1, -1)} : Finset (ℤ × ℤ)) := hB ▸ b.2; simpa using this
  let M₁ : DimerCovering unitHexagonDomain :=
    ⟨⟨fW, fB,
      fun w ↦ by rcases hmemW w with h | h | h <;> apply Subtype.ext <;> simp [fW, fB, h],
      fun b ↦ by rcases hmemB b with h | h | h <;> apply Subtype.ext <;> simp [fW, fB, h]⟩,
      fun w ↦ by rcases hmemW w with h | h | h <;> simp [fW, h, dualAdj_def]⟩
  have hM₁ : unitHexagonDomain.IsHeightCompatible M₁ H₁ := fun w ↦ by
    rcases hmemW w with h | h | h
    · change IsLozengeHeightCompatible w.1 (fW w).1 H₁; rw [h]; simpa [fW, h] using c1c
    · change IsLozengeHeightCompatible w.1 (fW w).1 H₁; rw [h]; simpa [fW, h] using c1b
    · change IsLozengeHeightCompatible w.1 (fW w).1 H₁; rw [h]; simpa [fW, h] using c1a
  obtain ⟨M₂, hM₂, _⟩ := existsUnique_dimerCovering_of_isDiscreteHeightOn hM₁ (hV.symm ▸ hd2)
    (fun v hv ↦ (hbd_eq v hv).symm)
  refine ⟨M₁, M₂, H₁, H₂, fun hEq ↦ ?_, h10, h20, hbd_eq, hM₁, hM₂⟩
  have hM₂' : unitHexagonDomain.IsHeightCompatible M₁ H₂ := by rw [hEq]; exact hM₂
  have heq0 := eq_on_vertices_of_isHeightCompatible_of_eq_on_boundary hM₁ hM₂' hbd_eq (0, 0)
    (by rw [hV, unitHexagon_eq]; simp)
  omega

/-- Concrete witness of discrete McShane extension on `S = {(0, 0), (2, -1)}`. -/
private theorem discreteMcShane_extension_witness :
    ∃ H : (ℤ × ℤ) → ℤ, IsDiscreteHeightOn Set.univ H ∧ H (0, 0) = 0 ∧ H (2, -1) = 2 := by
  let S : Finset (ℤ × ℤ) := {(0, 0), (2, -1)}
  let g : (ℤ × ℤ) → ℤ := fun p ↦ if p = (2, -1) then 2 else 0
  obtain ⟨H, hH, hHeq⟩ := exists_isDiscreteHeightOn_univ_extending
    (S := S) ⟨(0, 0), by simp [S]⟩ (g := g) fun u hu v hv ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [g, discreteAsymGauge_def]
  exact ⟨H, hH, by simpa [g] using hHeq (0, 0) (by simp [S]),
    by simpa [g] using hHeq (2, -1) (by simp [S])⟩

end PaperLib.Combinatorics.LozengeTiling
