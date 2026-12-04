module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.PNat.Interval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-!
# Spatial Multiplicative Smoluchowski Coagulation Equations

This module develops the discrete spatial Smoluchowski coagulation equation with multiplicative
cluster-size interaction $K((i, x), (j, y)) = i j G(x, y)$ on a spatial site set $S$ and
positive integer cluster sizes $i \in \mathbb{N}_+$, including spatial kernels, monodisperse
initial distributions, local and global moments, gelation time, uniform moment-control conditions
(A1) and (A2), local mass conservation, third-moment propagation, and the second-moment ODEs.

## Main declarations

* `Coagulation.IsBoundedNonnegKernel`, `Coagulation.IsBoundedPosKernel`,
  `Coagulation.kernelInf`, `Coagulation.kernelSup`: uniformly bounded spatial kernels on $S^2$
  and their global infimum and supremum.
* `Coagulation.IsMonodisperseIC`: monodisperse initial cluster distributions supported on monomers
  with unit total mass $\sum_{x \in S} \lambda_0(1, x) = 1$.
* `Coagulation.localMomentENN`, `Coagulation.localMoment`, `Coagulation.globalMomentENN`,
  `Coagulation.globalMoment`, `Coagulation.gelationTime`: extended nonnegative and real-valued
  sitewise and global $k$-th cluster-size moments, together with the gelation time
  $t_{\mathrm{gel}}$.
* `Coagulation.spatialCoagGain`, `Coagulation.spatialCoagLoss`, `Coagulation.spatialCoagRHS`,
  `Coagulation.IsSpatialCoagSol`: the spatial multiplicative Smoluchowski gain/loss operators and
  solution predicate on $[0, T_1)$.
* `Coagulation.HasUniformFirstMomentControl`, `Coagulation.HasUniformSecondMomentControl`:
  uniform spatial moment-control conditions (A1) and (A2) on $[0, T_1)$.
* `Coagulation.localMoment_one_le_init`, `Coagulation.hasUniformFirstMomentControl_of_bdd`,
  `Coagulation.localMoment_one_eq_init`: first-moment monotonicity and local mass conservation
  $m_1(x, t) = m_1(x, 0)$ under condition (A1).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Coagulation

/-! ### Section 1: Spatial Kernels, Initial Conditions, Moments, and Equations -/

section Kernels

variable {S : Type*}

/-- A spatial interaction kernel $G : S \to S \to \mathbb{R}$ is bounded nonnegative with upper
bound $B$ if $0 \le G(x, y) \le B$ for all $x, y \in S$. -/
def IsBoundedNonnegKernel (G : S → S → ℝ) (B : ℝ) : Prop :=
  (∀ x y, 0 ≤ G x y) ∧ ∀ x y, G x y ≤ B

theorem isBoundedNonnegKernel_def (G : S → S → ℝ) (B : ℝ) :
    IsBoundedNonnegKernel G B ↔ (∀ x y, 0 ≤ G x y) ∧ ∀ x y, G x y ≤ B :=
  Iff.rfl

lemma IsBoundedNonnegKernel.nonneg {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) (x y : S) : 0 ≤ G x y :=
  hG.1 x y

lemma IsBoundedNonnegKernel.le {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) (x y : S) : G x y ≤ B :=
  hG.2 x y

lemma IsBoundedNonnegKernel.nonneg_bound [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) : 0 ≤ B :=
  let ⟨x⟩ := ‹Nonempty S›
  (hG.nonneg x x).trans (hG.le x x)

/-- A spatial interaction kernel $G : S \to S \to \mathbb{R}$ is bounded positive with upper
bound $B$ if $0 < G(x, y) \le B$ for all $x, y \in S$. -/
def IsBoundedPosKernel (G : S → S → ℝ) (B : ℝ) : Prop :=
  (∀ x y, 0 < G x y) ∧ ∀ x y, G x y ≤ B

theorem isBoundedPosKernel_def (G : S → S → ℝ) (B : ℝ) :
    IsBoundedPosKernel G B ↔ (∀ x y, 0 < G x y) ∧ ∀ x y, G x y ≤ B :=
  Iff.rfl

lemma IsBoundedPosKernel.pos {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedPosKernel G B) (x y : S) : 0 < G x y :=
  hG.1 x y

lemma IsBoundedPosKernel.le {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedPosKernel G B) (x y : S) : G x y ≤ B :=
  hG.2 x y

lemma IsBoundedPosKernel.isBoundedNonnegKernel {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedPosKernel G B) : IsBoundedNonnegKernel G B :=
  ⟨fun x y ↦ (hG.pos x y).le, hG.le⟩

lemma IsBoundedPosKernel.pos_bound [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedPosKernel G B) : 0 < B :=
  let ⟨x⟩ := ‹Nonempty S›
  (hG.pos x x).trans_le (hG.le x x)

/-- Global infimum $\inf_{x, y \in S} G(x, y)$ of a spatial kernel on $S^2$. -/
noncomputable def kernelInf (G : S → S → ℝ) : ℝ :=
  ⨅ p : S × S, G p.1 p.2

/-- Global supremum $\sup_{x, y \in S} G(x, y)$ of a spatial kernel on $S^2$. -/
noncomputable def kernelSup (G : S → S → ℝ) : ℝ :=
  ⨆ p : S × S, G p.1 p.2

theorem kernelInf_def (G : S → S → ℝ) : kernelInf G = ⨅ p : S × S, G p.1 p.2 := rfl

theorem kernelSup_def (G : S → S → ℝ) : kernelSup G = ⨆ p : S × S, G p.1 p.2 := rfl

lemma kernelInf_nonneg [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) : 0 ≤ kernelInf G :=
  le_ciInf fun p ↦ hG.nonneg p.1 p.2

lemma kernelInf_le {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) (x y : S) : kernelInf G ≤ G x y :=
  ciInf_le (f := fun p : S × S ↦ G p.1 p.2)
    ⟨0, forall_mem_range.2 fun p ↦ hG.nonneg p.1 p.2⟩ (x, y)

lemma le_kernelInf [Nonempty S] {G : S → S → ℝ} {c : ℝ}
    (hc : ∀ x y, c ≤ G x y) : c ≤ kernelInf G :=
  le_ciInf fun p ↦ hc p.1 p.2

lemma le_kernelSup {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) (x y : S) : G x y ≤ kernelSup G :=
  le_ciSup (f := fun p : S × S ↦ G p.1 p.2)
    ⟨B, forall_mem_range.2 fun p ↦ hG.le p.1 p.2⟩ (x, y)

lemma kernelSup_le [Nonempty S] {G : S → S → ℝ} {c : ℝ}
    (hc : ∀ x y, G x y ≤ c) : kernelSup G ≤ c :=
  ciSup_le fun p ↦ hc p.1 p.2

lemma kernelSup_le_bound [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) : kernelSup G ≤ B :=
  kernelSup_le hG.le

lemma kernelInf_le_kernelSup [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) : kernelInf G ≤ kernelSup G :=
  let ⟨x⟩ := ‹Nonempty S›
  (kernelInf_le hG x x).trans (le_kernelSup hG x x)

lemma kernelSup_nonneg [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) : 0 ≤ kernelSup G :=
  (kernelInf_nonneg hG).trans (kernelInf_le_kernelSup hG)

lemma kernelSup_eq_kernelInf_iff [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) :
    kernelSup G = kernelInf G ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, G x y = C := by
  constructor
  · intro h
    refine ⟨kernelInf G, kernelInf_nonneg hG, fun x y ↦ ?_⟩
    exact le_antisymm ((le_kernelSup hG x y).trans_eq h) (kernelInf_le hG x y)
  · rintro ⟨C, _, hC⟩
    have h1 : kernelSup G ≤ C := kernelSup_le fun x y ↦ (hC x y).le
    have h2 : C ≤ kernelInf G := le_kernelInf fun x y ↦ (hC x y).ge
    exact le_antisymm (h1.trans h2) (kernelInf_le_kernelSup hG)

lemma kernelSup_eq_kernelInf_iff_pos [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedPosKernel G B) :
    kernelSup G = kernelInf G ↔ ∃ C : ℝ, 0 < C ∧ ∀ x y, G x y = C := by
  rw [kernelSup_eq_kernelInf_iff hG.isBoundedNonnegKernel]
  constructor
  · rintro ⟨C, _, hC⟩
    let ⟨x⟩ := ‹Nonempty S›
    exact ⟨C, hC x x ▸ hG.pos x x, hC⟩
  · rintro ⟨C, hCpos, hC⟩
    exact ⟨C, hCpos.le, hC⟩

end Kernels

section InitialConditionAndMoments

variable {S : Type*}

/-- A nonnegative initial configuration $\lambda_0 : \mathbb{N}_+ \times S \to \mathbb{R}$ is
monodisperse with unit total mass if $\sum_{i \ge 1} i \lambda_0(i, x) = \lambda_0(1, x)$ for
every $x \in S$ and $\sum_{x \in S} \lambda_0(1, x) = 1$. -/
def IsMonodisperseIC (lam0 : ℕ+ → S → ℝ) : Prop :=
  (∀ i x, 0 ≤ lam0 i x) ∧
    (∀ x, HasSum (fun i : ℕ+ ↦ ((i : ℕ) : ℝ) * lam0 i x) (lam0 1 x)) ∧
    HasSum (fun x : S ↦ lam0 1 x) 1

theorem isMonodisperseIC_def (lam0 : ℕ+ → S → ℝ) :
    IsMonodisperseIC lam0 ↔
      (∀ i x, 0 ≤ lam0 i x) ∧
        (∀ x, HasSum (fun i : ℕ+ ↦ ((i : ℕ) : ℝ) * lam0 i x) (lam0 1 x)) ∧
        HasSum (fun x : S ↦ lam0 1 x) 1 :=
  Iff.rfl

lemma IsMonodisperseIC.nonneg {lam0 : ℕ+ → S → ℝ} (h : IsMonodisperseIC lam0)
    (i : ℕ+) (x : S) : 0 ≤ lam0 i x :=
  h.1 i x

lemma IsMonodisperseIC.hasSum_local {lam0 : ℕ+ → S → ℝ} (h : IsMonodisperseIC lam0) (x : S) :
    HasSum (fun i : ℕ+ ↦ ((i : ℕ) : ℝ) * lam0 i x) (lam0 1 x) :=
  h.2.1 x

lemma IsMonodisperseIC.hasSum_global {lam0 : ℕ+ → S → ℝ} (h : IsMonodisperseIC lam0) :
    HasSum (fun x : S ↦ lam0 1 x) 1 :=
  h.2.2

lemma IsMonodisperseIC.nonempty {lam0 : ℕ+ → S → ℝ} (h : IsMonodisperseIC lam0) : Nonempty S := by
  by_contra hempty
  have : IsEmpty S := not_nonempty_iff.mp hempty
  have h0 : HasSum (fun x : S ↦ lam0 1 x) 0 := hasSum_empty
  have h10 : (1 : ℝ) = 0 := h.hasSum_global.unique h0
  norm_num at h10

lemma IsMonodisperseIC.tsum_one_eq_one {lam0 : ℕ+ → S → ℝ} (h : IsMonodisperseIC lam0) :
    ∑' x : S, lam0 1 x = 1 :=
  h.hasSum_global.tsum_eq

lemma IsMonodisperseIC.eq_zero_of_two_le {lam0 : ℕ+ → S → ℝ} (h : IsMonodisperseIC lam0)
    {i : ℕ+} (hi : 2 ≤ i) (x : S) : lam0 i x = 0 := by
  classical
  have hs := h.hasSum_local x
  have hne : i ≠ 1 := by
    intro heq
    rw [heq] at hi
    change 2 ≤ (1 : ℕ) at hi
    omega
  have hle : ∑ j ∈ ({1, i} : Finset ℕ+), ((j : ℕ) : ℝ) * lam0 j x ≤ lam0 1 x := by
    simpa [hs.tsum_eq] using hs.summable.sum_le_tsum ({1, i} : Finset ℕ+)
      (fun j _ ↦ mul_nonneg (by positivity) (h.nonneg j x))
  rw [Finset.sum_pair hne.symm] at hle
  simp only [PNat.one_coe, Nat.cast_one, one_mul] at hle
  have hnonneg : 0 ≤ ((i : ℕ) : ℝ) * lam0 i x := mul_nonneg (by positivity) (h.nonneg i x)
  have hzero : ((i : ℕ) : ℝ) * lam0 i x = 0 := by linarith
  have hpos : (0 : ℝ) < ((i : ℕ) : ℝ) := Nat.cast_pos.2 i.pos
  exact (mul_eq_zero.1 hzero).resolve_left hpos.ne'

theorem isMonodisperseIC_iff_eq_zero (lam0 : ℕ+ → S → ℝ) :
    IsMonodisperseIC lam0 ↔
      (∀ i x, 0 ≤ lam0 i x) ∧ (∀ i x, 2 ≤ i → lam0 i x = 0) ∧
        HasSum (fun x : S ↦ lam0 1 x) 1 := by
  constructor
  · intro h
    exact ⟨h.1, fun i x hi ↦ h.eq_zero_of_two_le hi x, h.2.2⟩
  · rintro ⟨hnonneg, hzero, hglob⟩
    refine ⟨hnonneg, fun x ↦ ?_, hglob⟩
    have hsingle : (fun i : ℕ+ ↦ ((i : ℕ) : ℝ) * lam0 i x) =
        fun i : ℕ+ ↦ if i = 1 then lam0 1 x else 0 := by
      ext i
      by_cases hi : i = 1
      · simp [hi]
      · have h2 : 2 ≤ i := by
          obtain ⟨n, hn⟩ := i
          have : n ≠ 1 := fun h1 ↦ hi (Subtype.ext h1)
          change 2 ≤ n
          omega
        simp [hi, hzero i x h2]
    rw [hsingle]
    exact hasSum_ite_eq 1 (lam0 1 x)

/-- Extended nonnegative $k$-th local moment at site $x$ and time $t$:
$m_k(x, t) = \sum_{i \ge 1} i^k \lambda_t(i, x) \in [0, \infty]$. -/
noncomputable def localMomentENN (lam : ℝ → ℕ+ → S → ℝ) (k : ℕ) (x : S) (t : ℝ) : ℝ≥0∞ :=
  ∑' i : ℕ+, ENNReal.ofReal (((i : ℕ) : ℝ) ^ k * lam t i x)

/-- Real-valued $k$-th local moment at site $x$ and time $t$ (meaningful whenever
`localMomentENN lam k x t < ⊤`). -/
noncomputable def localMoment (lam : ℝ → ℕ+ → S → ℝ) (k : ℕ) (x : S) (t : ℝ) : ℝ :=
  ∑' i : ℕ+, ((i : ℕ) : ℝ) ^ k * lam t i x

/-- Extended nonnegative $k$-th global moment at time $t$:
$M_k(t) = \sum_{x \in S} m_k(x, t) \in [0, \infty]$. -/
noncomputable def globalMomentENN (lam : ℝ → ℕ+ → S → ℝ) (k : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ∑' x : S, localMomentENN lam k x t

/-- Real-valued $k$-th global moment at time $t$ (meaningful whenever
`globalMomentENN lam k t < ⊤`). -/
noncomputable def globalMoment (lam : ℝ → ℕ+ → S → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑' x : S, localMoment lam k x t

theorem localMomentENN_def (lam : ℝ → ℕ+ → S → ℝ) (k : ℕ) (x : S) (t : ℝ) :
    localMomentENN lam k x t = ∑' i : ℕ+, ENNReal.ofReal (((i : ℕ) : ℝ) ^ k * lam t i x) :=
  rfl

theorem localMoment_def (lam : ℝ → ℕ+ → S → ℝ) (k : ℕ) (x : S) (t : ℝ) :
    localMoment lam k x t = ∑' i : ℕ+, ((i : ℕ) : ℝ) ^ k * lam t i x :=
  rfl

theorem globalMomentENN_def (lam : ℝ → ℕ+ → S → ℝ) (k : ℕ) (t : ℝ) :
    globalMomentENN lam k t = ∑' x : S, localMomentENN lam k x t :=
  rfl

theorem globalMoment_def (lam : ℝ → ℕ+ → S → ℝ) (k : ℕ) (t : ℝ) :
    globalMoment lam k t = ∑' x : S, localMoment lam k x t :=
  rfl

lemma localMoment_nonneg {lam : ℝ → ℕ+ → S → ℝ} {k : ℕ} {x : S} {t : ℝ}
    (h : ∀ i : ℕ+, 0 ≤ lam t i x) : 0 ≤ localMoment lam k x t :=
  tsum_nonneg fun i ↦ mul_nonneg (by positivity) (h i)

lemma globalMoment_nonneg {lam : ℝ → ℕ+ → S → ℝ} {k : ℕ} {t : ℝ}
    (h : ∀ i : ℕ+, ∀ x : S, 0 ≤ lam t i x) : 0 ≤ globalMoment lam k t :=
  tsum_nonneg fun x ↦ localMoment_nonneg fun i ↦ h i x

theorem localMomentENN_lt_top_iff {lam : ℝ → ℕ+ → S → ℝ} {k : ℕ} {x : S} {t : ℝ}
    (h : ∀ i : ℕ+, 0 ≤ lam t i x) :
    localMomentENN lam k x t < ⊤ ↔ Summable (fun i : ℕ+ ↦ ((i : ℕ) : ℝ) ^ k * lam t i x) := by
  have hnonneg : ∀ i : ℕ+, 0 ≤ ((i : ℕ) : ℝ) ^ k * lam t i x :=
    fun i ↦ mul_nonneg (by positivity) (h i)
  rw [localMomentENN_def, lt_top_iff_ne_top]
  let g : ℕ+ → ℝ≥0 := fun i ↦ ⟨((i : ℕ) : ℝ) ^ k * lam t i x, hnonneg i⟩
  have hg : ∀ i : ℕ+, ENNReal.ofReal (((i : ℕ) : ℝ) ^ k * lam t i x) = (g i : ℝ≥0∞) := by
    intro i
    exact ENNReal.ofReal_eq_coe_nnreal (hnonneg i)
  simp_rw [hg]
  exact ENNReal.tsum_coe_ne_top_iff_summable_coe

lemma ofReal_localMoment_eq {lam : ℝ → ℕ+ → S → ℝ} {k : ℕ} {x : S} {t : ℝ}
    (h : ∀ i : ℕ+, 0 ≤ lam t i x) (hfin : localMomentENN lam k x t < ⊤) :
    ENNReal.ofReal (localMoment lam k x t) = localMomentENN lam k x t := by
  have hs := (localMomentENN_lt_top_iff h).1 hfin
  rw [localMoment_def, localMomentENN_def]
  exact ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (by positivity) (h i)) hs

lemma toReal_localMomentENN {lam : ℝ → ℕ+ → S → ℝ} {k : ℕ} {x : S} {t : ℝ}
    (h : ∀ i : ℕ+, 0 ≤ lam t i x) (hfin : localMomentENN lam k x t < ⊤) :
    (localMomentENN lam k x t).toReal = localMoment lam k x t := by
  rw [← ofReal_localMoment_eq h hfin, ENNReal.toReal_ofReal (localMoment_nonneg h)]

theorem globalMomentENN_lt_top_iff {lam : ℝ → ℕ+ → S → ℝ} {k : ℕ} {t : ℝ}
    (h : ∀ i : ℕ+, ∀ x : S, 0 ≤ lam t i x) :
    globalMomentENN lam k t < ⊤ ↔
      (∀ x : S, Summable (fun i : ℕ+ ↦ ((i : ℕ) : ℝ) ^ k * lam t i x)) ∧
        Summable (fun x : S ↦ localMoment lam k x t) := by
  constructor
  · intro hfin
    have hloc : ∀ x : S, localMomentENN lam k x t < ⊤ := fun x ↦
      (ENNReal.lt_top_of_tsum_ne_top hfin.ne x)
    have hsum_i : ∀ x : S, Summable (fun i : ℕ+ ↦ ((i : ℕ) : ℝ) ^ k * lam t i x) :=
      fun x ↦ (localMomentENN_lt_top_iff (fun i ↦ h i x)).1 (hloc x)
    refine ⟨hsum_i, ?_⟩
    let g : S → ℝ≥0 := fun x ↦ ⟨localMoment lam k x t, localMoment_nonneg (fun i ↦ h i x)⟩
    have hrew : ∀ x : S, localMomentENN lam k x t = (g x : ℝ≥0∞) := by
      intro x
      rw [← ofReal_localMoment_eq (fun i ↦ h i x) (hloc x)]
      exact ENNReal.ofReal_eq_coe_nnreal (localMoment_nonneg (fun i ↦ h i x))
    have hne : ∑' x : S, (g x : ℝ≥0∞) ≠ ⊤ := by
      simpa [globalMomentENN_def, ← hrew] using hfin.ne
    exact ENNReal.tsum_coe_ne_top_iff_summable_coe.1 hne
  · rintro ⟨hsum_i, hsum_x⟩
    have hloc : ∀ x : S, localMomentENN lam k x t < ⊤ :=
      fun x ↦ (localMomentENN_lt_top_iff (fun i ↦ h i x)).2 (hsum_i x)
    have hrew : ∀ x : S, localMomentENN lam k x t = ENNReal.ofReal (localMoment lam k x t) :=
      fun x ↦ (ofReal_localMoment_eq (fun i ↦ h i x) (hloc x)).symm
    rw [globalMomentENN_def]
    simp_rw [hrew]
    exact hsum_x.tsum_ofReal_lt_top

lemma ofReal_globalMoment_eq {lam : ℝ → ℕ+ → S → ℝ} {k : ℕ} {t : ℝ}
    (h : ∀ i : ℕ+, ∀ x : S, 0 ≤ lam t i x) (hfin : globalMomentENN lam k t < ⊤) :
    ENNReal.ofReal (globalMoment lam k t) = globalMomentENN lam k t := by
  have ⟨hsum_i, hsum_x⟩ := (globalMomentENN_lt_top_iff h).1 hfin
  have hloc : ∀ x : S, localMomentENN lam k x t < ⊤ :=
    fun x ↦ (localMomentENN_lt_top_iff (fun i ↦ h i x)).2 (hsum_i x)
  rw [globalMoment_def, globalMomentENN_def,
    ENNReal.ofReal_tsum_of_nonneg (fun x ↦ localMoment_nonneg fun i ↦ h i x) hsum_x]
  refine tsum_congr fun x ↦ ?_
  exact ofReal_localMoment_eq (fun i ↦ h i x) (hloc x)

lemma toReal_globalMomentENN {lam : ℝ → ℕ+ → S → ℝ} {k : ℕ} {t : ℝ}
    (h : ∀ i : ℕ+, ∀ x : S, 0 ≤ lam t i x) (hfin : globalMomentENN lam k t < ⊤) :
    (globalMomentENN lam k t).toReal = globalMoment lam k t := by
  rw [← ofReal_globalMoment_eq h hfin, ENNReal.toReal_ofReal (globalMoment_nonneg h)]

lemma localMomentENN_mono_degree {lam : ℝ → ℕ+ → S → ℝ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {x : S} {t : ℝ} (h : ∀ i : ℕ+, 0 ≤ lam t i x) :
    localMomentENN lam k₁ x t ≤ localMomentENN lam k₂ x t := by
  refine tsum_le_tsum fun i ↦ ENNReal.ofReal_le_ofReal ?_
  have hi : (1 : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast i.pos
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hi hk) (h i)

lemma globalMomentENN_mono_degree {lam : ℝ → ℕ+ → S → ℝ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {t : ℝ} (h : ∀ i : ℕ+, ∀ x : S, 0 ≤ lam t i x) :
    globalMomentENN lam k₁ t ≤ globalMomentENN lam k₂ t :=
  tsum_le_tsum fun x ↦ localMomentENN_mono_degree hk fun i ↦ h i x

lemma localMoment_mono_degree {lam : ℝ → ℕ+ → S → ℝ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {x : S} {t : ℝ} (h : ∀ i : ℕ+, 0 ≤ lam t i x) (hfin : localMomentENN lam k₂ x t < ⊤) :
    localMoment lam k₁ x t ≤ localMoment lam k₂ x t := by
  have h1 := (localMomentENN_lt_top_iff h).1 ((localMomentENN_mono_degree hk h).trans_lt hfin)
  have h2 := (localMomentENN_lt_top_iff h).1 hfin
  refine h1.tsum_le_tsum (fun i ↦ ?_) h2
  have hi : (1 : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast i.pos
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hi hk) (h i)

lemma globalMoment_mono_degree {lam : ℝ → ℕ+ → S → ℝ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {t : ℝ} (h : ∀ i : ℕ+, ∀ x : S, 0 ≤ lam t i x) (hfin : globalMomentENN lam k₂ t < ⊤) :
    globalMoment lam k₁ t ≤ globalMoment lam k₂ t := by
  have h1 := (globalMomentENN_lt_top_iff h).1 ((globalMomentENN_mono_degree hk h).trans_lt hfin)
  have h2 := (globalMomentENN_lt_top_iff h).1 hfin
  exact h1.2.tsum_le_tsum (fun x ↦ localMoment_mono_degree hk (fun i ↦ h i x)
    ((localMomentENN_lt_top_iff (fun i ↦ h i x)).2 (h2.1 x))) h2.2

lemma IsMonodisperseIC.localMoment_eq {lam : ℝ → ℕ+ → S → ℝ}
    (h : IsMonodisperseIC (lam 0)) (k : ℕ) (x : S) :
    localMoment lam k x 0 = lam 0 1 x := by
  rw [localMoment_def]
  have hterm : (fun i : ℕ+ ↦ ((i : ℕ) : ℝ) ^ k * lam 0 i x) =
      fun i : ℕ+ ↦ if i = 1 then lam 0 1 x else 0 := by
    ext i
    by_cases hi : i = 1
    · simp [hi]
    · have h2 : 2 ≤ i := by
        obtain ⟨n, hn⟩ := i
        have : n ≠ 1 := fun h1 ↦ hi (Subtype.ext h1)
        change 2 ≤ n
        omega
      simp [hi, h.eq_zero_of_two_le h2 x]
  rw [hterm, tsum_ite_eq]

lemma IsMonodisperseIC.localMomentENN_lt_top {lam : ℝ → ℕ+ → S → ℝ}
    (h : IsMonodisperseIC (lam 0)) (k : ℕ) (x : S) :
    localMomentENN lam k x 0 < ⊤ := by
  rw [localMomentENN_lt_top_iff (fun i ↦ h.nonneg i x)]
  have hterm : (fun i : ℕ+ ↦ ((i : ℕ) : ℝ) ^ k * lam 0 i x) =
      fun i : ℕ+ ↦ if i = 1 then lam 0 1 x else 0 := by
    ext i
    by_cases hi : i = 1
    · simp [hi]
    · have h2 : 2 ≤ i := by
        obtain ⟨n, hn⟩ := i
        have : n ≠ 1 := fun h1 ↦ hi (Subtype.ext h1)
        change 2 ≤ n
        omega
      simp [hi, h.eq_zero_of_two_le h2 x]
  rw [hterm]
  exact (hasSum_ite_eq 1 (lam 0 1 x)).summable

lemma IsMonodisperseIC.globalMoment_eq_one {lam : ℝ → ℕ+ → S → ℝ}
    (h : IsMonodisperseIC (lam 0)) (k : ℕ) :
    globalMoment lam k 0 = 1 := by
  rw [globalMoment_def]
  simp_rw [h.localMoment_eq k]
  exact h.tsum_one_eq_one

lemma IsMonodisperseIC.globalMomentENN_eq_one {lam : ℝ → ℕ+ → S → ℝ}
    (h : IsMonodisperseIC (lam 0)) (k : ℕ) :
    globalMomentENN lam k 0 = 1 := by
  have hfin : globalMomentENN lam k 0 < ⊤ := by
    rw [globalMomentENN_lt_top_iff h.nonneg]
    refine ⟨fun x ↦ (localMomentENN_lt_top_iff (fun i ↦ h.nonneg i x)).1
      (h.localMomentENN_lt_top k x), ?_⟩
    simp_rw [h.localMoment_eq k]
    exact h.hasSum_global.summable
  rw [← ofReal_globalMoment_eq h.nonneg hfin, h.globalMoment_eq_one k, ENNReal.ofReal_one]

/-- The gelation time $t_{\mathrm{gel}} = \sup \{ t > 0 : M_2(t) < \infty \} \in [0, \infty]$. -/
noncomputable def gelationTime (lam : ℝ → ℕ+ → S → ℝ) : ℝ≥0∞ :=
  sSup {τ : ℝ≥0∞ | ∃ t : ℝ, 0 < t ∧ globalMomentENN lam 2 t < ⊤ ∧ τ = ENNReal.ofReal t}

theorem gelationTime_def (lam : ℝ → ℕ+ → S → ℝ) :
    gelationTime lam =
      sSup {τ : ℝ≥0∞ | ∃ t : ℝ, 0 < t ∧ globalMomentENN lam 2 t < ⊤ ∧ τ = ENNReal.ofReal t} :=
  rfl

lemma ofReal_le_gelationTime {lam : ℝ → ℕ+ → S → ℝ} {t : ℝ} (ht : 0 < t)
    (hfin : globalMomentENN lam 2 t < ⊤) : ENNReal.ofReal t ≤ gelationTime lam :=
  le_sSup ⟨t, ht, hfin, rfl⟩

theorem lt_gelationTime_iff {lam : ℝ → ℕ+ → S → ℝ} {T : ℝ} (hT : 0 ≤ T) :
    ENNReal.ofReal T < gelationTime lam ↔ ∃ t : ℝ, T < t ∧ globalMomentENN lam 2 t < ⊤ := by
  rw [gelationTime_def, lt_sSup_iff]
  constructor
  · rintro ⟨τ, ⟨t, ht, hfin, rfl⟩, hlt⟩
    rw [ENNReal.ofReal_lt_ofReal_iff ht] at hlt
    exact ⟨t, hlt, hfin⟩
  · rintro ⟨t, ht, hfin⟩
    have htpos : 0 < t := hT.trans_lt ht
    exact ⟨ENNReal.ofReal t, ⟨t, htpos, hfin, rfl⟩, (ENNReal.ofReal_lt_ofReal_iff htpos).2 ht⟩

lemma gelationTime_le_of_forall {lam : ℝ → ℕ+ → S → ℝ} {τ : ℝ≥0∞}
    (h : ∀ t : ℝ, 0 < t → globalMomentENN lam 2 t < ⊤ → ENNReal.ofReal t ≤ τ) :
    gelationTime lam ≤ τ := by
  refine sSup_le ?_
  rintro x ⟨t, ht, hfin, rfl⟩
  exact h t ht hfin

/-- The coagulation gain term for cluster size $i \in \mathbb{N}_+$ at site $x$ and time $t$:
$\sum_{y \in S} \sum_{j=1}^{i-1} \frac{j}{i} j (i - j) G(x, y) \lambda_t(j, x)
\lambda_t(i - j, y)$. -/
noncomputable def spatialCoagGain (G : S → S → ℝ) (lam : ℝ → ℕ+ → S → ℝ)
    (t : ℝ) (i : ℕ+) (x : S) : ℝ :=
  ∑' y : S, ∑ j ∈ Finset.Ico (1 : ℕ+) i,
    (((j : ℕ) : ℝ) / ((i : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((i - j : ℕ+) : ℕ) : ℝ)) *
      G x y * lam t j x * lam t (i - j) y

/-- The coagulation loss term for cluster size $i \in \mathbb{N}_+$ at site $x$ and time $t$:
$i \lambda_t(i, x) \sum_{y \in S} \sum_{j \ge 1} j G(x, y) \lambda_t(j, y)$. -/
noncomputable def spatialCoagLoss (G : S → S → ℝ) (lam : ℝ → ℕ+ → S → ℝ)
    (t : ℝ) (i : ℕ+) (x : S) : ℝ :=
  ((i : ℕ) : ℝ) * lam t i x * ∑' y : S, ∑' j : ℕ+, ((j : ℕ) : ℝ) * G x y * lam t j y

/-- The right-hand side of the spatial multiplicative Smoluchowski coagulation equation. -/
noncomputable def spatialCoagRHS (G : S → S → ℝ) (lam : ℝ → ℕ+ → S → ℝ)
    (t : ℝ) (i : ℕ+) (x : S) : ℝ :=
  spatialCoagGain G lam t i x - spatialCoagLoss G lam t i x

theorem spatialCoagGain_def (G : S → S → ℝ) (lam : ℝ → ℕ+ → S → ℝ) (t : ℝ) (i : ℕ+) (x : S) :
    spatialCoagGain G lam t i x =
      ∑' y : S, ∑ j ∈ Finset.Ico (1 : ℕ+) i,
        (((j : ℕ) : ℝ) / ((i : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((i - j : ℕ+) : ℕ) : ℝ)) *
          G x y * lam t j x * lam t (i - j) y :=
  rfl

theorem spatialCoagLoss_def (G : S → S → ℝ) (lam : ℝ → ℕ+ → S → ℝ) (t : ℝ) (i : ℕ+) (x : S) :
    spatialCoagLoss G lam t i x =
      ((i : ℕ) : ℝ) * lam t i x * ∑' y : S, ∑' j : ℕ+, ((j : ℕ) : ℝ) * G x y * lam t j y :=
  rfl

theorem spatialCoagRHS_def (G : S → S → ℝ) (lam : ℝ → ℕ+ → S → ℝ) (t : ℝ) (i : ℕ+) (x : S) :
    spatialCoagRHS G lam t i x = spatialCoagGain G lam t i x - spatialCoagLoss G lam t i x :=
  rfl

@[simp]
lemma spatialCoagGain_one (G : S → S → ℝ) (lam : ℝ → ℕ+ → S → ℝ) (t : ℝ) (x : S) :
    spatialCoagGain G lam t 1 x = 0 := by
  simp [spatialCoagGain_def]

@[simp]
lemma spatialCoagRHS_one (G : S → S → ℝ) (lam : ℝ → ℕ+ → S → ℝ) (t : ℝ) (x : S) :
    spatialCoagRHS G lam t 1 x = -spatialCoagLoss G lam t 1 x := by
  simp [spatialCoagRHS_def]

/-- A function $\lambda : \mathbb{R} \to \mathbb{N}_+ \to S \to \mathbb{R}$ is a spatial
multiplicative Smoluchowski solution on $[0, T_1)$ if it is nonnegative, has convergent gain and
loss series on $[0, T_1)$, and satisfies the Smoluchowski ODE at every $t \in [0, T_1)$ (with right
derivative at $t = 0$). -/
def IsSpatialCoagSol (G : S → S → ℝ) (lam : ℝ → ℕ+ → S → ℝ) (T₁ : ℝ) : Prop :=
  (∀ t ∈ Ico 0 T₁, ∀ i x, 0 ≤ lam t i x) ∧
    (∀ t ∈ Ico 0 T₁, ∀ i x, Summable fun y : S ↦
      ∑ j ∈ Finset.Ico (1 : ℕ+) i,
        (((j : ℕ) : ℝ) / ((i : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((i - j : ℕ+) : ℕ) : ℝ)) *
          G x y * lam t j x * lam t (i - j) y) ∧
    (∀ t ∈ Ico 0 T₁, ∀ x y, Summable fun j : ℕ+ ↦ ((j : ℕ) : ℝ) * G x y * lam t j y) ∧
    (∀ t ∈ Ico 0 T₁, ∀ x, Summable fun y : S ↦
      ∑' j : ℕ+, ((j : ℕ) : ℝ) * G x y * lam t j y) ∧
    (∀ t ∈ Ico 0 T₁, ∀ i x,
      HasDerivWithinAt (fun s ↦ lam s i x) (spatialCoagRHS G lam t i x) (Ico 0 T₁) t)

theorem isSpatialCoagSol_def (G : S → S → ℝ) (lam : ℝ → ℕ+ → S → ℝ) (T₁ : ℝ) :
    IsSpatialCoagSol G lam T₁ ↔
      (∀ t ∈ Ico 0 T₁, ∀ i x, 0 ≤ lam t i x) ∧
      (∀ t ∈ Ico 0 T₁, ∀ i x, Summable fun y : S ↦
        ∑ j ∈ Finset.Ico (1 : ℕ+) i,
          (((j : ℕ) : ℝ) / ((i : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((i - j : ℕ+) : ℕ) : ℝ)) *
            G x y * lam t j x * lam t (i - j) y) ∧
      (∀ t ∈ Ico 0 T₁, ∀ x y, Summable fun j : ℕ+ ↦ ((j : ℕ) : ℝ) * G x y * lam t j y) ∧
      (∀ t ∈ Ico 0 T₁, ∀ x, Summable fun y : S ↦
        ∑' j : ℕ+, ((j : ℕ) : ℝ) * G x y * lam t j y) ∧
      (∀ t ∈ Ico 0 T₁, ∀ i x,
        HasDerivWithinAt (fun s ↦ lam s i x) (spatialCoagRHS G lam t i x) (Ico 0 T₁) t) :=
  Iff.rfl

end InitialConditionAndMoments

/-! ### Section 2: Moment Control, Conservation Laws, and Moment ODEs -/

section MomentControl

variable {S : Type*}

/-- Uniform first-moment spatial control condition (A1) on $[0, T_1)$: all local first and second
moments are finite, local second moments are bounded on compact subintervals $[0, T] \subset
[0, T_1)$, and for every $x \in S$ the series $\sum_{y \in S} G(x, y) m_2(x, t) m_1(y, t)$
converges uniformly for $t \in [0, T_1)$. -/
def HasUniformFirstMomentControl (G : S → S → ℝ) (lam : ℝ → ℕ+ → S → ℝ) (T₁ : ℝ) : Prop :=
  (∀ t ∈ Ico 0 T₁, ∀ x, localMomentENN lam 1 x t < ⊤ ∧ localMomentENN lam 2 x t < ⊤) ∧
    (∀ x, ∀ T ∈ Ico 0 T₁, BddAbove (localMoment lam 2 x '' Icc 0 T)) ∧
    ∀ x, HasSumUniformlyOn
      (fun y t ↦ G x y * localMoment lam 2 x t * localMoment lam 1 y t)
      (fun t ↦ ∑' y : S, G x y * localMoment lam 2 x t * localMoment lam 1 y t)
      (Ico 0 T₁)

/-- Uniform second-moment spatial control condition (A2) on $[0, T_1)$: the global second moment
$M_2(t)$ is finite on $[0, T_1)$ and bounded on compact subintervals $[0, T] \subset [0, T_1)$,
and for every $x \in S$ the series $\sum_{y \in S} G(x, y) m_2(x, t) m_2(y, t)$ converges uniformly
for $t \in [0, T_1)$. -/
def HasUniformSecondMomentControl (G : S → S → ℝ) (lam : ℝ → ℕ+ → S → ℝ) (T₁ : ℝ) : Prop :=
  (∀ t ∈ Ico 0 T₁, globalMomentENN lam 2 t < ⊤) ∧
    (∀ T ∈ Ico 0 T₁, BddAbove (globalMoment lam 2 '' Icc 0 T)) ∧
    ∀ x, HasSumUniformlyOn
      (fun y t ↦ G x y * localMoment lam 2 x t * localMoment lam 2 y t)
      (fun t ↦ ∑' y : S, G x y * localMoment lam 2 x t * localMoment lam 2 y t)
      (Ico 0 T₁)

theorem hasUniformFirstMomentControl_def (G : S → S → ℝ) (lam : ℝ → ℕ+ → S → ℝ) (T₁ : ℝ) :
    HasUniformFirstMomentControl G lam T₁ ↔
      (∀ t ∈ Ico 0 T₁, ∀ x, localMomentENN lam 1 x t < ⊤ ∧ localMomentENN lam 2 x t < ⊤) ∧
      (∀ x, ∀ T ∈ Ico 0 T₁, BddAbove (localMoment lam 2 x '' Icc 0 T)) ∧
      ∀ x, HasSumUniformlyOn
        (fun y t ↦ G x y * localMoment lam 2 x t * localMoment lam 1 y t)
        (fun t ↦ ∑' y : S, G x y * localMoment lam 2 x t * localMoment lam 1 y t)
        (Ico 0 T₁) :=
  Iff.rfl

theorem hasUniformSecondMomentControl_def (G : S → S → ℝ) (lam : ℝ → ℕ+ → S → ℝ) (T₁ : ℝ) :
    HasUniformSecondMomentControl G lam T₁ ↔
      (∀ t ∈ Ico 0 T₁, globalMomentENN lam 2 t < ⊤) ∧
      (∀ T ∈ Ico 0 T₁, BddAbove (globalMoment lam 2 '' Icc 0 T)) ∧
      ∀ x, HasSumUniformlyOn
        (fun y t ↦ G x y * localMoment lam 2 x t * localMoment lam 2 y t)
        (fun t ↦ ∑' y : S, G x y * localMoment lam 2 x t * localMoment lam 2 y t)
        (Ico 0 T₁) :=
  Iff.rfl

/-! #### Helper lemmas for positive-integer partial sums and summation swaps -/

private lemma sum_pnat_Icc_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ+ → α) (N : ℕ+) :
    ∑ n ∈ Finset.range (N : ℕ), f n.succPNat = ∑ i ∈ Finset.Icc (1 : ℕ+) N, f i := by
  refine Finset.sum_nbij' (fun n ↦ n.succPNat) (fun i ↦ i.natPred) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_range] at hn
    rw [Finset.mem_Icc]
    refine ⟨one_le, ?_⟩
    change (n.succPNat : ℕ) ≤ (N : ℕ)
    rw [Nat.succPNat_coe]
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_range, PNat.natPred]
    have hle : (i : ℕ) ≤ (N : ℕ) := hi.2
    have hpos : 0 < (i : ℕ) := i.pos
    omega
  · intro n _
    simp
  · intro i _
    simp
  · intro n _
    rfl

private lemma summable_pnat_of_sum_Icc_le {f : ℕ+ → ℝ} (hf : ∀ i, 0 ≤ f i) {C : ℝ}
    (hC : ∀ N : ℕ+, ∑ i ∈ Finset.Icc (1 : ℕ+) N, f i ≤ C) : Summable f := by
  rw [← OrderIso.pnatIsoNat.symm.summable_iff]
  refine summable_of_sum_range_le (c := C) (fun n ↦ hf _) fun N ↦ ?_
  cases N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    have h1 : f 1 ≤ C := by simpa using hC 1
    exact (hf 1).trans h1
  | succ m =>
    have hN : ∑ n ∈ Finset.range (m + 1), f n.succPNat =
        ∑ i ∈ Finset.Icc (1 : ℕ+) ⟨m + 1, Nat.succ_pos m⟩, f i :=
      sum_pnat_Icc_eq_sum_range f ⟨m + 1, Nat.succ_pos m⟩
    change ∑ n ∈ Finset.range (m + 1), f n.succPNat ≤ C
    rw [hN]
    exact hC ⟨m + 1, Nat.succ_pos m⟩

private lemma tsum_pnat_le_of_sum_Icc_le {f : ℕ+ → ℝ} (hf : ∀ i, 0 ≤ f i) {C : ℝ}
    (hC : ∀ N : ℕ+, ∑ i ∈ Finset.Icc (1 : ℕ+) N, f i ≤ C) : ∑' i : ℕ+, f i ≤ C := by
  rw [← Equiv.tsum_eq OrderIso.pnatIsoNat.symm.toEquiv f]
  refine Real.tsum_le_of_sum_range_le (fun n ↦ hf _) fun N ↦ ?_
  cases N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    have h1 : f 1 ≤ C := by simpa using hC 1
    exact (hf 1).trans h1
  | succ m =>
    have hN : ∑ n ∈ Finset.range (m + 1), f n.succPNat =
        ∑ i ∈ Finset.Icc (1 : ℕ+) ⟨m + 1, Nat.succ_pos m⟩, f i :=
      sum_pnat_Icc_eq_sum_range f ⟨m + 1, Nat.succ_pos m⟩
    change ∑ n ∈ Finset.range (m + 1), f n.succPNat ≤ C
    rw [hN]
    exact hC ⟨m + 1, Nat.succ_pos m⟩

private lemma tendsto_sum_Icc_pnat_tsum {f : ℕ+ → ℝ} (hs : Summable f) :
    Tendsto (fun N : ℕ+ ↦ ∑ i ∈ Finset.Icc (1 : ℕ+) N, f i) atTop (𝓝 (∑' i : ℕ+, f i)) := by
  have hs' : Summable (fun n : ℕ ↦ f n.succPNat) :=
    OrderIso.pnatIsoNat.symm.summable_iff.2 hs
  have ht : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, f k.succPNat) atTop
      (𝓝 (∑' k : ℕ, f k.succPNat)) := hs'.hasSum.tendsto_sum_nat
  have htsum : (∑' k : ℕ, f k.succPNat) = ∑' i : ℕ+, f i :=
    Equiv.tsum_eq OrderIso.pnatIsoNat.symm.toEquiv f
  rw [htsum] at ht
  have hcomp : Tendsto (fun N : ℕ+ ↦ (N : ℕ)) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨⟨max b 1, by omega⟩, fun N hN ↦ by
      have : max b 1 ≤ (N : ℕ) := hN
      omega⟩
  refine (ht.comp hcomp).congr' ?_
  filter_upwards with N
  exact sum_pnat_Icc_eq_sum_range f N

private lemma sum_Icc_sum_Ico_eq_sum_filter {α : Type*} [AddCommMonoid α]
    (N : ℕ+) (F : ℕ+ → ℕ+ → α) :
    ∑ i ∈ Finset.Icc (1 : ℕ+) N, ∑ j ∈ Finset.Ico (1 : ℕ+) i, F j (i - j) =
      ∑ j ∈ Finset.Icc (1 : ℕ+) N,
        ∑ z ∈ (Finset.Icc (1 : ℕ+) N).filter (fun z : ℕ+ ↦ j + z ≤ N), F j z := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun p : Σ _ : ℕ+, ℕ+ ↦ (⟨p.2, p.1 - p.2⟩ : Σ _ : ℕ+, ℕ+))
    (fun q : Σ _ : ℕ+, ℕ+ ↦ (⟨q.1 + q.2, q.1⟩ : Σ _ : ℕ+, ℕ+)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hp
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ico] at hp
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨one_le, hp.2.2.le.trans hp.1.2⟩,
      ⟨one_le, (PNat.sub_le i j).trans hp.1.2⟩, ?_⟩
    change j + (i - j) ≤ N
    rw [PNat.add_sub_of_lt hp.2.2]
    exact hp.1.2
  · rintro ⟨j, z⟩ hq
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Icc] at hq
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ico]
    exact ⟨⟨one_le, hq.2.2⟩, ⟨one_le, PNat.lt_add_right j z⟩⟩
  · rintro ⟨i, j⟩ hp
    rw [Finset.mem_sigma, Finset.mem_Ico] at hp
    ext
    · simp only [PNat.add_sub_of_lt hp.2.2]
    · rfl
  · rintro ⟨j, z⟩ _
    ext
    · rfl
    · simp only [add_comm j z, PNat.add_sub]
  · intro _ _
    rfl

private lemma mem_filter_add_le_iff {j N z : ℕ+} :
    z ∈ (Finset.Icc (1 : ℕ+) N).filter (fun w : ℕ+ ↦ j + w ≤ N) ↔ j + z ≤ N := by
  rw [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨one_le, ?_⟩, h⟩⟩
  exact (PNat.lt_add_left z j).le.trans h

private lemma hasDerivWithinAt_pnat_sum_Ico {S : Type*} {G : S → S → ℝ} {lam : ℝ → ℕ+ → S → ℝ}
    {T₁ : ℝ} (hsol : IsSpatialCoagSol G lam T₁) (N : ℕ+) (p : ℕ+ → ℝ) (x : S)
    {t : ℝ} (ht : t ∈ Ico 0 T₁) :
    HasDerivWithinAt
      (fun s ↦ ∑ i ∈ Finset.Icc (1 : ℕ+) N, p i * lam s i x)
      (∑ i ∈ Finset.Icc (1 : ℕ+) N, p i * spatialCoagRHS G lam t i x)
      (Ico 0 T₁) t :=
  HasDerivWithinAt.fun_sum (u := Finset.Icc (1 : ℕ+) N)
    (A := fun i s ↦ p i * lam s i x)
    (A' := fun i ↦ p i * spatialCoagRHS G lam t i x) fun i _ ↦
    (hsol.2.2.2.2 t ht i x).const_mul (p i)

private noncomputable def m1N (lam : ℝ → ℕ+ → S → ℝ) (N : ℕ+) (x : S) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) * lam s i x

private noncomputable def m1Rem (G : S → S → ℝ) (lam : ℝ → ℕ+ → S → ℝ)
    (N : ℕ+) (x : S) (s : ℝ) : ℝ :=
  ∑' y : S, ∑ j ∈ Finset.Icc (1 : ℕ+) N,
    ∑' z : ↥((Finset.Icc (1 : ℕ+) N).filter (fun w : ℕ+ ↦ j + w ≤ N) : Set ℕ+)ᶜ,
      ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y

private lemma m1Rem_nonneg {G : S → S → ℝ} {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : ∀ x y, 0 ≤ G x y)
    (N : ℕ+) (x : S) {s : ℝ} (hs : s ∈ Ico 0 T₁) : 0 ≤ m1Rem G lam N x s :=
  tsum_nonneg fun y ↦ Finset.sum_nonneg fun j _ ↦ tsum_nonneg fun z ↦
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
      (hG x y)) (hsol.1 s hs j x)) (hsol.1 s hs z y)

private lemma hasDerivWithinAt_m1N {G : S → S → ℝ} {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : ∀ x y, 0 ≤ G x y)
    (N : ℕ+) (x : S) {s : ℝ} (hs : s ∈ Ico 0 T₁) :
    HasDerivWithinAt (m1N lam N x) (-m1Rem G lam N x s) (Ico 0 T₁) s := by
  have hd := hasDerivWithinAt_pnat_sum_Ico hsol N (fun i ↦ ((i : ℕ) : ℝ)) x hs
  change HasDerivWithinAt
    (fun s ↦ ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) * lam s i x) _ _ _
  refine hd.congr_deriv ?_
  simp only [spatialCoagRHS_def, mul_sub, Finset.sum_sub_distrib]
  have hgain_sum : ∀ i ∈ Finset.Icc (1 : ℕ+) N,
      Summable fun y : S ↦ ((i : ℕ) : ℝ) * ∑ j ∈ Finset.Ico (1 : ℕ+) i,
        (((j : ℕ) : ℝ) / ((i : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((i - j : ℕ+) : ℕ) : ℝ)) *
          G x y * lam s j x * lam s (i - j) y :=
    fun i _ ↦ (hsol.2.1 s hs i x).mul_left ((i : ℕ) : ℝ)
  have hterm (i : ℕ+) (y : S) :
      ((i : ℕ) : ℝ) * ∑ j ∈ Finset.Ico (1 : ℕ+) i,
        (((j : ℕ) : ℝ) / ((i : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((i - j : ℕ+) : ℕ) : ℝ)) *
          G x y * lam s j x * lam s (i - j) y =
        ∑ j ∈ Finset.Ico (1 : ℕ+) i,
          ((j : ℕ) : ℝ) ^ 2 * (((i - j : ℕ+) : ℕ) : ℝ) * G x y * lam s j x *
            lam s (i - j) y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hi0 : ((i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 i.ne_zero
    field_simp
  have hgain_eq :
      ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) * spatialCoagGain G lam s i x =
        ∑' y : S, ∑ j ∈ Finset.Icc (1 : ℕ+) N,
          ∑ z ∈ (Finset.Icc (1 : ℕ+) N).filter (fun z ↦ j + z ≤ N),
            ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y := by
    simp_rw [spatialCoagGain_def, ← Summable.tsum_mul_left _ (hsol.2.1 s hs _ x)]
    rw [← Summable.tsum_finsetSum hgain_sum]
    refine tsum_congr fun y ↦ ?_
    simp_rw [hterm _ y]
    exact sum_Icc_sum_Ico_eq_sum_filter N
      (fun j z ↦ ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y)
  have hloss_sum : ∀ j ∈ Finset.Icc (1 : ℕ+) N,
      Summable fun y : S ↦ ((j : ℕ) : ℝ) ^ 2 * lam s j x *
        ∑' z : ℕ+, ((z : ℕ) : ℝ) * G x y * lam s z y :=
    fun j _ ↦ (hsol.2.2.2.1 s hs x).mul_left (((j : ℕ) : ℝ) ^ 2 * lam s j x)
  have hloss_eq :
      ∑ j ∈ Finset.Icc (1 : ℕ+) N, ((j : ℕ) : ℝ) * spatialCoagLoss G lam s j x =
        ∑' y : S, ∑ j ∈ Finset.Icc (1 : ℕ+) N,
          ∑' z : ℕ+, ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y := by
    have h1 (j : ℕ+) : ((j : ℕ) : ℝ) * spatialCoagLoss G lam s j x =
        ∑' y : S, ((j : ℕ) : ℝ) ^ 2 * lam s j x *
          ∑' z : ℕ+, ((z : ℕ) : ℝ) * G x y * lam s z y := by
      rw [spatialCoagLoss_def]
      calc ((j : ℕ) : ℝ) * (((j : ℕ) : ℝ) * lam s j x *
            ∑' y : S, ∑' z : ℕ+, ((z : ℕ) : ℝ) * G x y * lam s z y)
          = (((j : ℕ) : ℝ) ^ 2 * lam s j x) *
              ∑' y : S, ∑' z : ℕ+, ((z : ℕ) : ℝ) * G x y * lam s z y := by ring
        _ = ∑' y : S, ((j : ℕ) : ℝ) ^ 2 * lam s j x *
              ∑' z : ℕ+, ((z : ℕ) : ℝ) * G x y * lam s z y :=
            ((hsol.2.2.2.1 s hs x).tsum_mul_left _).symm
    simp_rw [h1]
    rw [← Summable.tsum_finsetSum hloss_sum]
    refine tsum_congr fun y ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← (hsol.2.2.1 s hs x y).tsum_mul_left (((j : ℕ) : ℝ) ^ 2 * lam s j x)]
    refine tsum_congr fun z ↦ ?_
    ring
  have hgain_y : Summable fun y : S ↦ ∑ j ∈ Finset.Icc (1 : ℕ+) N,
      ∑ z ∈ (Finset.Icc (1 : ℕ+) N).filter (fun z ↦ j + z ≤ N),
        ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y := by
    refine (hasSum_sum fun i hi ↦ (hgain_sum i hi).hasSum).summable.congr fun y ↦ ?_
    simp_rw [hterm _ y]
    exact sum_Icc_sum_Ico_eq_sum_filter N
      (fun j z ↦ ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y)
  have hloss_y : Summable fun y : S ↦ ∑ j ∈ Finset.Icc (1 : ℕ+) N,
      ∑' z : ℕ+, ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y := by
    refine (hasSum_sum fun j hj ↦ (hloss_sum j hj).hasSum).summable.congr fun y ↦
      Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← (hsol.2.2.1 s hs x y).tsum_mul_left (((j : ℕ) : ℝ) ^ 2 * lam s j x)]
    refine tsum_congr fun z ↦ ?_
    ring
  have hsplit_y (y : S) :
      (∑ j ∈ Finset.Icc (1 : ℕ+) N,
          ∑ z ∈ (Finset.Icc (1 : ℕ+) N).filter (fun z ↦ j + z ≤ N),
            ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y) +
        (∑ j ∈ Finset.Icc (1 : ℕ+) N,
          ∑' z : ↥((Finset.Icc (1 : ℕ+) N).filter (fun w : ℕ+ ↦ j + w ≤ N) : Set ℕ+)ᶜ,
            ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y) =
        ∑ j ∈ Finset.Icc (1 : ℕ+) N,
          ∑' z : ℕ+, ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hzs : Summable fun z : ℕ+ ↦
        ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y := by
      refine ((hsol.2.2.1 s hs x y).mul_left (((j : ℕ) : ℝ) ^ 2 * lam s j x)).congr fun z ↦ ?_
      ring
    exact hzs.sum_add_tsum_subtype_compl _
  have hR_sum : Summable fun y : S ↦ ∑ j ∈ Finset.Icc (1 : ℕ+) N,
      ∑' z : ↥((Finset.Icc (1 : ℕ+) N).filter (fun w : ℕ+ ↦ j + w ≤ N) : Set ℕ+)ᶜ,
        ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y := by
    refine Summable.of_nonneg_of_le (fun y ↦ Finset.sum_nonneg fun j _ ↦ tsum_nonneg fun z ↦
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
        (hG x y)) (hsol.1 s hs j x)) (hsol.1 s hs z y)) (fun y ↦ ?_) hloss_y
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hzs : Summable fun z : ℕ+ ↦
        ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y := by
      refine ((hsol.2.2.1 s hs x y).mul_left (((j : ℕ) : ℝ) ^ 2 * lam s j x)).congr fun z ↦ ?_
      ring
    let Tset : Set ℕ+ := ((Finset.Icc (1 : ℕ+) N).filter (fun w : ℕ+ ↦ j + w ≤ N) : Set ℕ+)ᶜ
    rw [tsum_subtype Tset fun z : ℕ+ ↦
      ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y]
    refine (hzs.indicator Tset).tsum_le_tsum (fun z ↦ Set.indicator_le_self' (fun _ _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
        (hG x y)) (hsol.1 s hs j x)) (hsol.1 s hs z y)) z) hzs
  rw [hgain_eq, hloss_eq]
  have hadd := hgain_y.tsum_add hR_sum
  have htot : (∑' y : S, ∑ j ∈ Finset.Icc (1 : ℕ+) N,
      ∑ z ∈ (Finset.Icc (1 : ℕ+) N).filter (fun z ↦ j + z ≤ N),
        ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y) + m1Rem G lam N x s =
      ∑' y : S, ∑ j ∈ Finset.Icc (1 : ℕ+) N,
        ∑' z : ℕ+, ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y := by
    dsimp only [m1Rem]
    rw [← hadd]
    exact tsum_congr hsplit_y
  linarith

/-- For every spatial solution on $[0, T_1)$ with a bounded nonnegative kernel and finite initial
first moments, the local and global first moments are nonincreasing:
$m_1(x, t) \le m_1(x, 0)$ and $M_1(t) \le M_1(0)$. -/
theorem localMoment_one_le_init {G : S → S → ℝ} {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁)
    (hG : ∀ x y, 0 ≤ G x y)
    (hIC : ∀ x, localMomentENN lam 1 x 0 < ⊤)
    {t : ℝ} (ht : t ∈ Ico 0 T₁) (x : S) :
    localMomentENN lam 1 x t < ⊤ ∧ localMoment lam 1 x t ≤ localMoment lam 1 x 0 := by
  have hT₁ : 0 < T₁ := ht.1.trans_lt ht.2
  have hmonoN (N : ℕ+) : m1N lam N x t ≤ localMoment lam 1 x 0 := by
    have hle0 : m1N lam N x t ≤ m1N lam N x 0 := by
      refine image_le_of_deriv_right_le_deriv_boundary (f := m1N lam N x)
        (f' := fun s ↦ -m1Rem G lam N x s) (a := 0) (b := t)
        (B := fun _ ↦ m1N lam N x 0) (B' := fun _ ↦ 0) ?_ ?_ le_rfl continuousOn_const
        (fun _ _ ↦ hasDerivWithinAt_const _ _ _) ?_ (right_mem_Icc.2 ht.1)
      · exact fun s hs ↦ (hasDerivWithinAt_m1N hsol hG N x
          ⟨hs.1, hs.2.trans_lt ht.2⟩).continuousWithinAt.mono (Icc_subset_Ico_right ht.2)
      · intro s hs
        have hst : s < t := hs.2
        have hs' : s ∈ Ico 0 T₁ := ⟨hs.1, lt_trans hst ht.2⟩
        refine (hasDerivWithinAt_m1N hsol hG N x hs').mono_of_mem_nhdsWithin ?_
        exact Filter.mem_of_superset (inter_mem_nhdsWithin (Ici s) (Iio_mem_nhds hs'.2))
          fun u hu ↦ ⟨hs'.1.trans hu.1, hu.2⟩
      · exact fun s hs ↦ neg_nonpos.2 (m1Rem_nonneg hsol hG N x ⟨hs.1, lt_trans hs.2 ht.2⟩)
    refine hle0.trans ?_
    have hs0 := (localMomentENN_lt_top_iff (fun i ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i x)).1 (hIC x)
    have hle_tsum := hs0.sum_le_tsum (Finset.Icc 1 N) fun i _ ↦
      mul_nonneg (by positivity) (hsol.1 0 ⟨le_rfl, hT₁⟩ i x)
    simpa [m1N, localMoment_def] using hle_tsum
  have hsum : Summable fun i : ℕ+ ↦ ((i : ℕ) : ℝ) * lam t i x :=
    summable_pnat_of_sum_Icc_le (fun i ↦ mul_nonneg (by positivity) (hsol.1 t ht i x)) hmonoN
  have hle : localMoment lam 1 x t ≤ localMoment lam 1 x 0 := by
    rw [localMoment_def]
    simpa only [pow_one] using tsum_pnat_le_of_sum_Icc_le
      (fun i ↦ mul_nonneg (by positivity) (hsol.1 t ht i x)) hmonoN
  exact ⟨(localMomentENN_lt_top_iff (fun i ↦ hsol.1 t ht i x)).2 (by simpa using hsum), hle⟩

lemma globalMomentENN_one_le_init {G : S → S → ℝ} {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : ∀ x y, 0 ≤ G x y)
    (hIC : globalMomentENN lam 1 0 < ⊤) {t : ℝ} (ht : t ∈ Ico 0 T₁) :
    globalMomentENN lam 1 t ≤ globalMomentENN lam 1 0 := by
  have hT₁ : 0 < T₁ := ht.1.trans_lt ht.2
  have hIC_loc : ∀ x, localMomentENN lam 1 x 0 < ⊤ :=
    fun x ↦ ENNReal.lt_top_of_tsum_ne_top hIC.ne x
  refine tsum_le_tsum fun x ↦ ?_
  have h1 := localMoment_one_le_init hsol hG hIC_loc ht x
  rw [← ofReal_localMoment_eq (fun i ↦ hsol.1 t ht i x) h1.1,
    ← ofReal_localMoment_eq (fun i ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i x) (hIC_loc x)]
  exact ENNReal.ofReal_le_ofReal h1.2

lemma globalMoment_one_le_init {G : S → S → ℝ} {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : ∀ x y, 0 ≤ G x y)
    (hIC : globalMomentENN lam 1 0 < ⊤) {t : ℝ} (ht : t ∈ Ico 0 T₁) :
    globalMomentENN lam 1 t < ⊤ ∧ globalMoment lam 1 t ≤ globalMoment lam 1 0 := by
  have hleENN := (globalMomentENN_one_le_init hsol hG hIC ht).trans_lt hIC
  have hT₁ : 0 < T₁ := ht.1.trans_lt ht.2
  refine ⟨hleENN, ?_⟩
  rw [← toReal_globalMomentENN (fun i x ↦ hsol.1 t ht i x) hleENN,
    ← toReal_globalMomentENN (fun i x ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i x) hIC]
  exact ENNReal.toReal_mono hIC.ne (globalMomentENN_one_le_init hsol hG hIC ht)

/-- Remark: if $G \le B$ is bounded nonnegative, $\lambda$ solves the spatial Smoluchowski
equation on $[0, T_1)$ with finite initial global first moment $M_1(0) < \infty$, and every site
second moment $m_2(x, \cdot)$ is uniformly bounded on $[0, T_1)$, then condition (A1) holds
automatically. -/
theorem hasUniformFirstMomentControl_of_bdd {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC : globalMomentENN lam 1 0 < ⊤)
    (hm2_fin : ∀ t ∈ Ico 0 T₁, ∀ x, localMomentENN lam 2 x t < ⊤)
    (hm2_bdd : ∀ x, BddAbove (localMoment lam 2 x '' Ico 0 T₁)) :
    HasUniformFirstMomentControl G lam T₁ := by
  by_cases hT₁ : 0 < T₁
  · have hIC_loc : ∀ x, localMomentENN lam 1 x 0 < ⊤ :=
      fun x ↦ ENNReal.lt_top_of_tsum_ne_top hIC.ne x
    have hIC_sum : Summable fun y : S ↦ localMoment lam 1 y 0 :=
      ((globalMomentENN_lt_top_iff (fun i x ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i x)).1 hIC).2
    refine ⟨fun t ht x ↦ ⟨(localMoment_one_le_init hsol hG.1 hIC_loc ht x).1, hm2_fin t ht x⟩,
      fun x T hT ↦ (hm2_bdd x).mono (Set.image_mono (Icc_subset_Ico_right hT.2)), fun x ↦ ?_⟩
    obtain ⟨Cx, hCx⟩ := hm2_bdd x
    have hCx0 : 0 ≤ Cx := by
      have h0 := hCx ⟨0, ⟨le_rfl, hT₁⟩, rfl⟩
      exact (localMoment_nonneg fun i ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i x).trans h0
    have hB0 : 0 ≤ B := (hG.nonneg x x).trans (hG.le x x)
    refine HasSumUniformlyOn.of_norm_le_summable (u := fun y ↦ B * Cx * localMoment lam 1 y 0)
      (hIC_sum.mul_left (B * Cx)) fun y t ht ↦ ?_
    have hnonneg : 0 ≤ G x y * localMoment lam 2 x t * localMoment lam 1 y t :=
      mul_nonneg (mul_nonneg (hG.1 x y) (localMoment_nonneg fun i ↦ hsol.1 t ht i x))
        (localMoment_nonneg fun i ↦ hsol.1 t ht i y)
    rw [Real.norm_of_nonneg hnonneg]
    have hm2_le : localMoment lam 2 x t ≤ Cx := hCx ⟨t, ht, rfl⟩
    have hm1_le : localMoment lam 1 y t ≤ localMoment lam 1 y 0 :=
      (localMoment_one_le_init hsol hG.1 hIC_loc ht y).2
    have hG_le : G x y ≤ B := hG.2 x y
    calc G x y * localMoment lam 2 x t * localMoment lam 1 y t
        ≤ B * Cx * localMoment lam 1 y t := by
          gcongr
          · exact localMoment_nonneg fun i ↦ hsol.1 t ht i y
          · exact localMoment_nonneg fun i ↦ hsol.1 t ht i x
      _ ≤ B * Cx * localMoment lam 1 y 0 := by gcongr
  · refine ⟨fun t ht ↦ False.elim (hT₁ (ht.1.trans_lt ht.2)),
      fun x T hT ↦ False.elim (hT₁ (hT.1.trans_lt hT.2)), fun x ↦ ?_⟩
    have hemp : Ico 0 T₁ = ∅ := Ico_eq_empty hT₁
    rw [hemp]
    exact HasSumUniformlyOn.of_norm_le_summable (u := fun _ : S ↦ (0 : ℝ)) summable_zero
      fun _ _ ht ↦ False.elim ht

/-- Proposition (local mass conservation): $m_1(x, t) = m_1(x, 0)$ on $[0, T_1)$ for any
spatial solution with a bounded nonnegative kernel, finite initial mass, and local second-moment
control (A1). -/
theorem localMoment_one_eq_init {G : S → S → ℝ} {B : ℝ} {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC : globalMomentENN lam 1 0 < ⊤)
    (hA1 : HasUniformFirstMomentControl G lam T₁)
    {t : ℝ} (ht : t ∈ Ico 0 T₁) (x : S) :
    localMoment lam 1 x t = localMoment lam 1 x 0 := by
  have hT₁ : 0 < T₁ := ht.1.trans_lt ht.2
  have hIC_loc : ∀ y, localMomentENN lam 1 y 0 < ⊤ :=
    fun y ↦ ENNReal.lt_top_of_tsum_ne_top hIC.ne y
  have hIC_sum : Summable fun y : S ↦ localMoment lam 1 y 0 :=
    ((globalMomentENN_lt_top_iff (fun i y ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i y)).1 hIC).2
  have hm1_t := localMoment_one_le_init hsol hG.1 hIC_loc ht x
  refine le_antisymm hm1_t.2 ?_
  obtain ⟨Cx, hCx⟩ := hA1.2.1 x t ⟨ht.1, ht.2⟩
  have hB0 : 0 ≤ B := (hG.nonneg x x).trans (hG.le x x)
  have hCx0 : 0 ≤ Cx := by
    have h0 := hCx ⟨0, ⟨le_rfl, ht.1⟩, rfl⟩
    exact (localMoment_nonneg fun i ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i x).trans h0
  have hRN_le (N : ℕ+) (s : ℝ) (hs : s ∈ Icc 0 t) :
      m1Rem G lam N x s ≤ B * Cx * globalMoment lam 1 0 := by
    have hs' : s ∈ Ico 0 T₁ := ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hm2s : localMoment lam 2 x s ≤ Cx := hCx ⟨s, hs, rfl⟩
    have hm1_sum : ∀ y : S, Summable fun z : ℕ+ ↦ ((z : ℕ) : ℝ) * lam s z y := by
      intro y
      have h1 := (localMomentENN_lt_top_iff (fun i ↦ hsol.1 s hs' i y)).1
        (localMoment_one_le_init hsol hG.1 hIC_loc hs' y).1
      simpa only [pow_one] using h1
    have hm2_sum : Summable fun j : ℕ+ ↦ ((j : ℕ) : ℝ) ^ 2 * lam s j x :=
      (localMomentENN_lt_top_iff (fun i ↦ hsol.1 s hs' i x)).1 (hA1.1 s hs' x).2
    have hterm_le (y : S) :
        (∑ j ∈ Finset.Icc (1 : ℕ+) N,
          ∑' z : ↥((Finset.Icc (1 : ℕ+) N).filter (fun w : ℕ+ ↦ j + w ≤ N) : Set ℕ+)ᶜ,
            ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y) ≤
          B * Cx * localMoment lam 1 y 0 := by
      calc ∑ j ∈ Finset.Icc (1 : ℕ+) N,
            ∑' z : ↥((Finset.Icc (1 : ℕ+) N).filter (fun w : ℕ+ ↦ j + w ≤ N) : Set ℕ+)ᶜ,
              ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y
          ≤ ∑ j ∈ Finset.Icc (1 : ℕ+) N,
              ∑' z : ℕ+, ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hzs : Summable fun z : ℕ+ ↦
                ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y := by
              refine ((hsol.2.2.1 s hs' x y).mul_left (((j : ℕ) : ℝ) ^ 2 * lam s j x)).congr
                fun z ↦ ?_
              ring
            let Tset : Set ℕ+ :=
              ((Finset.Icc (1 : ℕ+) N).filter (fun w : ℕ+ ↦ j + w ≤ N) : Set ℕ+)ᶜ
            change (∑' z : Tset,
              ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y) ≤ _
            rw [tsum_subtype Tset fun z : ℕ+ ↦
              ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y]
            refine (hzs.indicator Tset).tsum_le_tsum (fun z ↦ Set.indicator_le_self' (fun _ _ ↦
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
                (hG.nonneg x y)) (hsol.1 s hs' j x)) (hsol.1 s hs' z y)) z) hzs
        _ = ∑ j ∈ Finset.Icc (1 : ℕ+) N,
              ((j : ℕ) : ℝ) ^ 2 * lam s j x * G x y * localMoment lam 1 y s := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [localMoment_def]
            simp_rw [pow_one, ← (hm1_sum y).tsum_mul_left (((j : ℕ) : ℝ) ^ 2 * lam s j x * G x y)]
            refine tsum_congr fun z ↦ ?_
            ring
        _ ≤ localMoment lam 2 x s * G x y * localMoment lam 1 y s := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (hG.nonneg x y))
              (localMoment_nonneg fun i ↦ hsol.1 s hs' i y)
            exact hm2_sum.sum_le_tsum _ fun j _ ↦ mul_nonneg (by positivity) (hsol.1 s hs' j x)
        _ ≤ Cx * B * localMoment lam 1 y 0 := by
            have hm1y : localMoment lam 1 y s ≤ localMoment lam 1 y 0 :=
              (localMoment_one_le_init hsol hG.1 hIC_loc hs' y).2
            have hm1y0 : 0 ≤ localMoment lam 1 y s :=
              localMoment_nonneg fun i ↦ hsol.1 s hs' i y
            calc localMoment lam 2 x s * G x y * localMoment lam 1 y s
                ≤ Cx * B * localMoment lam 1 y s :=
                  mul_le_mul (mul_le_mul hm2s (hG.le x y) (hG.nonneg x y) hCx0) le_rfl hm1y0
                    (mul_nonneg hCx0 hB0)
              _ ≤ Cx * B * localMoment lam 1 y 0 :=
                  mul_le_mul_of_nonneg_left hm1y (mul_nonneg hCx0 hB0)
        _ = B * Cx * localMoment lam 1 y 0 := by ring
    have hR_le_sum := Summable.tsum_le_tsum hterm_le
      (Summable.of_nonneg_of_le (fun y ↦ Finset.sum_nonneg fun j _ ↦ tsum_nonneg fun z ↦
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
          (hG.nonneg x y)) (hsol.1 s hs' j x)) (hsol.1 s hs' z y)) hterm_le
        (hIC_sum.mul_left (B * Cx))) (hIC_sum.mul_left (B * Cx))
    rw [(hIC_sum.tsum_mul_left (B * Cx))] at hR_le_sum
    exact hR_le_sum
  have hS_sub (N : ℕ+) :
      m1N lam N x 0 - m1N lam N x t ≤ ∫ s in 0..t, m1Rem G lam N x s := by
    have hcont : ContinuousOn (fun s ↦ -m1N lam N x s) (Icc 0 t) :=
      ContinuousOn.neg (continuousOn_finsetSum _ fun i _ ↦ ContinuousOn.mul continuousOn_const
        (fun s hs ↦ (hsol.2.2.2.2 s ⟨hs.1, hs.2.trans_lt ht.2⟩ i x).continuousWithinAt.mono
          (Icc_subset_Ico_right ht.2)))
    have hder : ∀ s ∈ Ioo 0 t,
        HasDerivWithinAt (fun s ↦ -m1N lam N x s) (m1Rem G lam N x s) (Ioi s) s := by
      intro s hs
      have hs0 : (0 : ℝ) < s := hs.1
      have hst : s < t := hs.2
      have hs' : s ∈ Ico 0 T₁ := ⟨hs0.le, lt_trans hst ht.2⟩
      have hnhds : Ico 0 T₁ ∈ 𝓝 s := Ico_mem_nhds hs0 (lt_trans hst ht.2)
      have hd := ((hasDerivWithinAt_m1N hsol hG.1 N x hs').hasDerivAt hnhds).fun_neg
      exact (hd.hasDerivWithinAt (s := Ioi s)).congr_deriv (neg_neg _)
    have hint : IntervalIntegrable (m1Rem G lam N x) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
      exact intervalIntegral.integrableOn_deriv_right_of_nonneg hcont hder
        fun s hs ↦ m1Rem_nonneg hsol hG.1 N x ⟨hs.1.le, lt_trans hs.2 ht.2⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hcont hder hint
    linarith
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ B * Cx * globalMoment lam 1 0) volume 0 t :=
    intervalIntegrable_const
  have hR_tendsto : ∀ s ∈ Icc 0 t, Tendsto (fun N : ℕ+ ↦ m1Rem G lam N x s) atTop (𝓝 0) := by
    intro s hs
    have hs' : s ∈ Ico 0 T₁ := ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hsum_triple : Summable fun p : S × ℕ+ × ℕ+ ↦
        ((p.2.1 : ℕ) : ℝ) ^ 2 * ((p.2.2 : ℕ) : ℝ) * G x p.1 * lam s p.2.1 x *
          lam s p.2.2 p.1 := by
      have hnn : ∀ p : S × ℕ+ × ℕ+, 0 ≤ ((p.2.1 : ℕ) : ℝ) ^ 2 * ((p.2.2 : ℕ) : ℝ) * G x p.1 *
          lam s p.2.1 x * lam s p.2.2 p.1 := fun p ↦ mul_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (by positivity) (by positivity)) (hG.nonneg x p.1))
        (hsol.1 s hs' p.2.1 x)) (hsol.1 s hs' p.2.2 p.1)
      have hrew_loc (y : S) (hm1y : Summable fun z : ℕ+ ↦ ((z : ℕ) : ℝ) * lam s z y)
          (j : ℕ+) :
          (∑' z : ℕ+, ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y) =
            (G x y * localMoment lam 1 y s) * (((j : ℕ) : ℝ) ^ 2 * lam s j x) := by
        calc (∑' z : ℕ+, ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y)
            = ∑' z : ℕ+, (G x y * (((j : ℕ) : ℝ) ^ 2 * lam s j x)) *
                (((z : ℕ) : ℝ) * lam s z y) := tsum_congr fun z ↦ by ring
          _ = (G x y * (((j : ℕ) : ℝ) ^ 2 * lam s j x)) *
                ∑' z : ℕ+, ((z : ℕ) : ℝ) * lam s z y := hm1y.tsum_mul_left _
          _ = (G x y * localMoment lam 1 y s) * (((j : ℕ) : ℝ) ^ 2 * lam s j x) := by
                rw [localMoment_def]
                simp_rw [pow_one]
                ring
      rw [summable_prod_of_nonneg hnn]
      refine ⟨fun y ↦ ?_, ?_⟩
      · rw [summable_prod_of_nonneg (fun q ↦ hnn (y, q))]
        have hm1y : Summable fun z : ℕ+ ↦ ((z : ℕ) : ℝ) * lam s z y := by
          have h1 := (localMomentENN_lt_top_iff (fun i ↦ hsol.1 s hs' i y)).1
            (localMoment_one_le_init hsol hG.1 hIC_loc hs' y).1
          simpa only [pow_one] using h1
        have hm2x : Summable fun j : ℕ+ ↦ ((j : ℕ) : ℝ) ^ 2 * lam s j x :=
          (localMomentENN_lt_top_iff (fun i ↦ hsol.1 s hs' i x)).1 (hA1.1 s hs' x).2
        refine ⟨fun j ↦ ((hm1y.mul_left (((j : ℕ) : ℝ) ^ 2 * G x y * lam s j x)).congr
          fun z ↦ by ring), ?_⟩
        simp_rw [hrew_loc y hm1y]
        exact hm2x.mul_left _
      · have hm1_loc : ∀ y, Summable fun z : ℕ+ ↦ ((z : ℕ) : ℝ) * lam s z y := by
          intro y
          have h1 := (localMomentENN_lt_top_iff (fun i ↦ hsol.1 s hs' i y)).1
            (localMoment_one_le_init hsol hG.1 hIC_loc hs' y).1
          simpa only [pow_one] using h1
        have hm2x : Summable fun j : ℕ+ ↦ ((j : ℕ) : ℝ) ^ 2 * lam s j x :=
          (localMomentENN_lt_top_iff (fun i ↦ hsol.1 s hs' i x)).1 (hA1.1 s hs' x).2
        refine Summable.of_nonneg_of_le (fun y ↦ tsum_nonneg fun q ↦ hnn (y, q))
          (fun y ↦ ?_) (hIC_sum.mul_left (B * Cx))
        have h1 (j : ℕ+) : Summable fun z : ℕ+ ↦
            ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y :=
          ((hm1_loc y).mul_left (((j : ℕ) : ℝ) ^ 2 * G x y * lam s j x)).congr fun z ↦ by ring
        have h2 : Summable fun p : ℕ+ × ℕ+ ↦
            ((p.1 : ℕ) : ℝ) ^ 2 * ((p.2 : ℕ) : ℝ) * G x y * lam s p.1 x * lam s p.2 y := by
          rw [summable_prod_of_nonneg (fun q ↦ hnn (y, q))]
          refine ⟨h1, ?_⟩
          simp_rw [hrew_loc y (hm1_loc y)]
          exact hm2x.mul_left _
        rw [h2.tsum_prod' h1]
        simp_rw [hrew_loc y (hm1_loc y), hm2x.tsum_mul_left, ← localMoment_def]
        have hm2s : localMoment lam 2 x s ≤ Cx := hCx ⟨s, hs, rfl⟩
        have hm1y : localMoment lam 1 y s ≤ localMoment lam 1 y 0 :=
          (localMoment_one_le_init hsol hG.1 hIC_loc hs' y).2
        calc G x y * localMoment lam 1 y s * localMoment lam 2 x s
            ≤ B * localMoment lam 1 y 0 * Cx :=
              mul_le_mul (mul_le_mul (hG.le x y) hm1y
                (localMoment_nonneg fun i ↦ hsol.1 s hs' i y) hB0) hm2s
                (localMoment_nonneg fun i ↦ hsol.1 s hs' i x)
                (mul_nonneg hB0 (localMoment_nonneg fun i ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i y))
          _ = B * Cx * localMoment lam 1 y 0 := by ring
    let fN : ℕ+ → S × ℕ+ × ℕ+ → ℝ := fun N p ↦
      if N < p.2.1 + p.2.2 then
        ((p.2.1 : ℕ) : ℝ) ^ 2 * ((p.2.2 : ℕ) : ℝ) * G x p.1 * lam s p.2.1 x * lam s p.2.2 p.1
      else 0
    have hRN_le_fN (N : ℕ+) : m1Rem G lam N x s ≤ ∑' p : S × ℕ+ × ℕ+, fN N p := by
      have hfN_nonneg (p : S × ℕ+ × ℕ+) : 0 ≤ fN N p := by
        dsimp [fN]
        split_ifs
        · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
            (hG.nonneg x p.1)) (hsol.1 s hs' p.2.1 x)) (hsol.1 s hs' p.2.2 p.1)
        · exact le_rfl
      have hfN_le (p : S × ℕ+ × ℕ+) :
          fN N p ≤ ((p.2.1 : ℕ) : ℝ) ^ 2 * ((p.2.2 : ℕ) : ℝ) * G x p.1 * lam s p.2.1 x *
            lam s p.2.2 p.1 := by
        dsimp [fN]
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
            (hG.nonneg x p.1)) (hsol.1 s hs' p.2.1 x)) (hsol.1 s hs' p.2.2 p.1)
      have hfN_sum : Summable (fN N) :=
        hsum_triple.of_nonneg_of_le hfN_nonneg hfN_le
      have h1 : ∀ y : S, Summable fun q : ℕ+ × ℕ+ ↦ fN N (y, q) :=
        fun y ↦ hfN_sum.prod_factor y
      have h1' : Summable fun y : S ↦ ∑' q : ℕ+ × ℕ+, fN N (y, q) := hfN_sum.prod
      have h2 (y : S) : ∀ j : ℕ+, Summable fun z : ℕ+ ↦ fN N (y, j, z) :=
        fun j ↦ (h1 y).prod_factor j
      have h2' (y : S) : Summable fun j : ℕ+ ↦ ∑' z : ℕ+, fN N (y, j, z) := (h1 y).prod
      rw [hfN_sum.tsum_prod' h1]
      have hcomp (y : S) (j : ℕ+) :
          (∑' z : ↥((Finset.Icc (1 : ℕ+) N).filter (fun w : ℕ+ ↦ j + w ≤ N) : Set ℕ+)ᶜ,
            ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y) =
            ∑' z : ℕ+, fN N (y, j, z) := by
        let Tset : Set ℕ+ :=
          ((Finset.Icc (1 : ℕ+) N).filter (fun w : ℕ+ ↦ j + w ≤ N) : Set ℕ+)ᶜ
        change (∑' z : Tset,
            ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y) =
          ∑' z : ℕ+, fN N (y, j, z)
        rw [tsum_subtype Tset fun z : ℕ+ ↦
          ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y]
        refine tsum_congr fun z ↦ ?_
        have hmem : z ∈ Tset ↔ N < j + z := by
          simp only [Tset, Set.mem_compl_iff, Finset.mem_coe, mem_filter_add_le_iff, not_le]
        by_cases hz : N < j + z
        · rw [Set.indicator_of_mem (hmem.2 hz)]
          simp [fN, hz]
        · rw [Set.indicator_of_notMem (mt hmem.1 hz)]
          simp [fN, hz]
      have hR_sum_y : Summable fun y : S ↦ ∑ j ∈ Finset.Icc (1 : ℕ+) N,
          ∑' z : ↥((Finset.Icc (1 : ℕ+) N).filter (fun w : ℕ+ ↦ j + w ≤ N) : Set ℕ+)ᶜ,
            ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y := by
        refine Summable.of_nonneg_of_le (fun y ↦ Finset.sum_nonneg fun j _ ↦ tsum_nonneg fun z ↦
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
            (hG.nonneg x y)) (hsol.1 s hs' j x)) (hsol.1 s hs' z y)) (fun y ↦ ?_) h1'
        rw [(h1 y).tsum_prod' (h2 y)]
        refine ((h2' y).sum_le_tsum (Finset.Icc (1 : ℕ+) N) fun j _ ↦
          tsum_nonneg fun z ↦ hfN_nonneg (y, j, z)).trans' ?_
        exact Finset.sum_le_sum fun j _ ↦ (hcomp y j).le
      refine hR_sum_y.tsum_le_tsum (fun y ↦ ?_) h1'
      rw [(h1 y).tsum_prod' (h2 y)]
      refine ((h2' y).sum_le_tsum (Finset.Icc (1 : ℕ+) N) fun j _ ↦
        tsum_nonneg fun z ↦ hfN_nonneg (y, j, z)).trans' ?_
      exact Finset.sum_le_sum fun j _ ↦ (hcomp y j).le
    have hlim_fN : Tendsto (fun N : ℕ+ ↦ ∑' p : S × ℕ+ × ℕ+, fN N p) atTop (𝓝 0) := by
      have hzero : (0 : ℝ) = ∑' _ : S × ℕ+ × ℕ+, (0 : ℝ) := by simp
      rw [hzero]
      refine tendsto_tsum_of_dominated_convergence hsum_triple (fun p ↦ ?_) ?_
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (p.2.1 + p.2.2)] with N hN
        have hnot : ¬(N < p.2.1 + p.2.2) := not_lt.2 hN
        simp [fN, hnot]
      · filter_upwards with N p
        dsimp [fN]
        split_ifs
        · exact (Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
            (by positivity)) (hG.nonneg x p.1)) (hsol.1 s hs' p.2.1 x))
            (hsol.1 s hs' p.2.2 p.1))).le
        · simpa using mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
            (by positivity)) (hG.nonneg x p.1)) (hsol.1 s hs' p.2.1 x))
            (hsol.1 s hs' p.2.2 p.1)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_fN
      (Eventually.of_forall fun N ↦ m1Rem_nonneg hsol hG.1 N x hs')
      (Eventually.of_forall hRN_le_fN)
  have hint_tendsto : Tendsto (fun N : ℕ+ ↦ ∫ s in 0..t, m1Rem G lam N x s) atTop (𝓝 0) := by
    have hlim := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (a := 0) (b := t) (μ := volume) (l := atTop) (F := fun N s ↦ m1Rem G lam N x s)
      (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ B * Cx * globalMoment lam 1 0) ?_ ?_ hint_const ?_
    · simpa using hlim
    · filter_upwards with N
      rw [uIoc_of_le ht.1, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine (measurable_deriv (m1N lam N x)).neg.aestronglyMeasurable.congr ?_
      refine (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_
      have hs0 : (0 : ℝ) < s := hs.1
      have hst : s < t := hs.2
      have hmem : Ico 0 T₁ ∈ 𝓝 s := Ico_mem_nhds hs0 (lt_trans hst ht.2)
      have hd := (hasDerivWithinAt_m1N hsol hG.1 N x ⟨hs0.le, lt_trans hst ht.2⟩).hasDerivAt hmem
      simp [hd.deriv]
    · filter_upwards with N
      filter_upwards with s hs
      rw [uIoc_of_le ht.1] at hs
      have hsIcc : s ∈ Icc 0 t := Ioc_subset_Icc_self hs
      rw [Real.norm_of_nonneg (m1Rem_nonneg hsol hG.1 N x ⟨hsIcc.1, hsIcc.2.trans_lt ht.2⟩)]
      exact hRN_le N s hsIcc
    · filter_upwards with s hs
      rw [uIoc_of_le ht.1] at hs
      exact hR_tendsto s (Ioc_subset_Icc_self hs)
  have hS_tendsto : Tendsto (fun N : ℕ+ ↦ m1N lam N x 0 - m1N lam N x t) atTop
      (𝓝 (localMoment lam 1 x 0 - localMoment lam 1 x t)) := by
    have ht0 : Tendsto (fun N : ℕ+ ↦ m1N lam N x 0) atTop (𝓝 (localMoment lam 1 x 0)) := by
      have hs0 := (localMomentENN_lt_top_iff (fun i ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i x)).1 (hIC_loc x)
      simpa only [m1N, localMoment_def, pow_one] using tendsto_sum_Icc_pnat_tsum hs0
    have htt : Tendsto (fun N : ℕ+ ↦ m1N lam N x t) atTop (𝓝 (localMoment lam 1 x t)) := by
      have hst := (localMomentENN_lt_top_iff (fun i ↦ hsol.1 t ht i x)).1 hm1_t.1
      simpa only [m1N, localMoment_def, pow_one] using tendsto_sum_Icc_pnat_tsum hst
    exact ht0.sub htt
  have hdiff_le : localMoment lam 1 x 0 - localMoment lam 1 x t ≤ 0 :=
    le_of_tendsto_of_tendsto' hS_tendsto hint_tendsto hS_sub
  linarith

end MomentControl

end Coagulation
