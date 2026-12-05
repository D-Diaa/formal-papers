module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.MeasurableSpace.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Smooth Non-Flat Curves Near Zero and Infinity

Reusable dyadic asymptotic non-flatness classes $\mathcal{NF}_0$, $\mathcal{NF}_\infty$,
$\mathcal{NF}$, and $\mathcal{NF}^C$ for smooth planar curves $\Gamma(t) = (t, -\gamma(t))$ in
real-variable harmonic analysis, following Victor Lie (*Amer. J. Math.* 137 (2015), 313--364).

## Main declarations

* Reference annuli, punctured neighborhoods, and $C^N(S)$ norms:
  `MeasureTheory.annulusI`, `MeasureTheory.annulusIPos`, `MeasureTheory.annulusINeg`,
  `MeasureTheory.annulusIOpen`, `MeasureTheory.puncturedOriginNbhd`,
  `MeasureTheory.puncturedInftyNbhd`, `MeasureTheory.nonnegInt`, `MeasureTheory.nonposInt`,
  `MeasureTheory.cNorm`, `MeasureTheory.abs_iteratedDeriv_le_cNorm`.
* Branch inverses and non-flat curve classes:
  `MeasureTheory.derivInvOrigin`, `MeasureTheory.derivInvInfty`,
  `MeasureTheory.injOn_deriv_of_deriv_deriv_ne_zero`, `MeasureTheory.NonFlatOriginWitness`,
  `MeasureTheory.IsNonFlatOrigin`, `MeasureTheory.NonFlatInftyWitness`,
  `MeasureTheory.IsNonFlatInfty`, `MeasureTheory.IsNonFlatCurve`,
  `MeasureTheory.IsNonFlatCurveUpToConst`.
* Normalization identities, local inverse theorems, and monomial/affine witnesses:
  `MeasureTheory.NonFlatOriginWitness.deriv_Q_one`, `MeasureTheory.NonFlatOriginWitness.r_one`,
  `MeasureTheory.NonFlatOriginWitness.localInverseRadius`,
  `MeasureTheory.NonFlatOriginWitness.exists_localInverse_of_mem`,
  `MeasureTheory.NonFlatInftyWitness.deriv_Q_one`, `MeasureTheory.NonFlatInftyWitness.r_one`,
  `MeasureTheory.isNonFlatCurve_sq`, `MeasureTheory.isNonFlatCurve_cube`,
  `MeasureTheory.not_isNonFlatCurveUpToConst_id`,
  `MeasureTheory.not_isNonFlatCurveUpToConst_const`.
-/

@[expose] public section

namespace MeasureTheory

section DomainsAndCNorm

open Filter Set
open scoped Topology

/-- The dyadic reference annulus $I := \{s \in \mathbb{R} \mid \frac{1}{4} \le |s| \le 4\}$. -/
def annulusI : Set ℝ := {s : ℝ | (1 : ℝ) / 4 ≤ |s| ∧ |s| ≤ 4}

/-- The positive half of the reference annulus, $I_+ := [\frac{1}{4}, 4]$. -/
noncomputable def annulusIPos : Set ℝ := Set.Icc ((1 : ℝ) / 4) 4

/-- The negative half of the reference annulus, $I_- := [-4, -\frac{1}{4}]$. -/
noncomputable def annulusINeg : Set ℝ := Set.Icc (-4) (-(1 : ℝ) / 4)

/-- The open interior of the reference annulus,
$I^\circ := (-4, -\frac{1}{4}) \cup (\frac{1}{4}, 4)$. -/
noncomputable def annulusIOpen : Set ℝ :=
  Set.Ioo (-4) (-(1 : ℝ) / 4) ∪ Set.Ioo ((1 : ℝ) / 4) 4

/-- The punctured origin neighborhood $\mathcal{V}_\delta := (-\delta, \delta) \setminus \{0\}$. -/
def puncturedOriginNbhd (δ : ℝ) : Set ℝ := Set.Ioo (-δ) δ \ {0}

/-- The punctured infinity neighborhood
$\tilde{\mathcal{V}}_\delta := (-\infty, -\delta) \cup (\delta, \infty)$. -/
def puncturedInftyNbhd (δ : ℝ) : Set ℝ := Set.Iio (-δ) ∪ Set.Ioi δ

/-- The set $\mathbb{Z}_+ := \{j \in \mathbb{Z} \mid 0 \le j\}$ of non-negative integers. -/
def nonnegInt : Set ℤ := {j : ℤ | 0 ≤ j}

/-- The set $\mathbb{Z}_- := \{j \in \mathbb{Z} \mid j \le 0\}$ of non-positive integers. -/
def nonposInt : Set ℤ := {j : ℤ | j ≤ 0}

@[simp, grind =] lemma mem_annulusI_iff {s : ℝ} :
    s ∈ annulusI ↔ (1 : ℝ) / 4 ≤ |s| ∧ |s| ≤ 4 := Iff.rfl

@[simp, grind =] lemma mem_annulusIPos_iff {s : ℝ} :
    s ∈ annulusIPos ↔ (1 : ℝ) / 4 ≤ s ∧ s ≤ 4 := Iff.rfl

@[simp, grind =] lemma mem_annulusINeg_iff {s : ℝ} :
    s ∈ annulusINeg ↔ -4 ≤ s ∧ s ≤ -(1 : ℝ) / 4 := Iff.rfl

@[simp, grind =] lemma mem_annulusIOpen_iff {s : ℝ} :
    s ∈ annulusIOpen ↔ (-4 < s ∧ s < -(1 : ℝ) / 4) ∨ ((1 : ℝ) / 4 < s ∧ s < 4) := Iff.rfl

@[simp, grind =] lemma mem_puncturedOriginNbhd_iff {δ t : ℝ} :
    t ∈ puncturedOriginNbhd δ ↔ (-δ < t ∧ t < δ) ∧ t ≠ 0 := Iff.rfl

@[simp, grind =] lemma mem_puncturedInftyNbhd_iff {δ t : ℝ} :
    t ∈ puncturedInftyNbhd δ ↔ t < -δ ∨ δ < t := Iff.rfl

@[simp, grind =] lemma mem_nonnegInt_iff {j : ℤ} : j ∈ nonnegInt ↔ 0 ≤ j := Iff.rfl

@[simp, grind =] lemma mem_nonposInt_iff {j : ℤ} : j ∈ nonposInt ↔ j ≤ 0 := Iff.rfl

lemma annulusIPos_subset_annulusI : annulusIPos ⊆ annulusI := fun s ⟨h1, h2⟩ ↦ by
  simp only [mem_annulusI_iff, abs_of_nonneg (by linarith : 0 ≤ s)]; exact ⟨h1, h2⟩

lemma annulusINeg_subset_annulusI : annulusINeg ⊆ annulusI := fun s ⟨h1, h2⟩ ↦ by
  simp only [mem_annulusI_iff, abs_of_nonpos (by linarith : s ≤ 0)]
  exact ⟨by linarith, by linarith⟩

/-- The reference annulus `annulusI` is the union of `annulusINeg` and `annulusIPos`. -/
lemma annulusI_eq_union : annulusI = annulusINeg ∪ annulusIPos := by
  ext s; simp only [mem_annulusI_iff, mem_union, mem_annulusINeg_iff, mem_annulusIPos_iff]
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]; exact ⟨Or.inr, fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ by linarith) id⟩
  · rw [abs_of_nonpos hs]; exact ⟨fun ⟨h1, h2⟩ ↦ Or.inl ⟨by linarith, by linarith⟩,
      fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩) (fun ⟨h1, _⟩ ↦ by linarith)⟩

/-- The reference annulus `annulusI` is compact. -/
lemma isCompact_annulusI : IsCompact annulusI := by
  rw [annulusI_eq_union]; exact isCompact_Icc.union isCompact_Icc

lemma isOpen_annulusIOpen : IsOpen annulusIOpen := isOpen_Ioo.union isOpen_Ioo

lemma annulusIOpen_subset_annulusI : annulusIOpen ⊆ annulusI := fun _ h ↦
  h.elim (fun ⟨h1, h2⟩ ↦ annulusINeg_subset_annulusI ⟨h1.le, h2.le⟩)
    (fun ⟨h1, h2⟩ ↦ annulusIPos_subset_annulusI ⟨h1.le, h2.le⟩)

lemma annulusI_mem_nhds {t : ℝ} (ht : t ∈ annulusIOpen) : annulusI ∈ 𝓝 t :=
  Filter.mem_of_superset (isOpen_annulusIOpen.mem_nhds ht) annulusIOpen_subset_annulusI

lemma one_mem_annulusIOpen : (1 : ℝ) ∈ annulusIOpen := Or.inr ⟨by norm_num, by norm_num⟩

lemma two_mem_annulusIOpen : (2 : ℝ) ∈ annulusIOpen := Or.inr ⟨by norm_num, by norm_num⟩

lemma half_mem_annulusIOpen : ((1 : ℝ) / 2) ∈ annulusIOpen := Or.inr ⟨by norm_num, by norm_num⟩

lemma one_mem_annulusI : (1 : ℝ) ∈ annulusI := annulusIOpen_subset_annulusI one_mem_annulusIOpen

lemma two_mem_annulusI : (2 : ℝ) ∈ annulusI := annulusIOpen_subset_annulusI two_mem_annulusIOpen

lemma half_mem_annulusI : ((1 : ℝ) / 2) ∈ annulusI :=
  annulusIOpen_subset_annulusI half_mem_annulusIOpen

lemma annulusI_nonempty : annulusI.Nonempty := ⟨1, one_mem_annulusI⟩

lemma ne_zero_of_mem_annulusI {s : ℝ} (hs : s ∈ annulusI) : s ≠ 0 := by
  rintro rfl; have := hs.1; norm_num at this

lemma neg_mem_annulusI_iff {s : ℝ} : -s ∈ annulusI ↔ s ∈ annulusI := by simp [mem_annulusI_iff]

lemma isOpen_puncturedOriginNbhd (δ : ℝ) : IsOpen (puncturedOriginNbhd δ) :=
  isOpen_Ioo.sdiff isClosed_singleton

lemma isOpen_puncturedInftyNbhd (δ : ℝ) : IsOpen (puncturedInftyNbhd δ) :=
  isOpen_Iio.union isOpen_Ioi

/-- If $4 \cdot 2^{-j} < \delta$ and $t \in I$, then $2^{-j} t \in \mathcal{V}_\delta$. -/
lemma zpow_mul_mem_puncturedOriginNbhd {δ t : ℝ} {j : ℕ}
    (hδ : 4 * (2 : ℝ) ^ (-(j : ℤ)) < δ) (ht : t ∈ annulusI) :
    (2 : ℝ) ^ (-(j : ℤ)) * t ∈ puncturedOriginNbhd δ := by
  have hpow : 0 < (2 : ℝ) ^ (-(j : ℤ)) := zpow_pos (by positivity) _
  have habs : |(2 : ℝ) ^ (-(j : ℤ)) * t| < δ := by
    rw [abs_mul, abs_of_pos hpow]; linarith [mul_le_mul_of_nonneg_left ht.2 hpow.le]
  rw [mem_puncturedOriginNbhd_iff, ← abs_lt]
  exact ⟨habs, mul_ne_zero hpow.ne' (ne_zero_of_mem_annulusI ht)⟩

/-- If $4 \delta < 2^{-j}$ and $t \in I$, then $2^{-j} t \in \tilde{\mathcal{V}}_\delta$. -/
lemma zpow_mul_mem_puncturedInftyNbhd {δ t : ℝ} {j : ℤ}
    (hδ : 4 * δ < (2 : ℝ) ^ (-j)) (ht : t ∈ annulusI) :
    (2 : ℝ) ^ (-j) * t ∈ puncturedInftyNbhd δ := by
  have hpow : 0 < (2 : ℝ) ^ (-j) := zpow_pos (by positivity) _
  have habs : δ < |(2 : ℝ) ^ (-j) * t| := by
    rw [abs_mul, abs_of_pos hpow]; linarith [mul_le_mul_of_nonneg_left ht.1 hpow.le]
  rw [mem_puncturedInftyNbhd_iff]
  exact (lt_abs.mp habs).elim Or.inr (fun h ↦ Or.inl (by linarith))

/-- The $C^N(S)$ norm $\sum_{k=0}^N \sup_{t \in S} |f^{(k)}(t)|$ of $f : \mathbb{R} \to \mathbb{R}$
on $S \subseteq \mathbb{R}$, defined via `sSup` on images. -/
noncomputable def cNorm (N : ℕ) (S : Set ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), sSup ((fun t ↦ |iteratedDeriv k f t|) '' S)

lemma cNorm_def (N : ℕ) (S : Set ℝ) (f : ℝ → ℝ) :
    cNorm N S f = ∑ k ∈ Finset.range (N + 1), sSup ((fun t ↦ |iteratedDeriv k f t|) '' S) := rfl

@[simp, grind =] lemma cNorm_zero (N : ℕ) (S : Set ℝ) : cNorm N S (fun _ ↦ 0) = 0 := by
  refine Finset.sum_eq_zero fun k _ ↦ le_antisymm
    (Real.sSup_le (fun _ ⟨t, _, hy⟩ ↦ by rw [← hy]; cases k <;> simp) le_rfl)
    (Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _)

@[simp, grind =] lemma cNorm_empty (N : ℕ) (f : ℝ → ℝ) : cNorm N ∅ f = 0 := by simp [cNorm]

lemma cNorm_nonneg (N : ℕ) (S : Set ℝ) (f : ℝ → ℝ) : 0 ≤ cNorm N S f :=
  Finset.sum_nonneg fun _ _ ↦ Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _

/-- Upper bound for `cNorm` from pointwise derivative bounds on `S`. -/
lemma cNorm_le_of_forall_le {N : ℕ} {S : Set ℝ} {f : ℝ → ℝ} {B : ℕ → ℝ}
    (hB : ∀ k ≤ N, 0 ≤ B k) (h : ∀ k ≤ N, ∀ t ∈ S, |iteratedDeriv k f t| ≤ B k) :
    cNorm N S f ≤ ∑ k ∈ Finset.range (N + 1), B k := by
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact Real.sSup_le (fun _ ⟨t, ht, hy⟩ ↦ hy ▸ h k hkN t ht) (hB k hkN)

/-- Iterated derivatives of a $C^N$ function at $x$ remain $C^{N - k}$ at $x$ for $k \le N$. -/
lemma contDiffAt_iteratedDeriv_le {N k : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ N f x) (hk : k ≤ N) :
    ContDiffAt ℝ (N - k : ℕ) (iteratedDeriv k f) x := by
  induction k generalizing N f with
  | zero => simpa using hf
  | succ k ih =>
    rw [iteratedDeriv_succ', show (N - (k + 1) : ℕ) = (N - 1) - k by omega]
    exact ih (hf.derivWithin (by norm_cast; omega)) (by omega)

/-- Pointwise bound $|f^{(k)}(t)| \le \|f\|_{C^N(S)}$ on a compact set $S$ for $k \le N$. -/
lemma abs_iteratedDeriv_le_cNorm {N k : ℕ} {S : Set ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hS : IsCompact S) (hf : ∀ x ∈ S, ContDiffAt ℝ N f x) (hk : k ≤ N) (ht : t ∈ S) :
    |iteratedDeriv k f t| ≤ cNorm N S f := by
  have hcont : ContinuousOn (fun x ↦ |iteratedDeriv k f x|) S := fun x hx ↦
    (continuous_abs.continuousAt.comp
      ((contDiffAt_iteratedDeriv_le (hf x hx) hk).continuousAt)).continuousWithinAt
  have hle : |iteratedDeriv k f t| ≤ sSup ((fun x ↦ |iteratedDeriv k f x|) '' S) :=
    le_csSup (hS.image_of_continuousOn hcont).bddAbove ⟨t, ht, rfl⟩
  refine hle.trans (Finset.single_le_sum (f := fun m ↦ sSup ((fun x ↦ |iteratedDeriv m f x|) '' S))
    (fun _ _ ↦ Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

lemma abs_apply_le_cNorm {N : ℕ} {S : Set ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hS : IsCompact S) (hf : ∀ x ∈ S, ContDiffAt ℝ N f x) (ht : t ∈ S) : |f t| ≤ cNorm N S f := by
  simpa using abs_iteratedDeriv_le_cNorm hS hf (Nat.zero_le N) ht

lemma abs_deriv_le_cNorm {N : ℕ} {S : Set ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hS : IsCompact S) (hf : ∀ x ∈ S, ContDiffAt ℝ N f x) (hN : 1 ≤ N) (ht : t ∈ S) :
    |deriv f t| ≤ cNorm N S f := by
  simpa using abs_iteratedDeriv_le_cNorm hS hf hN ht

lemma abs_deriv_deriv_le_cNorm {N : ℕ} {S : Set ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hS : IsCompact S) (hf : ∀ x ∈ S, ContDiffAt ℝ N f x) (hN : 2 ≤ N) (ht : t ∈ S) :
    |deriv (deriv f) t| ≤ cNorm N S f := by
  rw [show deriv (deriv f) t = iteratedDeriv 2 f t by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]]
  exact abs_iteratedDeriv_le_cNorm hS hf hN ht

end DomainsAndCNorm

section LocalInverseOfDeriv

open Set

/-- If $f'$ is differentiable on a convex set $S \subseteq \mathbb{R}$ and $f'' \ne 0$ on $S$,
then $f'$ is injective on $S$. -/
lemma injOn_deriv_of_deriv_deriv_ne_zero {f : ℝ → ℝ} {S : Set ℝ}
    (hS : Convex ℝ S) (hdiff : ∀ t ∈ S, DifferentiableAt ℝ (deriv f) t)
    (hne : ∀ t ∈ S, deriv (deriv f) t ≠ 0) : Set.InjOn (deriv f) S := by
  intro x hx y hy hxy
  have haux : ∀ {a b}, a ∈ S → b ∈ S → a < b → deriv f a = deriv f b → False :=
    fun {a b} ha hb hlt hab ↦ by
      have hsub : Set.Icc a b ⊆ S := hS.ordConnected.out ha hb
      have hcont : ContinuousOn (deriv f) (Set.Icc a b) :=
        fun t ht ↦ (hdiff t (hsub ht)).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hlt hcont hab
      exact hne c (hsub (Set.Ioo_subset_Icc_self hc)) hc0
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact (haux hx hy hlt hxy).elim
  · rfl
  · exact (haux hy hx hgt hxy.symm).elim

/-- The branch inverse $(\gamma')^{-1}$ of $\gamma'$ near the origin on $\mathcal{V}_\delta$,
prioritizing the positive branch $(0, \delta)$. -/
noncomputable def derivInvOrigin (γ : ℝ → ℝ) (δ : ℝ) (y : ℝ) : ℝ := by
  classical
  exact if y ∈ deriv γ '' Set.Ioo 0 δ then Function.invFunOn (deriv γ) (Set.Ioo 0 δ) y
    else Function.invFunOn (deriv γ) (Set.Ioo (-δ) 0) y

/-- The branch inverse $(\gamma')^{-1}$ of $\gamma'$ near infinity on $\tilde{\mathcal{V}}_\delta$,
prioritizing the positive branch $(\delta, \infty)$. -/
noncomputable def derivInvInfty (γ : ℝ → ℝ) (δ : ℝ) (y : ℝ) : ℝ := by
  classical
  exact if y ∈ deriv γ '' Set.Ioi δ then Function.invFunOn (deriv γ) (Set.Ioi δ) y
    else Function.invFunOn (deriv γ) (Set.Iio (-δ)) y

@[simp] lemma derivInvOrigin_apply_pos {γ : ℝ → ℝ} {δ t : ℝ}
    (hinj : Set.InjOn (deriv γ) (Set.Ioo 0 δ)) (ht : t ∈ Set.Ioo 0 δ) :
    derivInvOrigin γ δ (deriv γ t) = t := by
  classical
  have h : deriv γ t ∈ deriv γ '' Set.Ioo 0 δ := ⟨t, ht, rfl⟩
  simp only [derivInvOrigin, h, ↓reduceIte]; exact hinj.leftInvOn_invFunOn ht

lemma deriv_derivInvOrigin_pos {γ : ℝ → ℝ} {δ y : ℝ} (hy : y ∈ deriv γ '' Set.Ioo 0 δ) :
    deriv γ (derivInvOrigin γ δ y) = y ∧ derivInvOrigin γ δ y ∈ Set.Ioo 0 δ := by
  classical
  simp only [derivInvOrigin, hy, ↓reduceIte]
  exact ⟨Function.invFunOn_eq hy, Function.invFunOn_mem hy⟩

lemma derivInvOrigin_apply_neg {γ : ℝ → ℝ} {δ t : ℝ}
    (hinj : Set.InjOn (deriv γ) (Set.Ioo (-δ) 0))
    (hdisj : Disjoint (deriv γ '' Set.Ioo 0 δ) (deriv γ '' Set.Ioo (-δ) 0))
    (ht : t ∈ Set.Ioo (-δ) 0) : derivInvOrigin γ δ (deriv γ t) = t := by
  classical
  have h : deriv γ t ∉ deriv γ '' Set.Ioo 0 δ := Set.disjoint_right.mp hdisj ⟨t, ht, rfl⟩
  simp only [derivInvOrigin, h, ↓reduceIte]; exact hinj.leftInvOn_invFunOn ht

@[simp] lemma derivInvInfty_apply_pos {γ : ℝ → ℝ} {δ t : ℝ}
    (hinj : Set.InjOn (deriv γ) (Set.Ioi δ)) (ht : t ∈ Set.Ioi δ) :
    derivInvInfty γ δ (deriv γ t) = t := by
  classical
  have h : deriv γ t ∈ deriv γ '' Set.Ioi δ := ⟨t, ht, rfl⟩
  simp only [derivInvInfty, h, ↓reduceIte]; exact hinj.leftInvOn_invFunOn ht

lemma deriv_derivInvInfty_pos {γ : ℝ → ℝ} {δ y : ℝ} (hy : y ∈ deriv γ '' Set.Ioi δ) :
    deriv γ (derivInvInfty γ δ y) = y ∧ derivInvInfty γ δ y ∈ Set.Ioi δ := by
  classical
  simp only [derivInvInfty, hy, ↓reduceIte]
  exact ⟨Function.invFunOn_eq hy, Function.invFunOn_mem hy⟩

lemma derivInvInfty_apply_neg {γ : ℝ → ℝ} {δ t : ℝ}
    (hinj : Set.InjOn (deriv γ) (Set.Iio (-δ)))
    (hdisj : Disjoint (deriv γ '' Set.Ioi δ) (deriv γ '' Set.Iio (-δ)))
    (ht : t ∈ Set.Iio (-δ)) : derivInvInfty γ δ (deriv γ t) = t := by
  classical
  have h : deriv γ t ∉ deriv γ '' Set.Ioi δ := Set.disjoint_right.mp hdisj ⟨t, ht, rfl⟩
  simp only [derivInvInfty, h, ↓reduceIte]; exact hinj.leftInvOn_invFunOn ht

end LocalInverseOfDeriv

section RescaledDerivHelpers

open Filter Set
open scoped Topology ContDiff

private lemma deriv_rescaled_eq_add {γ Q R : ℝ → ℝ} {N : ℕ} {s t : ℝ}
    (hN : 4 ≤ N) (hs : s ≠ 0) (ht : t ∈ annulusIOpen)
    (hQ : ∀ u ∈ annulusI, ContDiffAt ℝ N Q u) (hR : ∀ u ∈ annulusI, ContDiffAt ℝ N R u)
    (hasymp : ∀ u ∈ annulusI, γ (s * u) / (s * deriv γ s) = Q u + R u) :
    deriv γ (s * t) / deriv γ s = deriv Q t + deriv R t := by
  have htI : t ∈ annulusI := annulusIOpen_subset_annulusI ht
  have hderiv_eq := (Filter.eventuallyEq_of_mem (annulusI_mem_nhds ht) hasymp).deriv_eq
  have hN0 : (N : ℕ∞ω) ≠ 0 := by positivity
  rw [deriv_fun_add ((hQ t htI).differentiableAt hN0)
    ((hR t htI).differentiableAt hN0)] at hderiv_eq
  have hlhs : deriv (fun u ↦ γ (s * u) / (s * deriv γ s)) t = deriv γ (s * t) / deriv γ s := by
    rw [deriv_div_const, deriv_comp_mul_left]; simp only [smul_eq_mul]; field_simp
  linarith

private lemma second_deriv_rescaled_eq_add {γ Q R : ℝ → ℝ} {N : ℕ} {s t : ℝ}
    (hN : 4 ≤ N) (hs : s ≠ 0) (ht : t ∈ annulusIOpen)
    (hQ : ∀ u ∈ annulusI, ContDiffAt ℝ N Q u) (hR : ∀ u ∈ annulusI, ContDiffAt ℝ N R u)
    (hasymp : ∀ u ∈ annulusI, γ (s * u) / (s * deriv γ s) = Q u + R u) :
    s * deriv (deriv γ) (s * t) / deriv γ s = deriv (deriv Q) t + deriv (deriv R) t := by
  have hev : (fun u ↦ deriv γ (s * u) / deriv γ s) =ᶠ[𝓝 t] fun u ↦ deriv Q u + deriv R u := by
    filter_upwards [isOpen_annulusIOpen.mem_nhds ht] with u hu
    exact deriv_rescaled_eq_add hN hs hu hQ hR hasymp
  have hderiv_eq := hev.deriv_eq
  have htI : t ∈ annulusI := annulusIOpen_subset_annulusI ht
  have h2 : (1 + 1 : ℕ∞ω) ≤ N := by norm_cast; omega
  rw [deriv_fun_add (((hQ t htI).derivWithin h2).differentiableAt one_ne_zero)
    (((hR t htI).derivWithin h2).differentiableAt one_ne_zero),
    deriv_div_const, deriv_comp_mul_left] at hderiv_eq
  simpa only [smul_eq_mul] using hderiv_eq

end RescaledDerivHelpers

section NonFlatOrigin

open Filter Set
open scoped Topology ContDiff

/-- Asymptotic witness certifying that $\gamma : \mathbb{R} \to \mathbb{R}$ belongs to
$\mathcal{NF}_0$ (smooth non-flat curves near the origin). -/
structure NonFlatOriginWitness (γ : ℝ → ℝ) where
  /-- Radius $\delta > 0$ of $\mathcal{V}_\delta$. -/
  δ : ℝ
  /-- Positivity of $\delta$. -/
  δ_pos : 0 < δ
  /-- Smoothness order $N \ge 4$. -/
  N : ℕ
  /-- Lower bound $4 \le N$. -/
  four_le_N : 4 ≤ N
  /-- Smoothness $\gamma \in C^N(\mathcal{V}_\delta)$. -/
  contDiffOn_γ : ContDiffOn ℝ N γ (puncturedOriginNbhd δ)
  /-- Non-vanishing derivative $|\gamma'| > 0$ on $\mathcal{V}_\delta$. -/
  deriv_pos : ∀ t ∈ puncturedOriginNbhd δ, 0 < |deriv γ t|
  /-- Uniform bound $M$ on dyadic variation near $0$. -/
  M : ℕ
  /-- Uniform dyadic variation bound near $0$. -/
  variation_bound : ∀ α > (0 : ℝ),
    {j : ℤ | j ∈ nonnegInt ∧ |(2 : ℝ) ^ (-j) * deriv γ ((2 : ℝ) ^ (-j))| ∈ Set.Icc α (2 * α)}.Finite
    ∧ Set.ncard {j : ℤ | j ∈ nonnegInt ∧
        |(2 : ℝ) ^ (-j) * deriv γ ((2 : ℝ) ^ (-j))| ∈ Set.Icc α (2 * α)} ≤ M
  /-- Error sequence $\{a_j\}_{j \in \mathbb{N}} \subset \mathbb{R}_+$ converging to $0$. -/
  a : ℕ → ℝ
  /-- Positivity of $a_j$. -/
  a_pos : ∀ j, 0 < a j
  /-- Convergence $\lim_{j \to \infty} a_j = 0$. -/
  tendsto_a : Filter.Tendsto a Filter.atTop (𝓝 0)
  /-- Main asymptotic profile $Q : \mathbb{R} \to \mathbb{R}$ near $0$. -/
  Q : ℝ → ℝ
  /-- Remainder sequence $Q_j : \mathbb{R} \to \mathbb{R}$ near $0$. -/
  QSeq : ℕ → ℝ → ℝ
  /-- Smoothness $Q \in C^N$ at every point of $I$. -/
  contDiffAt_Q : ∀ t ∈ annulusI, ContDiffAt ℝ N Q t
  /-- Smoothness $Q_j \in C^N$ at every point of $I$. -/
  contDiffAt_QSeq : ∀ j, ∀ t ∈ annulusI, ContDiffAt ℝ N (QSeq j) t
  /-- Norm bound $\|Q_j\|_{C^N(I)} \le a_j$. -/
  cNorm_QSeq_le : ∀ j, cNorm N annulusI (QSeq j) ≤ a j
  /-- Asymptotic expansion $\frac{\gamma(2^{-j} t)}{2^{-j} \gamma'(2^{-j})} = Q(t) + Q_j(t)$
  for $t \in I$ and $4 \cdot 2^{-j} < \delta$. -/
  asymptotic_Q : ∀ j : ℕ, 4 * (2 : ℝ) ^ (-(j : ℤ)) < δ → ∀ t ∈ annulusI,
    γ ((2 : ℝ) ^ (-(j : ℤ)) * t) / ((2 : ℝ) ^ (-(j : ℤ)) * deriv γ ((2 : ℝ) ^ (-(j : ℤ)))) =
      Q t + QSeq j t
  /-- Main inverse asymptotic profile $r : \mathbb{R} \to \mathbb{R}$ near $0$. -/
  r : ℝ → ℝ
  /-- Inverse remainder sequence $r_j : \mathbb{R} \to \mathbb{R}$ near $0$. -/
  rSeq : ℕ → ℝ → ℝ
  /-- Smoothness $r \in C^{N-1}$ at every point of $J = Q'(I)$. -/
  contDiffAt_r : ∀ s ∈ deriv Q '' annulusI, ContDiffAt ℝ (N - 1 : ℕ) r s
  /-- Smoothness $r_j \in C^{N-1}$ at every point of $J = Q'(I)$. -/
  contDiffAt_rSeq : ∀ j, ∀ s ∈ deriv Q '' annulusI, ContDiffAt ℝ (N - 1 : ℕ) (rSeq j) s
  /-- Norm bound $\|r_j\|_{C^{N-1}(J)} \le a_j$. -/
  cNorm_rSeq_le : ∀ j, cNorm (N - 1) (deriv Q '' annulusI) (rSeq j) ≤ a j
  /-- Asymptotic expansion of $(\gamma')^{-1}$ on $J = Q'(I)$. -/
  asymptotic_r : ∀ j : ℕ, 4 * (2 : ℝ) ^ (-(j : ℤ)) < δ → ∀ s ∈ deriv Q '' annulusI,
    derivInvOrigin γ δ (s * deriv γ ((2 : ℝ) ^ (-(j : ℤ)))) /
      derivInvOrigin γ δ (deriv γ ((2 : ℝ) ^ (-(j : ℤ)))) = r s + rSeq j s
  /-- Non-flatness constant $c_\gamma > 0$ near $0$. -/
  cγ : ℝ
  /-- Positivity of $c_\gamma$. -/
  cγ_pos : 0 < cγ
  /-- Non-flatness of $Q$: $\inf_{t \in I} |Q''(t)| \ge c_\gamma$. -/
  second_deriv_Q_ge : ∀ t ∈ annulusI, cγ ≤ |deriv (deriv Q) t|
  /-- Non-flatness of $r$: $\inf_{s \in J} |r'(s)| \ge c_\gamma$. -/
  deriv_r_ge : ∀ s ∈ deriv Q '' annulusI, cγ ≤ |deriv r s|
  /-- Bi-Lipschitz condition on $s \mapsto s r'(s)$ on $J = Q'(I)$. -/
  dual_phase_lip_ge : ∀ t₁ ∈ deriv Q '' annulusI, ∀ t₂ ∈ deriv Q '' annulusI,
    t₁ ≠ t₂ → cγ ≤ |t₁ * deriv r t₁ - t₂ * deriv r t₂| / |t₁ - t₂|

/-- A curve $\gamma : \mathbb{R} \to \mathbb{R}$ belongs to $\mathcal{NF}_0$ if it admits a
`NonFlatOriginWitness`. -/
def IsNonFlatOrigin (γ : ℝ → ℝ) : Prop := Nonempty (NonFlatOriginWitness γ)

@[simp, grind =] lemma isNonFlatOrigin_iff {γ : ℝ → ℝ} :
    IsNonFlatOrigin γ ↔ Nonempty (NonFlatOriginWitness γ) := Iff.rfl

namespace NonFlatOriginWitness

variable {γ : ℝ → ℝ} (W : NonFlatOriginWitness γ)

lemma contDiffOn_Q : ContDiffOn ℝ W.N W.Q annulusI :=
  fun t ht ↦ (W.contDiffAt_Q t ht).contDiffWithinAt

lemma contDiffOn_QSeq (j : ℕ) : ContDiffOn ℝ W.N (W.QSeq j) annulusI :=
  fun t ht ↦ (W.contDiffAt_QSeq j t ht).contDiffWithinAt

lemma contDiffOn_r : ContDiffOn ℝ (W.N - 1 : ℕ) W.r (deriv W.Q '' annulusI) :=
  fun s hs ↦ (W.contDiffAt_r s hs).contDiffWithinAt

lemma contDiffOn_rSeq (j : ℕ) : ContDiffOn ℝ (W.N - 1 : ℕ) (W.rSeq j) (deriv W.Q '' annulusI) :=
  fun s hs ↦ (W.contDiffAt_rSeq j s hs).contDiffWithinAt

lemma abs_deriv_QSeq_le (j : ℕ) {t : ℝ} (ht : t ∈ annulusI) : |deriv (W.QSeq j) t| ≤ W.a j :=
  (abs_deriv_le_cNorm isCompact_annulusI (W.contDiffAt_QSeq j)
    (by linarith [W.four_le_N]) ht).trans (W.cNorm_QSeq_le j)

lemma abs_deriv_deriv_QSeq_le (j : ℕ) {t : ℝ} (ht : t ∈ annulusI) :
    |deriv (deriv (W.QSeq j)) t| ≤ W.a j :=
  (abs_deriv_deriv_le_cNorm isCompact_annulusI (W.contDiffAt_QSeq j)
    (by linarith [W.four_le_N]) ht).trans (W.cNorm_QSeq_le j)

/-- First derivative of the origin asymptotic expansion on $I^\circ$. -/
lemma deriv_ratio_eq_deriv_Q_add (j : ℕ) (hδ : 4 * (2 : ℝ) ^ (-(j : ℤ)) < W.δ)
    {t : ℝ} (ht : t ∈ annulusIOpen) :
    deriv γ ((2 : ℝ) ^ (-(j : ℤ)) * t) / deriv γ ((2 : ℝ) ^ (-(j : ℤ))) =
      deriv W.Q t + deriv (W.QSeq j) t :=
  deriv_rescaled_eq_add W.four_le_N (zpow_pos (by positivity) _).ne' ht
    W.contDiffAt_Q (W.contDiffAt_QSeq j) (W.asymptotic_Q j hδ)

/-- Second derivative of the origin asymptotic expansion on $I^\circ$. -/
lemma second_deriv_ratio_eq (j : ℕ) (hδ : 4 * (2 : ℝ) ^ (-(j : ℤ)) < W.δ)
    {t : ℝ} (ht : t ∈ annulusIOpen) :
    (2 : ℝ) ^ (-(j : ℤ)) * deriv (deriv γ) ((2 : ℝ) ^ (-(j : ℤ)) * t) /
      deriv γ ((2 : ℝ) ^ (-(j : ℤ))) = deriv (deriv W.Q) t + deriv (deriv (W.QSeq j)) t :=
  second_deriv_rescaled_eq_add W.four_le_N (zpow_pos (by positivity) _).ne' ht
    W.contDiffAt_Q (W.contDiffAt_QSeq j) (W.asymptotic_Q j hδ)

private lemma tendsto_four_mul_two_zpow_neg_atTop :
    Tendsto (fun j : ℕ ↦ 4 * (2 : ℝ) ^ (-(j : ℤ))) atTop (𝓝 0) := by
  have heq : (fun j : ℕ ↦ 4 * (2 : ℝ) ^ (-(j : ℤ))) = fun j : ℕ ↦ 4 * ((2 : ℝ)⁻¹) ^ j := by
    ext j; rw [zpow_neg, zpow_natCast, inv_pow]
  rw [heq, ← mul_zero (4 : ℝ)]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).const_mul 4

/-- Normalization $Q'(1) = 1$ for every `NonFlatOriginWitness`. -/
theorem deriv_Q_one : deriv W.Q 1 = 1 := by
  by_contra hne
  have h1 := tendsto_four_mul_two_zpow_neg_atTop
  have hpos : 0 < |1 - deriv W.Q 1| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  obtain ⟨j, hjδ, hja⟩ := ((h1.eventually (gt_mem_nhds W.δ_pos)).and
    (W.tendsto_a.eventually (gt_mem_nhds hpos))).exists
  have hmem := zpow_mul_mem_puncturedOriginNbhd hjδ one_mem_annulusI
  rw [mul_one] at hmem
  have hd_ne : deriv γ ((2 : ℝ) ^ (-(j : ℤ))) ≠ 0 := abs_pos.mp (W.deriv_pos _ hmem)
  have hrat := W.deriv_ratio_eq_deriv_Q_add j hjδ one_mem_annulusIOpen
  rw [mul_one, div_self hd_ne] at hrat
  have hbd := W.abs_deriv_QSeq_le j one_mem_annulusI
  rw [show deriv (W.QSeq j) 1 = 1 - deriv W.Q 1 by linarith] at hbd
  linarith [show W.a j < |1 - deriv W.Q 1| from hja]

lemma one_mem_image_deriv_Q : (1 : ℝ) ∈ deriv W.Q '' annulusI :=
  ⟨1, one_mem_annulusI, W.deriv_Q_one⟩

/-- Normalization $r(1) = 1$ for every `NonFlatOriginWitness`. -/
theorem r_one : W.r 1 = 1 := by
  by_contra hne
  have h1 := tendsto_four_mul_two_zpow_neg_atTop
  have hpos : 0 < |1 - W.r 1| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  obtain ⟨j, hjδ, hja⟩ := ((h1.eventually (gt_mem_nhds W.δ_pos)).and
    (W.tendsto_a.eventually (gt_mem_nhds hpos))).exists
  have h2j_lt : (2 : ℝ) ^ (-(j : ℤ)) < W.δ := by
    linarith [zpow_pos (two_pos : (0 : ℝ) < 2) (-(j : ℤ)),
      show 4 * (2 : ℝ) ^ (-(j : ℤ)) < W.δ from hjδ]
  have hy : deriv γ ((2 : ℝ) ^ (-(j : ℤ))) ∈ deriv γ '' Set.Ioo 0 W.δ :=
    ⟨(2 : ℝ) ^ (-(j : ℤ)), ⟨zpow_pos two_pos _, h2j_lt⟩, rfl⟩
  have hinv_pos : 0 < derivInvOrigin γ W.δ (deriv γ ((2 : ℝ) ^ (-(j : ℤ)))) :=
    (deriv_derivInvOrigin_pos hy).2.1
  have hasymp := W.asymptotic_r j hjδ 1 W.one_mem_image_deriv_Q
  rw [one_mul, div_self hinv_pos.ne'] at hasymp
  have hJ_comp : IsCompact (deriv W.Q '' annulusI) :=
    isCompact_annulusI.image_of_continuousOn fun x hx ↦ by
      simpa only [iteratedDeriv_one] using
        (contDiffAt_iteratedDeriv_le (W.contDiffAt_Q x hx)
          (by linarith [W.four_le_N] : 1 ≤ W.N)).continuousAt.continuousWithinAt
  have hbd := (abs_apply_le_cNorm hJ_comp (W.contDiffAt_rSeq j) W.one_mem_image_deriv_Q).trans
    (W.cNorm_rSeq_le j)
  rw [show W.rSeq j 1 = 1 - W.r 1 by linarith] at hbd
  linarith [show W.a j < |1 - W.r 1| from hja]

/-- Non-vanishing of $\gamma''(2^{-j} t)$ on $I^\circ$ whenever $4 \cdot 2^{-j} < \delta$ and
$a_j < c_\gamma$. -/
lemma deriv_deriv_γ_ne_zero_of_scale (j : ℕ) (hδ : 4 * (2 : ℝ) ^ (-(j : ℤ)) < W.δ)
    (ha : W.a j < W.cγ) {t : ℝ} (ht : t ∈ annulusIOpen) :
    deriv (deriv γ) ((2 : ℝ) ^ (-(j : ℤ)) * t) ≠ 0 := by
  intro hzero
  have hsec := W.second_deriv_ratio_eq j hδ ht
  rw [hzero, mul_zero, zero_div] at hsec
  have htI : t ∈ annulusI := annulusIOpen_subset_annulusI ht
  have hQ := W.second_deriv_Q_ge t htI
  have hQj := W.abs_deriv_deriv_QSeq_le j htI
  have habs : |deriv (deriv W.Q) t| ≤ |deriv (deriv (W.QSeq j)) t| := by
    rw [show deriv (deriv W.Q) t = -deriv (deriv (W.QSeq j)) t by linarith, abs_neg]
  linarith

private lemma exists_dyadic_decomp_origin_pos {j₀ : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioo 0 ((2 : ℝ) ^ (-(j₀ : ℤ)))) :
    ∃ j ≥ j₀, ∃ t ∈ Set.Icc ((1 : ℝ) / 2) 1, x = (2 : ℝ) ^ (-(j : ℤ)) * t := by
  classical
  rcases hx with ⟨hx0, hxj0⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / x)
  have hex : ∃ n : ℕ, x * (2 : ℝ) ^ n ≥ 1 / 2 ∧ n ≥ j₀ := by
    refine ⟨k + j₀, ?_, by omega⟩
    have hpow_gt : (k : ℝ) < (2 : ℝ) ^ (k + j₀) := by
      exact_mod_cast lt_of_lt_of_le k.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))
    have hmul : 1 < (2 : ℝ) ^ (k + j₀) * x := (div_lt_iff₀ hx0).mp (lt_trans hk hpow_gt)
    linarith
  let m : ℕ := Nat.find hex
  have hm_spec : x * (2 : ℝ) ^ m ≥ 1 / 2 ∧ m ≥ j₀ := Nat.find_spec hex
  refine ⟨m, hm_spec.2, x * (2 : ℝ) ^ m, ⟨hm_spec.1, ?_⟩, ?_⟩
  · by_cases hm : m = j₀
    · have hlt_m : x < ((2 : ℝ) ^ m)⁻¹ := by simpa [hm, zpow_neg, zpow_natCast] using hxj0
      have hpos_2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hmul_lt := mul_lt_mul_of_pos_right hlt_m hpos_2m
      rw [inv_mul_cancel₀ hpos_2m.ne'] at hmul_lt; exact hmul_lt.le
    · have hnot := Nat.find_min hex (Nat.sub_lt (by omega) zero_lt_one)
      have hprev : x * (2 : ℝ) ^ (m - 1) < 1 / 2 := by
        by_contra hge; exact hnot ⟨le_of_not_gt hge, by omega⟩
      have h2m : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']
      have hpow : x * (2 : ℝ) ^ m = 2 * (x * (2 : ℝ) ^ (m - 1)) := by rw [h2m]; ring
      linarith
  · rw [zpow_neg, zpow_natCast]
    have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp

lemma contDiffAt_deriv_of_mem_puncturedOriginNbhd {x : ℝ} (hx : x ∈ puncturedOriginNbhd W.δ) :
    ContDiffAt ℝ (W.N - 1 : ℕ) (deriv γ) x := by
  have hc := (W.contDiffOn_γ x hx).contDiffAt ((isOpen_puncturedOriginNbhd W.δ).mem_nhds hx)
  have hN : 4 ≤ W.N := W.four_le_N
  exact hc.derivWithin (by norm_cast; omega)

lemma differentiableAt_deriv_of_mem_puncturedOriginNbhd {x : ℝ}
    (hx : x ∈ puncturedOriginNbhd W.δ) : DifferentiableAt ℝ (deriv γ) x := by
  have hN : 4 ≤ W.N := W.four_le_N
  exact (W.contDiffAt_deriv_of_mem_puncturedOriginNbhd hx).differentiableAt (by norm_cast; omega)

/-- Existence of a radius $\delta' \in (0, \delta]$ on which $\gamma''$ is non-vanishing. -/
theorem exists_puncturedOriginNbhd_deriv_deriv_ne_zero :
    ∃ δ' ∈ Set.Ioc 0 W.δ, ∀ x ∈ puncturedOriginNbhd δ', deriv (deriv γ) x ≠ 0 := by
  have h1 := tendsto_four_mul_two_zpow_neg_atTop
  obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.mp
    ((h1.eventually (gt_mem_nhds W.δ_pos)).and (W.tendsto_a.eventually (gt_mem_nhds W.cγ_pos)))
  have hpos : 0 < (2 : ℝ) ^ (-(j₀ : ℤ)) := zpow_pos (by positivity) _
  refine ⟨(2 : ℝ) ^ (-(j₀ : ℤ)), ⟨hpos, by linarith [(hj₀ j₀ le_rfl).1]⟩, fun x hx ↦ ?_⟩
  rcases lt_or_gt_of_ne hx.2 with hneg | hpos'
  · obtain ⟨j, hj, t, ht, hxt⟩ :=
      exists_dyadic_decomp_origin_pos (j₀ := j₀) ⟨neg_pos.mpr hneg, by linarith [hx.1.1]⟩
    rw [show x = (2 : ℝ) ^ (-(j : ℤ)) * (-t) by linarith]
    exact W.deriv_deriv_γ_ne_zero_of_scale j (hj₀ j hj).1 (hj₀ j hj).2
      (Or.inl ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  · obtain ⟨j, hj, t, ht, hxt⟩ := exists_dyadic_decomp_origin_pos (j₀ := j₀) ⟨hpos', hx.1.2⟩
    rw [hxt]
    exact W.deriv_deriv_γ_ne_zero_of_scale j (hj₀ j hj).1 (hj₀ j hj).2
      (Or.inr ⟨by linarith [ht.1], by linarith [ht.2]⟩)

/-- Witness radius $\delta' \in (0, \delta]$ on which $\gamma'' \ne 0$, $\gamma'$ is injective on
$(0, \delta')$ and $(-\delta', 0)$, and $\gamma'$ admits a $C^{N-1}$ local inverse. -/
noncomputable def localInverseRadius : ℝ :=
  W.exists_puncturedOriginNbhd_deriv_deriv_ne_zero.choose

lemma localInverseRadius_pos : 0 < W.localInverseRadius :=
  W.exists_puncturedOriginNbhd_deriv_deriv_ne_zero.choose_spec.1.1

lemma localInverseRadius_le : W.localInverseRadius ≤ W.δ :=
  W.exists_puncturedOriginNbhd_deriv_deriv_ne_zero.choose_spec.1.2

/-- On `puncturedOriginNbhd W.localInverseRadius`, $\gamma''$ never vanishes. -/
theorem deriv_deriv_ne_zero_of_mem_localInverseRadius {x : ℝ}
    (hx : x ∈ puncturedOriginNbhd W.localInverseRadius) : deriv (deriv γ) x ≠ 0 :=
  W.exists_puncturedOriginNbhd_deriv_deriv_ne_zero.choose_spec.2 x hx

lemma puncturedOriginNbhd_localInverseRadius_subset :
    puncturedOriginNbhd W.localInverseRadius ⊆ puncturedOriginNbhd W.δ := fun _ hx ↦
  ⟨⟨by linarith [hx.1.1, W.localInverseRadius_le],
    by linarith [hx.1.2, W.localInverseRadius_le]⟩, hx.2⟩

/-- On the positive branch $(0, \text{localInverseRadius})$, $\gamma'$ is injective. -/
theorem injOn_deriv_Ioo_pos : Set.InjOn (deriv γ) (Set.Ioo 0 W.localInverseRadius) :=
  injOn_deriv_of_deriv_deriv_ne_zero (convex_Ioo 0 W.localInverseRadius)
    (fun _ hx ↦ W.differentiableAt_deriv_of_mem_puncturedOriginNbhd
      (W.puncturedOriginNbhd_localInverseRadius_subset
        ⟨⟨by linarith [hx.1, W.localInverseRadius_pos], hx.2⟩, hx.1.ne'⟩))
    (fun _ hx ↦ W.deriv_deriv_ne_zero_of_mem_localInverseRadius
      ⟨⟨by linarith [hx.1, W.localInverseRadius_pos], hx.2⟩, hx.1.ne'⟩)

/-- On the negative branch $(-\text{localInverseRadius}, 0)$, $\gamma'$ is injective. -/
theorem injOn_deriv_Ioo_neg : Set.InjOn (deriv γ) (Set.Ioo (-W.localInverseRadius) 0) :=
  injOn_deriv_of_deriv_deriv_ne_zero (convex_Ioo (-W.localInverseRadius) 0)
    (fun _ hx ↦ W.differentiableAt_deriv_of_mem_puncturedOriginNbhd
      (W.puncturedOriginNbhd_localInverseRadius_subset
        ⟨⟨hx.1, by linarith [hx.2, W.localInverseRadius_pos]⟩, hx.2.ne⟩))
    (fun _ hx ↦ W.deriv_deriv_ne_zero_of_mem_localInverseRadius
      ⟨⟨hx.1, by linarith [hx.2, W.localInverseRadius_pos]⟩, hx.2.ne⟩)

/-- At every point $x \in \mathcal{V}_{\text{localInverseRadius}}$, $\gamma'$ admits a $C^{N-1}$
local inverse at $\gamma'(x)$ that is both a local left and local right inverse. -/
theorem exists_localInverse_of_mem {x : ℝ} (hx : x ∈ puncturedOriginNbhd W.localInverseRadius) :
    ∃ g : ℝ → ℝ, ContDiffAt ℝ (W.N - 1 : ℕ) g (deriv γ x) ∧ g (deriv γ x) = x ∧
      (∀ᶠ y in 𝓝 (deriv γ x), deriv γ (g y) = y) ∧
      (∀ᶠ t in 𝓝 x, g (deriv γ t) = t) := by
  have hxδ := W.puncturedOriginNbhd_localInverseRadius_subset hx
  have hcd := W.contDiffAt_deriv_of_mem_puncturedOriginNbhd hxδ
  have hfd := (W.differentiableAt_deriv_of_mem_puncturedOriginNbhd hxδ).hasDerivAt.hasFDerivAt_equiv
    (W.deriv_deriv_ne_zero_of_mem_localInverseRadius hx)
  have hN : 4 ≤ W.N := W.four_le_N
  have hn0 : ((W.N - 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by norm_cast; omega
  exact ⟨hcd.localInverse hfd hn0, hcd.to_localInverse hfd hn0,
    hcd.localInverse_apply_image hfd hn0,
    (hcd.hasStrictFDerivAt hfd hn0).eventually_right_inverse,
    (hcd.hasStrictFDerivAt hfd hn0).eventually_left_inverse⟩

end NonFlatOriginWitness

end NonFlatOrigin

section NonFlatInfty

open Filter Set
open scoped Topology ContDiff

/-- Asymptotic witness certifying that $\gamma : \mathbb{R} \to \mathbb{R}$ belongs to
$\mathcal{NF}_\infty$ (smooth non-flat curves near infinity). -/
structure NonFlatInftyWitness (γ : ℝ → ℝ) where
  /-- Threshold $\delta > 0$ of $\tilde{\mathcal{V}}_\delta$. -/
  δ : ℝ
  /-- Positivity of $\delta$. -/
  δ_pos : 0 < δ
  /-- Smoothness order $N \ge 4$. -/
  N : ℕ
  /-- Lower bound $4 \le N$. -/
  four_le_N : 4 ≤ N
  /-- Smoothness $\gamma \in C^N(\tilde{\mathcal{V}}_\delta)$. -/
  contDiffOn_γ : ContDiffOn ℝ N γ (puncturedInftyNbhd δ)
  /-- Non-vanishing derivative $|\gamma'| > 0$ on $\tilde{\mathcal{V}}_\delta$. -/
  deriv_pos : ∀ t ∈ puncturedInftyNbhd δ, 0 < |deriv γ t|
  /-- Uniform bound $M$ on dyadic variation near $\infty$. -/
  M : ℕ
  /-- Uniform dyadic variation bound near $\infty$. -/
  variation_bound : ∀ α > (0 : ℝ),
    {j : ℤ | j ∈ nonposInt ∧ |(2 : ℝ) ^ (-j) * deriv γ ((2 : ℝ) ^ (-j))| ∈ Set.Icc α (2 * α)}.Finite
    ∧ Set.ncard {j : ℤ | j ∈ nonposInt ∧
        |(2 : ℝ) ^ (-j) * deriv γ ((2 : ℝ) ^ (-j))| ∈ Set.Icc α (2 * α)} ≤ M
  /-- Error sequence $\{\tilde{a}_{-k}\}_{k \in \mathbb{N}} \subset \mathbb{R}_+$ tending to $0$. -/
  a : ℕ → ℝ
  /-- Positivity of $\tilde{a}_{-k}$. -/
  a_pos : ∀ k, 0 < a k
  /-- Convergence $\lim_{k \to \infty} \tilde{a}_{-k} = 0$. -/
  tendsto_a : Filter.Tendsto a Filter.atTop (𝓝 0)
  /-- Main asymptotic profile $\tilde{Q} : \mathbb{R} \to \mathbb{R}$ near $\infty$. -/
  Q : ℝ → ℝ
  /-- Remainder sequence $\tilde{Q}_{-k} : \mathbb{R} \to \mathbb{R}$ near $\infty$. -/
  QSeq : ℕ → ℝ → ℝ
  /-- Smoothness $\tilde{Q} \in C^N$ at every point of $I$. -/
  contDiffAt_Q : ∀ t ∈ annulusI, ContDiffAt ℝ N Q t
  /-- Smoothness $\tilde{Q}_{-k} \in C^N$ at every point of $I$. -/
  contDiffAt_QSeq : ∀ k, ∀ t ∈ annulusI, ContDiffAt ℝ N (QSeq k) t
  /-- Norm bound $\|\tilde{Q}_{-k}\|_{C^N(I)} \le \tilde{a}_{-k}$. -/
  cNorm_QSeq_le : ∀ k, cNorm N annulusI (QSeq k) ≤ a k
  /-- Asymptotic expansion $\frac{\gamma(2^{-j} t)}{2^{-j} \gamma'(2^{-j})} =
  \tilde{Q}(t) + \tilde{Q}_j(t)$ for $j \in \mathbb{Z}_-$, $t \in I$, and $4 \delta < 2^{-j}$. -/
  asymptotic_Q : ∀ j : ℤ, j ∈ nonposInt → 4 * δ < (2 : ℝ) ^ (-j) → ∀ t ∈ annulusI,
    γ ((2 : ℝ) ^ (-j) * t) / ((2 : ℝ) ^ (-j) * deriv γ ((2 : ℝ) ^ (-j))) = Q t + QSeq j.natAbs t
  /-- Main inverse asymptotic profile $\tilde{r} : \mathbb{R} \to \mathbb{R}$ near $\infty$. -/
  r : ℝ → ℝ
  /-- Inverse remainder sequence $\tilde{r}_{-k} : \mathbb{R} \to \mathbb{R}$ near $\infty$. -/
  rSeq : ℕ → ℝ → ℝ
  /-- Smoothness $\tilde{r} \in C^{N-1}$ at every point of $\tilde{J} = \tilde{Q}'(I)$. -/
  contDiffAt_r : ∀ s ∈ deriv Q '' annulusI, ContDiffAt ℝ (N - 1 : ℕ) r s
  /-- Smoothness $\tilde{r}_{-k} \in C^{N-1}$ at every point of $\tilde{J} = \tilde{Q}'(I)$. -/
  contDiffAt_rSeq : ∀ k, ∀ s ∈ deriv Q '' annulusI, ContDiffAt ℝ (N - 1 : ℕ) (rSeq k) s
  /-- Norm bound $\|\tilde{r}_{-k}\|_{C^{N-1}(\tilde{J})} \le \tilde{a}_{-k}$. -/
  cNorm_rSeq_le : ∀ k, cNorm (N - 1) (deriv Q '' annulusI) (rSeq k) ≤ a k
  /-- Asymptotic expansion of $(\gamma')^{-1}$ on $\tilde{J} = \tilde{Q}'(I)$. -/
  asymptotic_r : ∀ j : ℤ, j ∈ nonposInt → 4 * δ < (2 : ℝ) ^ (-j) → ∀ s ∈ deriv Q '' annulusI,
    derivInvInfty γ δ (s * deriv γ ((2 : ℝ) ^ (-j))) /
      derivInvInfty γ δ (deriv γ ((2 : ℝ) ^ (-j))) = r s + rSeq j.natAbs s
  /-- Non-flatness constant $c_\gamma > 0$ near $\infty$. -/
  cγ : ℝ
  /-- Positivity of $c_\gamma$. -/
  cγ_pos : 0 < cγ
  /-- Non-flatness of $\tilde{Q}$: $\inf_{t \in I} |\tilde{Q}''(t)| \ge c_\gamma$. -/
  second_deriv_Q_ge : ∀ t ∈ annulusI, cγ ≤ |deriv (deriv Q) t|
  /-- Non-flatness of $\tilde{r}$: $\inf_{s \in \tilde{J}} |\tilde{r}'(s)| \ge c_\gamma$. -/
  deriv_r_ge : ∀ s ∈ deriv Q '' annulusI, cγ ≤ |deriv r s|
  /-- Bi-Lipschitz condition on $s \mapsto s \tilde{r}'(s)$ on $\tilde{J} = \tilde{Q}'(I)$. -/
  dual_phase_lip_ge : ∀ t₁ ∈ deriv Q '' annulusI, ∀ t₂ ∈ deriv Q '' annulusI,
    t₁ ≠ t₂ → cγ ≤ |t₁ * deriv r t₁ - t₂ * deriv r t₂| / |t₁ - t₂|

/-- A curve $\gamma : \mathbb{R} \to \mathbb{R}$ belongs to $\mathcal{NF}_\infty$ if it admits a
`NonFlatInftyWitness`. -/
def IsNonFlatInfty (γ : ℝ → ℝ) : Prop := Nonempty (NonFlatInftyWitness γ)

@[simp, grind =] lemma isNonFlatInfty_iff {γ : ℝ → ℝ} :
    IsNonFlatInfty γ ↔ Nonempty (NonFlatInftyWitness γ) := Iff.rfl

namespace NonFlatInftyWitness

variable {γ : ℝ → ℝ} (W : NonFlatInftyWitness γ)

lemma contDiffOn_Q : ContDiffOn ℝ W.N W.Q annulusI :=
  fun t ht ↦ (W.contDiffAt_Q t ht).contDiffWithinAt

lemma contDiffOn_QSeq (k : ℕ) : ContDiffOn ℝ W.N (W.QSeq k) annulusI :=
  fun t ht ↦ (W.contDiffAt_QSeq k t ht).contDiffWithinAt

lemma contDiffOn_r : ContDiffOn ℝ (W.N - 1 : ℕ) W.r (deriv W.Q '' annulusI) :=
  fun s hs ↦ (W.contDiffAt_r s hs).contDiffWithinAt

lemma contDiffOn_rSeq (k : ℕ) : ContDiffOn ℝ (W.N - 1 : ℕ) (W.rSeq k) (deriv W.Q '' annulusI) :=
  fun s hs ↦ (W.contDiffAt_rSeq k s hs).contDiffWithinAt

lemma abs_deriv_QSeq_le (k : ℕ) {t : ℝ} (ht : t ∈ annulusI) : |deriv (W.QSeq k) t| ≤ W.a k :=
  (abs_deriv_le_cNorm isCompact_annulusI (W.contDiffAt_QSeq k)
    (by linarith [W.four_le_N]) ht).trans (W.cNorm_QSeq_le k)

lemma abs_deriv_deriv_QSeq_le (k : ℕ) {t : ℝ} (ht : t ∈ annulusI) :
    |deriv (deriv (W.QSeq k)) t| ≤ W.a k :=
  (abs_deriv_deriv_le_cNorm isCompact_annulusI (W.contDiffAt_QSeq k)
    (by linarith [W.four_le_N]) ht).trans (W.cNorm_QSeq_le k)

/-- First derivative of the infinity asymptotic expansion on $I^\circ$. -/
lemma deriv_ratio_eq_deriv_Q_add (k : ℕ) (hδ : 4 * W.δ < (2 : ℝ) ^ (k : ℤ))
    {t : ℝ} (ht : t ∈ annulusIOpen) :
    deriv γ ((2 : ℝ) ^ (k : ℤ) * t) / deriv γ ((2 : ℝ) ^ (k : ℤ)) =
      deriv W.Q t + deriv (W.QSeq k) t :=
  deriv_rescaled_eq_add W.four_le_N (zpow_pos (by positivity) _).ne' ht
    W.contDiffAt_Q (W.contDiffAt_QSeq k) fun u hu ↦ by
      simpa using W.asymptotic_Q (-(k : ℤ)) (by simp) (by simpa using hδ) u hu

/-- Second derivative of the infinity asymptotic expansion on $I^\circ$. -/
lemma second_deriv_ratio_eq (k : ℕ) (hδ : 4 * W.δ < (2 : ℝ) ^ (k : ℤ))
    {t : ℝ} (ht : t ∈ annulusIOpen) :
    (2 : ℝ) ^ (k : ℤ) * deriv (deriv γ) ((2 : ℝ) ^ (k : ℤ)) * 0 +
      (2 : ℝ) ^ (k : ℤ) * deriv (deriv γ) ((2 : ℝ) ^ (k : ℤ) * t) /
      deriv γ ((2 : ℝ) ^ (k : ℤ)) = deriv (deriv W.Q) t + deriv (deriv (W.QSeq k)) t := by
  rw [mul_zero, zero_add]
  exact second_deriv_rescaled_eq_add W.four_le_N (zpow_pos (by positivity) _).ne' ht
    W.contDiffAt_Q (W.contDiffAt_QSeq k) fun u hu ↦ by
      simpa using W.asymptotic_Q (-(k : ℤ)) (by simp) (by simpa using hδ) u hu

/-- Normalization $\tilde{Q}'(1) = 1$ for every `NonFlatInftyWitness`. -/
theorem deriv_Q_one : deriv W.Q 1 = 1 := by
  by_contra hne
  have h1 : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (k : ℤ)) atTop atTop := by
    simpa only [zpow_natCast] using tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hpos : 0 < |1 - deriv W.Q 1| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  obtain ⟨k, hkδ, hka⟩ := ((h1.eventually (eventually_gt_atTop (4 * W.δ))).and
    (W.tendsto_a.eventually (gt_mem_nhds hpos))).exists
  have hmem := zpow_mul_mem_puncturedInftyNbhd (j := -(k : ℤ)) (by simpa using hkδ) one_mem_annulusI
  simp only [neg_neg, mul_one] at hmem
  have hd_ne : deriv γ ((2 : ℝ) ^ (k : ℤ)) ≠ 0 := abs_pos.mp (W.deriv_pos _ hmem)
  have hrat := W.deriv_ratio_eq_deriv_Q_add k hkδ one_mem_annulusIOpen
  rw [mul_one, div_self hd_ne] at hrat
  have hbd := W.abs_deriv_QSeq_le k one_mem_annulusI
  rw [show deriv (W.QSeq k) 1 = 1 - deriv W.Q 1 by linarith] at hbd
  linarith [show W.a k < |1 - deriv W.Q 1| from hka]

lemma one_mem_image_deriv_Q : (1 : ℝ) ∈ deriv W.Q '' annulusI :=
  ⟨1, one_mem_annulusI, W.deriv_Q_one⟩

/-- Normalization $\tilde{r}(1) = 1$ for every `NonFlatInftyWitness`. -/
theorem r_one : W.r 1 = 1 := by
  by_contra hne
  have h1 : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (k : ℤ)) atTop atTop := by
    simpa only [zpow_natCast] using tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hpos : 0 < |1 - W.r 1| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  obtain ⟨k, hkδ, hka⟩ := ((h1.eventually (eventually_gt_atTop (4 * W.δ))).and
    (W.tendsto_a.eventually (gt_mem_nhds hpos))).exists
  have h2k_gt : W.δ < (2 : ℝ) ^ (k : ℤ) := by
    linarith [W.δ_pos, show 4 * W.δ < (2 : ℝ) ^ (k : ℤ) from hkδ]
  have hy : deriv γ ((2 : ℝ) ^ (k : ℤ)) ∈ deriv γ '' Set.Ioi W.δ :=
    ⟨(2 : ℝ) ^ (k : ℤ), h2k_gt, rfl⟩
  have hinv_pos : 0 < derivInvInfty γ W.δ (deriv γ ((2 : ℝ) ^ (k : ℤ))) :=
    W.δ_pos.trans (deriv_derivInvInfty_pos hy).2
  have hasymp := W.asymptotic_r (-(k : ℤ)) (by simp) (by simpa using hkδ) 1 W.one_mem_image_deriv_Q
  simp only [neg_neg, one_mul, div_self hinv_pos.ne'] at hasymp
  rw [Int.natAbs_neg, Int.natAbs_natCast] at hasymp
  have hJ_comp : IsCompact (deriv W.Q '' annulusI) :=
    isCompact_annulusI.image_of_continuousOn fun x hx ↦ by
      simpa only [iteratedDeriv_one] using
        (contDiffAt_iteratedDeriv_le (W.contDiffAt_Q x hx)
          (by linarith [W.four_le_N] : 1 ≤ W.N)).continuousAt.continuousWithinAt
  have hbd := (abs_apply_le_cNorm hJ_comp (W.contDiffAt_rSeq k) W.one_mem_image_deriv_Q).trans
    (W.cNorm_rSeq_le k)
  rw [show W.rSeq k 1 = 1 - W.r 1 by linarith] at hbd
  linarith [show W.a k < |1 - W.r 1| from hka]

end NonFlatInftyWitness

end NonFlatInfty

section NonFlatCurveClasses

/-- A curve $\gamma : \mathbb{R} \to \mathbb{R}$ belongs to
$\mathcal{NF} := C(\mathbb{R} \setminus \{0\}) \cap \mathcal{NF}_0 \cap \mathcal{NF}_\infty$. -/
def IsNonFlatCurve (γ : ℝ → ℝ) : Prop :=
  ContinuousOn γ {0}ᶜ ∧ IsNonFlatOrigin γ ∧ IsNonFlatInfty γ

@[simp, grind =] lemma isNonFlatCurve_iff {γ : ℝ → ℝ} :
    IsNonFlatCurve γ ↔ ContinuousOn γ {0}ᶜ ∧ IsNonFlatOrigin γ ∧ IsNonFlatInfty γ := Iff.rfl

/-- A curve $\gamma : \mathbb{R} \to \mathbb{R}$ belongs to
$\mathcal{NF}^C := \mathcal{NF} + \mathbb{R}$ if it differs from an element of $\mathcal{NF}$
by an additive constant. -/
def IsNonFlatCurveUpToConst (γ : ℝ → ℝ) : Prop :=
  ∃ γ₀ : ℝ → ℝ, ∃ c : ℝ, IsNonFlatCurve γ₀ ∧ γ = fun t ↦ γ₀ t + c

@[simp, grind =] lemma isNonFlatCurveUpToConst_iff {γ : ℝ → ℝ} :
    IsNonFlatCurveUpToConst γ ↔
      ∃ γ₀ : ℝ → ℝ, ∃ c : ℝ, IsNonFlatCurve γ₀ ∧ γ = fun t ↦ γ₀ t + c := Iff.rfl

lemma IsNonFlatCurve.continuousOn {γ : ℝ → ℝ} (hγ : IsNonFlatCurve γ) :
    ContinuousOn γ {0}ᶜ := hγ.1

lemma IsNonFlatCurve.isNonFlatOrigin {γ : ℝ → ℝ} (hγ : IsNonFlatCurve γ) :
    IsNonFlatOrigin γ := hγ.2.1

lemma IsNonFlatCurve.isNonFlatInfty {γ : ℝ → ℝ} (hγ : IsNonFlatCurve γ) :
    IsNonFlatInfty γ := hγ.2.2

lemma IsNonFlatCurve.isNonFlatCurveUpToConst {γ : ℝ → ℝ} (hγ : IsNonFlatCurve γ) :
    IsNonFlatCurveUpToConst γ := ⟨γ, 0, hγ, by ext t; simp⟩

lemma IsNonFlatCurve.add_const {γ : ℝ → ℝ} (hγ : IsNonFlatCurve γ) (c : ℝ) :
    IsNonFlatCurveUpToConst (fun t ↦ γ t + c) := ⟨γ, c, hγ, rfl⟩

lemma IsNonFlatCurveUpToConst.add_const {γ : ℝ → ℝ} (hγ : IsNonFlatCurveUpToConst γ) (c : ℝ) :
    IsNonFlatCurveUpToConst (fun t ↦ γ t + c) := by
  rcases hγ with ⟨γ₀, c₀, hγ₀, rfl⟩; exact ⟨γ₀, c₀ + c, hγ₀, by ext t; ring⟩

lemma IsNonFlatCurveUpToConst.exists_isNonFlatCurve_deriv_eq {γ : ℝ → ℝ}
    (hγ : IsNonFlatCurveUpToConst γ) :
    ∃ γ₀ : ℝ → ℝ, IsNonFlatCurve γ₀ ∧ deriv γ = deriv γ₀ := by
  rcases hγ with ⟨γ₀, c, hγ₀, rfl⟩; exact ⟨γ₀, hγ₀, by ext t; exact deriv_add_const c⟩

lemma IsNonFlatCurveUpToConst.continuousOn {γ : ℝ → ℝ} (hγ : IsNonFlatCurveUpToConst γ) :
    ContinuousOn γ {0}ᶜ := by
  rcases hγ with ⟨γ₀, c, hγ₀, rfl⟩; exact hγ₀.continuousOn.add continuousOn_const

end NonFlatCurveClasses

section ExamplesAndWitnesses

open Filter Set
open scoped Topology

/-- A constant function does not belong to $\mathcal{NF}_0$. -/
lemma not_isNonFlatOrigin_const (c : ℝ) : ¬ IsNonFlatOrigin (fun _ ↦ c) := fun ⟨W⟩ ↦ by
  have hpos := W.deriv_pos (W.δ / 2)
    ⟨⟨by linarith [W.δ_pos], by linarith [W.δ_pos]⟩, (half_pos W.δ_pos).ne'⟩
  simp [deriv_const] at hpos

/-- A constant function does not belong to $\mathcal{NF}_\infty$. -/
lemma not_isNonFlatInfty_const (c : ℝ) : ¬ IsNonFlatInfty (fun _ ↦ c) := fun ⟨W⟩ ↦ by
  have hpos := W.deriv_pos (W.δ + 1) (Or.inr (by simp)); simp [deriv_const] at hpos

/-- A constant function does not belong to $\mathcal{NF}$. -/
lemma not_isNonFlatCurve_const (c : ℝ) : ¬ IsNonFlatCurve (fun _ ↦ c) :=
  fun h ↦ not_isNonFlatOrigin_const c h.isNonFlatOrigin

/-- A constant function does not belong to $\mathcal{NF}^C$. -/
theorem not_isNonFlatCurveUpToConst_const (c : ℝ) : ¬ IsNonFlatCurveUpToConst (fun _ ↦ c) := by
  rintro ⟨γ₀, c₀, hγ₀, heq⟩
  rw [show γ₀ = fun _ ↦ c - c₀ by ext t; have := congr_fun heq t; linarith] at hγ₀
  exact not_isNonFlatCurve_const (c - c₀) hγ₀

/-- An affine linear function $t \mapsto a t + b$ does not belong to $\mathcal{NF}_0$. -/
lemma not_isNonFlatOrigin_affine (a b : ℝ) : ¬ IsNonFlatOrigin (fun t ↦ a * t + b) := fun ⟨W⟩ ↦ by
  have h2 := W.deriv_deriv_ne_zero_of_mem_localInverseRadius
    ⟨⟨by linarith [W.localInverseRadius_pos], by linarith [W.localInverseRadius_pos]⟩,
      (half_pos W.localInverseRadius_pos).ne'⟩
  have h1 : deriv (fun t : ℝ ↦ a * t + b) = fun _ ↦ a := by
    ext t; rw [deriv_add_const, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
  rw [h1, deriv_const] at h2; exact h2 rfl

/-- The identity curve $\gamma(t) = t$ does not belong to $\mathcal{NF}$. -/
lemma not_isNonFlatCurve_id : ¬ IsNonFlatCurve id := fun h ↦ by
  rw [show (id : ℝ → ℝ) = fun t ↦ 1 * t + 0 by ext t; simp] at h
  exact not_isNonFlatOrigin_affine 1 0 h.isNonFlatOrigin

/-- The identity curve $\gamma(t) = t$ does not belong to $\mathcal{NF}^C$. -/
theorem not_isNonFlatCurveUpToConst_id : ¬ IsNonFlatCurveUpToConst id := by
  rintro ⟨γ₀, c, hγ₀, heq⟩
  rw [show γ₀ = fun t ↦ 1 * t + (-c) by
    ext t; have := congr_fun heq t; change t = γ₀ t + c at this; linarith] at hγ₀
  exact not_isNonFlatOrigin_affine 1 (-c) hγ₀.isNonFlatOrigin

private lemma deriv_sq_fun : deriv (fun t : ℝ ↦ t ^ 2) = fun t ↦ 2 * t := by ext t; simp

private lemma deriv_sq_div_two : deriv (fun u : ℝ ↦ u ^ 2 / 2) = fun u ↦ u := by
  ext u; rw [deriv_div_const, deriv_sq_fun]; ring

private lemma injOn_deriv_sq (S : Set ℝ) : Set.InjOn (deriv (fun s : ℝ ↦ s ^ 2)) S := by
  rw [deriv_sq_fun]; intro x _ y _ hxy; linarith

private lemma asymptotic_Q_sq {s t : ℝ} (hs : s ≠ 0) :
    (s * t) ^ 2 / (s * deriv (fun u : ℝ ↦ u ^ 2) s) = t ^ 2 / 2 + 0 := by
  rw [deriv_sq_fun]; field_simp; ring

private lemma dual_phase_lip_id {t₁ t₂ : ℝ} (hne : t₁ ≠ t₂) :
    (1 : ℝ) / 2 ≤ |t₁ * deriv (fun s : ℝ ↦ s) t₁ - t₂ * deriv (fun s : ℝ ↦ s) t₂| / |t₁ - t₂| := by
  rw [deriv_id'', mul_one, mul_one, div_self (abs_ne_zero.mpr (sub_ne_zero.mpr hne))]; norm_num

private lemma derivInvOrigin_sq_apply {δ t : ℝ} (ht : t ∈ puncturedOriginNbhd δ) :
    derivInvOrigin (fun s : ℝ ↦ s ^ 2) δ (2 * t) = t := by
  have hdisj : Disjoint (deriv (fun s : ℝ ↦ s ^ 2) '' Set.Ioo 0 δ)
      (deriv (fun s : ℝ ↦ s ^ 2) '' Set.Ioo (-δ) 0) := by
    rw [deriv_sq_fun, Set.disjoint_iff]
    rintro _ ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, heq⟩⟩; linarith [hx₁.1, hx₂.2]
  rw [show 2 * t = deriv (fun s : ℝ ↦ s ^ 2) t by rw [deriv_sq_fun]]
  rcases lt_or_gt_of_ne ht.2 with hneg | hpos
  · exact derivInvOrigin_apply_neg (injOn_deriv_sq _) hdisj ⟨ht.1.1, hneg⟩
  · exact derivInvOrigin_apply_pos (injOn_deriv_sq _) ⟨hpos, ht.1.2⟩

private lemma derivInvInfty_sq_apply {δ t : ℝ} (hδ : 0 < δ) (ht : t ∈ puncturedInftyNbhd δ) :
    derivInvInfty (fun s : ℝ ↦ s ^ 2) δ (2 * t) = t := by
  have hdisj : Disjoint (deriv (fun s : ℝ ↦ s ^ 2) '' Set.Ioi δ)
      (deriv (fun s : ℝ ↦ s ^ 2) '' Set.Iio (-δ)) := by
    rw [deriv_sq_fun, Set.disjoint_iff]
    rintro _ ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, heq⟩⟩; simp only [mem_Ioi, mem_Iio] at hx₁ hx₂; linarith
  rw [show 2 * t = deriv (fun s : ℝ ↦ s ^ 2) t by rw [deriv_sq_fun]]
  exact ht.elim (derivInvInfty_apply_neg (injOn_deriv_sq _) hdisj)
    (derivInvInfty_apply_pos (injOn_deriv_sq _))

private lemma subsingleton_dyadic_pow_interval {d : ℕ} (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c)
    (S : Set ℤ) (α : ℝ) :
    {j : ℤ | j ∈ S ∧ c * ((2 : ℝ) ^ (-j)) ^ d ∈ Set.Icc α (2 * α)}.Subsingleton := by
  rintro j₁ ⟨_, hj₁⟩ j₂ ⟨_, hj₂⟩; by_contra hne
  have haux : ∀ {a b : ℤ}, a < b → c * ((2 : ℝ) ^ (-a)) ^ d ∈ Set.Icc α (2 * α) →
      c * ((2 : ℝ) ^ (-b)) ^ d ∈ Set.Icc α (2 * α) → False := fun {a b} hab ha hb ↦ by
    have hpow : (2 : ℝ) ^ (-b + 1) ≤ (2 : ℝ) ^ (-a) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_add₀ (by norm_num), zpow_one, mul_comm _ 2] at hpow
    have hposb : 0 < (2 : ℝ) ^ (-b) := zpow_pos (by positivity) _
    have hpowd : (2 * (2 : ℝ) ^ (-b)) ^ d ≤ ((2 : ℝ) ^ (-a)) ^ d :=
      pow_le_pow_left₀ (by positivity) hpow d
    rw [mul_pow] at hpowd
    have h4d : (4 : ℝ) ≤ (2 : ℝ) ^ d := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num]
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd
    have hc_le : 4 * (c * ((2 : ℝ) ^ (-b)) ^ d) ≤ c * ((2 : ℝ) ^ (-a)) ^ d := by
      calc 4 * (c * ((2 : ℝ) ^ (-b)) ^ d)
          ≤ c * ((2 : ℝ) ^ d * ((2 : ℝ) ^ (-b)) ^ d) := by
            nlinarith [mul_nonneg hc.le (pow_nonneg hposb.le d)]
        _ ≤ c * ((2 : ℝ) ^ (-a)) ^ d := mul_le_mul_of_nonneg_left hpowd hc.le
    have hpos_cb : 0 < c * ((2 : ℝ) ^ (-b)) ^ d := mul_pos hc (pow_pos hposb d)
    linarith [ha.2, hb.1]
  exact (lt_or_gt_of_ne hne).elim (fun h ↦ haux h hj₁ hj₂) (fun h ↦ haux h hj₂ hj₁)

private lemma subsingleton_dyadic_sq_interval (S : Set ℤ) (α : ℝ) :
    {j : ℤ | j ∈ S ∧
      |(2 : ℝ) ^ (-j) * deriv (fun t : ℝ ↦ t ^ 2) ((2 : ℝ) ^ (-j))| ∈
        Set.Icc α (2 * α)}.Subsingleton := by
  refine (subsingleton_dyadic_pow_interval (d := 2) (by decide) two_pos S α).anti fun j hj ↦
    ⟨hj.1, ?_⟩
  have hpos : 0 < (2 : ℝ) ^ (-j) := zpow_pos two_pos _
  have hj2 := hj.2
  rw [deriv_sq_fun] at hj2
  dsimp only at hj2
  rwa [show (2 : ℝ) ^ (-j) * (2 * (2 : ℝ) ^ (-j)) = 2 * ((2 : ℝ) ^ (-j)) ^ 2 by ring,
    abs_of_pos (by positivity)] at hj2

private lemma ncard_dyadic_sq_interval_le_one (S : Set ℤ) (α : ℝ) :
    Set.ncard {j : ℤ | j ∈ S ∧
      |(2 : ℝ) ^ (-j) * deriv (fun t : ℝ ↦ t ^ 2) ((2 : ℝ) ^ (-j))| ∈ Set.Icc α (2 * α)} ≤ 1 := by
  rcases (subsingleton_dyadic_sq_interval S α).eq_empty_or_singleton with h | ⟨_, h⟩ <;>
    · rw [h]; simp

private noncomputable def nonFlatOriginWitnessSq : NonFlatOriginWitness (fun t ↦ t ^ 2) where
  δ := 1; δ_pos := one_pos; N := 4; four_le_N := le_rfl
  contDiffOn_γ := (contDiff_id.pow 2).contDiffOn
  deriv_pos := fun _ ht ↦ by
    rw [deriv_sq_fun, abs_mul, abs_of_pos two_pos]; exact mul_pos two_pos (abs_pos.mpr ht.2)
  M := 1
  variation_bound := fun α _ ↦ ⟨(subsingleton_dyadic_sq_interval nonnegInt α).finite,
    ncard_dyadic_sq_interval_le_one nonnegInt α⟩
  a := fun j ↦ 1 / ((j : ℝ) + 1); a_pos := fun _ ↦ by positivity
  tendsto_a := tendsto_one_div_add_atTop_nhds_zero_nat
  Q := fun t ↦ t ^ 2 / 2; QSeq := fun _ _ ↦ 0
  contDiffAt_Q := fun _ _ ↦ ((contDiff_id.pow 2).div_const 2).contDiffAt
  contDiffAt_QSeq := fun _ _ _ ↦ contDiffAt_const
  cNorm_QSeq_le := fun _ ↦ by rw [cNorm_zero]; positivity
  asymptotic_Q := fun j _ _ _ ↦ asymptotic_Q_sq (zpow_pos (by positivity) _).ne'
  r := fun s ↦ s; rSeq := fun _ _ ↦ 0
  contDiffAt_r := fun _ _ ↦ contDiffAt_id
  contDiffAt_rSeq := fun _ _ _ ↦ contDiffAt_const
  cNorm_rSeq_le := fun _ ↦ by rw [cNorm_zero]; positivity
  asymptotic_r := fun j hδ _ ⟨t, ht, hst⟩ ↦ by
    subst hst; rw [deriv_sq_div_two, deriv_sq_fun]
    have h1 : (2 : ℝ) ^ (-(j : ℤ)) ∈ puncturedOriginNbhd 1 := by
      simpa using zpow_mul_mem_puncturedOriginNbhd hδ one_mem_annulusI
    rw [show t * (2 * (2 : ℝ) ^ (-(j : ℤ))) = 2 * ((2 : ℝ) ^ (-(j : ℤ)) * t) by ring,
      derivInvOrigin_sq_apply (zpow_mul_mem_puncturedOriginNbhd hδ ht), derivInvOrigin_sq_apply h1]
    have hpow : (2 : ℝ) ^ (-(j : ℤ)) ≠ 0 := (zpow_pos (by positivity) _).ne'
    field_simp; ring
  cγ := 1 / 2; cγ_pos := by positivity
  second_deriv_Q_ge := fun _ _ ↦ by rw [deriv_sq_div_two, deriv_id'', abs_one]; norm_num
  deriv_r_ge := fun _ _ ↦ by rw [deriv_id'', abs_one]; norm_num
  dual_phase_lip_ge := fun _ _ _ _ hne ↦ dual_phase_lip_id hne

private noncomputable def nonFlatInftyWitnessSq : NonFlatInftyWitness (fun t ↦ t ^ 2) where
  δ := 1; δ_pos := one_pos; N := 4; four_le_N := le_rfl
  contDiffOn_γ := (contDiff_id.pow 2).contDiffOn
  deriv_pos := fun _ ht ↦ by
    rw [deriv_sq_fun, abs_mul, abs_of_pos two_pos]
    rcases ht with hneg | hpos <;>
      exact mul_pos two_pos (abs_pos.mpr (by simp only [mem_Iio, mem_Ioi] at *; linarith))
  M := 1
  variation_bound := fun α _ ↦ ⟨(subsingleton_dyadic_sq_interval nonposInt α).finite,
    ncard_dyadic_sq_interval_le_one nonposInt α⟩
  a := fun k ↦ 1 / ((k : ℝ) + 1); a_pos := fun _ ↦ by positivity
  tendsto_a := tendsto_one_div_add_atTop_nhds_zero_nat
  Q := fun t ↦ t ^ 2 / 2; QSeq := fun _ _ ↦ 0
  contDiffAt_Q := fun _ _ ↦ ((contDiff_id.pow 2).div_const 2).contDiffAt
  contDiffAt_QSeq := fun _ _ _ ↦ contDiffAt_const
  cNorm_QSeq_le := fun _ ↦ by rw [cNorm_zero]; positivity
  asymptotic_Q := fun j _ _ _ _ ↦ asymptotic_Q_sq (zpow_pos (by positivity) _).ne'
  r := fun s ↦ s; rSeq := fun _ _ ↦ 0
  contDiffAt_r := fun _ _ ↦ contDiffAt_id
  contDiffAt_rSeq := fun _ _ _ ↦ contDiffAt_const
  cNorm_rSeq_le := fun _ ↦ by rw [cNorm_zero]; positivity
  asymptotic_r := fun j _ hδ _ ⟨t, ht, hst⟩ ↦ by
    subst hst; rw [deriv_sq_div_two, deriv_sq_fun]
    have h1 : (2 : ℝ) ^ (-j) ∈ puncturedInftyNbhd 1 := by
      simpa using zpow_mul_mem_puncturedInftyNbhd hδ one_mem_annulusI
    rw [show t * (2 * (2 : ℝ) ^ (-j)) = 2 * ((2 : ℝ) ^ (-j) * t) by ring,
      derivInvInfty_sq_apply one_pos (zpow_mul_mem_puncturedInftyNbhd hδ ht),
      derivInvInfty_sq_apply one_pos h1]
    have hpow : (2 : ℝ) ^ (-j) ≠ 0 := (zpow_pos (by positivity) _).ne'
    field_simp; ring
  cγ := 1 / 2; cγ_pos := by positivity
  second_deriv_Q_ge := fun _ _ ↦ by rw [deriv_sq_div_two, deriv_id'', abs_one]; norm_num
  deriv_r_ge := fun _ _ ↦ by rw [deriv_id'', abs_one]; norm_num
  dual_phase_lip_ge := fun _ _ _ _ hne ↦ dual_phase_lip_id hne

/-- The parabola $\gamma(t) = t^2$ belongs to $\mathcal{NF}_0$. -/
theorem isNonFlatOrigin_sq : IsNonFlatOrigin (fun t ↦ t ^ 2) := ⟨nonFlatOriginWitnessSq⟩

/-- The parabola $\gamma(t) = t^2$ belongs to $\mathcal{NF}_\infty$. -/
theorem isNonFlatInfty_sq : IsNonFlatInfty (fun t ↦ t ^ 2) := ⟨nonFlatInftyWitnessSq⟩

/-- The parabola $\gamma(t) = t^2$ belongs to $\mathcal{NF}$. -/
theorem isNonFlatCurve_sq : IsNonFlatCurve (fun t ↦ t ^ 2) :=
  ⟨(continuous_pow 2).continuousOn, isNonFlatOrigin_sq, isNonFlatInfty_sq⟩

/-- The parabola $\gamma(t) = t^2$ belongs to $\mathcal{NF}^C$. -/
theorem isNonFlatCurveUpToConst_sq : IsNonFlatCurveUpToConst (fun t ↦ t ^ 2) :=
  isNonFlatCurve_sq.isNonFlatCurveUpToConst

private lemma deriv_cube_fun : deriv (fun t : ℝ ↦ t ^ 3) = fun t ↦ 3 * t ^ 2 := by
  ext t; simp

private lemma deriv_cube_div_three : deriv (fun u : ℝ ↦ u ^ 3 / 3) = fun u ↦ u ^ 2 := by
  ext u; rw [deriv_div_const, deriv_cube_fun]; ring

private lemma injOn_deriv_cube_pos (S : Set ℝ) (hS : ∀ x ∈ S, 0 < x) :
    Set.InjOn (deriv (fun s : ℝ ↦ s ^ 3)) S := by
  rw [deriv_cube_fun]; intro x hx y hy hxy
  have hsq : x ^ 2 = y ^ 2 := by linarith
  nlinarith [hS x hx, hS y hy]

private lemma mem_Icc_of_mem_image_deriv_cube {s : ℝ}
    (hs : s ∈ deriv (fun u : ℝ ↦ u ^ 3 / 3) '' annulusI) :
    (1 : ℝ) / 16 ≤ s ∧ s ≤ 16 := by
  rcases hs with ⟨t, ht, rfl⟩
  rw [deriv_cube_div_three]; dsimp only; rw [← sq_abs]
  exact ⟨by nlinarith [ht.1, abs_nonneg t], by nlinarith [ht.2, abs_nonneg t]⟩

private lemma sqrt_le_four_of_le_sixteen {s : ℝ} (hs : s ≤ 16) : Real.sqrt s ≤ 4 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma quarter_le_sqrt_of_one_sixteenth_le {s : ℝ} (hs : (1 : ℝ) / 16 ≤ s) :
    (1 : ℝ) / 4 ≤ Real.sqrt s := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma derivInvOrigin_cube_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    derivInvOrigin (fun s : ℝ ↦ s ^ 3) 1 (3 * t ^ 2) = t := by
  rw [show 3 * t ^ 2 = deriv (fun s : ℝ ↦ s ^ 3) t by rw [deriv_cube_fun]]
  exact derivInvOrigin_apply_pos (injOn_deriv_cube_pos _ fun _ hx ↦ hx.1) ⟨ht0, ht1⟩

private lemma derivInvInfty_cube_pos {t : ℝ} (ht1 : 1 < t) :
    derivInvInfty (fun s : ℝ ↦ s ^ 3) 1 (3 * t ^ 2) = t := by
  rw [show 3 * t ^ 2 = deriv (fun s : ℝ ↦ s ^ 3) t by rw [deriv_cube_fun]]
  exact derivInvInfty_apply_pos (injOn_deriv_cube_pos _ fun _ hx ↦ zero_lt_one.trans hx) ht1

private lemma dual_phase_lip_sqrt {t₁ t₂ : ℝ} (h₁ : (1 : ℝ) / 16 ≤ t₁ ∧ t₁ ≤ 16)
    (h₂ : (1 : ℝ) / 16 ≤ t₂ ∧ t₂ ≤ 16) (hne : t₁ ≠ t₂) :
    (1 : ℝ) / 16 ≤ |t₁ * deriv Real.sqrt t₁ - t₂ * deriv Real.sqrt t₂| / |t₁ - t₂| := by
  have hp₁ : 0 < t₁ := by linarith [h₁.1]
  have hp₂ : 0 < t₂ := by linarith [h₂.1]
  have hd₁ : t₁ * deriv Real.sqrt t₁ = Real.sqrt t₁ / 2 := by
    rw [(Real.hasDerivAt_sqrt hp₁.ne').deriv]
    have hsq : Real.sqrt t₁ ≠ 0 := (Real.sqrt_pos.mpr hp₁).ne'
    calc t₁ * (1 / (2 * Real.sqrt t₁))
        = (Real.sqrt t₁ * Real.sqrt t₁) / (2 * Real.sqrt t₁) := by
          rw [Real.mul_self_sqrt hp₁.le]; ring
      _ = Real.sqrt t₁ / 2 := by field_simp [hsq]
  have hd₂ : t₂ * deriv Real.sqrt t₂ = Real.sqrt t₂ / 2 := by
    rw [(Real.hasDerivAt_sqrt hp₂.ne').deriv]
    have hsq : Real.sqrt t₂ ≠ 0 := (Real.sqrt_pos.mpr hp₂).ne'
    calc t₂ * (1 / (2 * Real.sqrt t₂))
        = (Real.sqrt t₂ * Real.sqrt t₂) / (2 * Real.sqrt t₂) := by
          rw [Real.mul_self_sqrt hp₂.le]; ring
      _ = Real.sqrt t₂ / 2 := by field_simp [hsq]
  have hsum_pos : 0 < Real.sqrt t₁ + Real.sqrt t₂ :=
    add_pos (Real.sqrt_pos.mpr hp₁) (Real.sqrt_pos.mpr hp₂)
  have hdiff : t₁ - t₂ = (Real.sqrt t₁ - Real.sqrt t₂) * (Real.sqrt t₁ + Real.sqrt t₂) := by
    calc t₁ - t₂ = Real.sqrt t₁ * Real.sqrt t₁ - Real.sqrt t₂ * Real.sqrt t₂ := by
          rw [Real.mul_self_sqrt hp₁.le, Real.mul_self_sqrt hp₂.le]
      _ = (Real.sqrt t₁ - Real.sqrt t₂) * (Real.sqrt t₁ + Real.sqrt t₂) := by ring
  have hsq_ne : Real.sqrt t₁ - Real.sqrt t₂ ≠ 0 := fun h0 ↦
    sub_ne_zero.mpr hne (by rw [hdiff, h0, zero_mul])
  have hnum : |Real.sqrt t₁ / 2 - Real.sqrt t₂ / 2| = |Real.sqrt t₁ - Real.sqrt t₂| / 2 := by
    rw [← sub_div, abs_div, show |(2 : ℝ)| = 2 by norm_num]
  have hquot :
      (|Real.sqrt t₁ - Real.sqrt t₂| / 2) / |t₁ - t₂| =
        1 / ((Real.sqrt t₁ + Real.sqrt t₂) * 2) := by
    rw [hdiff, abs_mul, abs_of_pos hsum_pos]
    have habs_ne : |Real.sqrt t₁ - Real.sqrt t₂| ≠ 0 := abs_ne_zero.mpr hsq_ne
    field_simp [habs_ne, hsum_pos.ne']
  rw [hd₁, hd₂, hnum, hquot]
  have hs₁ := sqrt_le_four_of_le_sixteen h₁.2
  have hs₂ := sqrt_le_four_of_le_sixteen h₂.2
  have hden_pos : 0 < (Real.sqrt t₁ + Real.sqrt t₂) * 2 := mul_pos hsum_pos two_pos
  exact one_div_le_one_div_of_le hden_pos (by linarith)

private lemma subsingleton_dyadic_cube_interval (S : Set ℤ) (α : ℝ) :
    {j : ℤ | j ∈ S ∧
      |(2 : ℝ) ^ (-j) * deriv (fun t : ℝ ↦ t ^ 3) ((2 : ℝ) ^ (-j))| ∈
        Set.Icc α (2 * α)}.Subsingleton := by
  refine (subsingleton_dyadic_pow_interval (d := 3) (by decide) (by norm_num : (0 : ℝ) < 3) S
    α).anti fun j hj ↦ ⟨hj.1, ?_⟩
  have hpos : 0 < (2 : ℝ) ^ (-j) := zpow_pos two_pos _
  have hj2 := hj.2
  rw [deriv_cube_fun] at hj2
  dsimp only at hj2
  rwa [show (2 : ℝ) ^ (-j) * (3 * ((2 : ℝ) ^ (-j)) ^ 2) =
    3 * ((2 : ℝ) ^ (-j)) ^ 3 by ring, abs_of_pos (by positivity)] at hj2

private noncomputable def nonFlatOriginWitnessCube : NonFlatOriginWitness (fun t ↦ t ^ 3) where
  δ := 1; δ_pos := one_pos; N := 4; four_le_N := le_rfl
  contDiffOn_γ := (contDiff_id.pow 3).contDiffOn
  deriv_pos := fun _ ht ↦ by
    rw [deriv_cube_fun, abs_of_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero ht.2))]
    exact mul_pos (by norm_num) (sq_pos_of_ne_zero ht.2)
  M := 1
  variation_bound := fun α _ ↦ ⟨(subsingleton_dyadic_cube_interval nonnegInt α).finite, by
    rcases (subsingleton_dyadic_cube_interval nonnegInt α).eq_empty_or_singleton with
      h | ⟨_, h⟩ <;> · rw [h]; simp⟩
  a := fun j ↦ 1 / ((j : ℝ) + 1); a_pos := fun _ ↦ by positivity
  tendsto_a := tendsto_one_div_add_atTop_nhds_zero_nat
  Q := fun t ↦ t ^ 3 / 3; QSeq := fun _ _ ↦ 0
  contDiffAt_Q := fun _ _ ↦ ((contDiff_id.pow 3).div_const 3).contDiffAt
  contDiffAt_QSeq := fun _ _ _ ↦ contDiffAt_const
  cNorm_QSeq_le := fun _ ↦ by rw [cNorm_zero]; positivity
  asymptotic_Q := fun j _ t _ ↦ by
    have hs : (2 : ℝ) ^ (-(j : ℤ)) ≠ 0 := (zpow_pos two_pos _).ne'
    rw [deriv_cube_fun]; field_simp [hs]; ring
  r := Real.sqrt; rSeq := fun _ _ ↦ 0
  contDiffAt_r := fun s hs ↦
    Real.contDiffAt_sqrt (by linarith [(mem_Icc_of_mem_image_deriv_cube hs).1])
  contDiffAt_rSeq := fun _ _ _ ↦ contDiffAt_const
  cNorm_rSeq_le := fun _ ↦ by rw [cNorm_zero]; positivity
  asymptotic_r := fun j hδ s hs ↦ by
    have hsb := mem_Icc_of_mem_image_deriv_cube hs
    have hs_pos : 0 < s := by linarith [hsb.1]
    have hpow : 0 < (2 : ℝ) ^ (-(j : ℤ)) := zpow_pos two_pos _
    have hsq_le := sqrt_le_four_of_le_sixteen hsb.2
    rw [deriv_cube_fun, show s * (3 * ((2 : ℝ) ^ (-(j : ℤ))) ^ 2) =
      3 * (Real.sqrt s * (2 : ℝ) ^ (-(j : ℤ))) ^ 2 by rw [mul_pow, Real.sq_sqrt hs_pos.le]; ring,
      derivInvOrigin_cube_pos (mul_pos (Real.sqrt_pos.mpr hs_pos) hpow)
        (by nlinarith [hpow]),
      derivInvOrigin_cube_pos hpow (by linarith), mul_div_cancel_right₀ _ hpow.ne', add_zero]
  cγ := 1 / 16; cγ_pos := by positivity
  second_deriv_Q_ge := fun t ht ↦ by
    rw [deriv_cube_div_three, deriv_sq_fun, abs_mul, abs_of_pos two_pos]; linarith [ht.1]
  deriv_r_ge := fun s hs ↦ by
    have hsb := mem_Icc_of_mem_image_deriv_cube hs
    have hp : 0 < s := by linarith [hsb.1]
    rw [(Real.hasDerivAt_sqrt hp.ne').deriv, abs_of_pos (by positivity)]
    have hsq := sqrt_le_four_of_le_sixteen hsb.2
    have hden_pos : 0 < 2 * Real.sqrt s := mul_pos two_pos (Real.sqrt_pos.mpr hp)
    exact one_div_le_one_div_of_le hden_pos (by linarith)
  dual_phase_lip_ge := fun t₁ ht₁ t₂ ht₂ hne ↦
    dual_phase_lip_sqrt (mem_Icc_of_mem_image_deriv_cube ht₁)
      (mem_Icc_of_mem_image_deriv_cube ht₂) hne

private noncomputable def nonFlatInftyWitnessCube : NonFlatInftyWitness (fun t ↦ t ^ 3) where
  δ := 1; δ_pos := one_pos; N := 4; four_le_N := le_rfl
  contDiffOn_γ := (contDiff_id.pow 3).contDiffOn
  deriv_pos := fun t ht ↦ by
    have hne : t ≠ 0 := ht.elim (fun h ↦ by simp only [mem_Iio] at h; linarith)
      (fun h ↦ by simp only [mem_Ioi] at h; linarith)
    rw [deriv_cube_fun, abs_of_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hne))]
    exact mul_pos (by norm_num) (sq_pos_of_ne_zero hne)
  M := 1
  variation_bound := fun α _ ↦ ⟨(subsingleton_dyadic_cube_interval nonposInt α).finite, by
    rcases (subsingleton_dyadic_cube_interval nonposInt α).eq_empty_or_singleton with
      h | ⟨_, h⟩ <;> · rw [h]; simp⟩
  a := fun k ↦ 1 / ((k : ℝ) + 1); a_pos := fun _ ↦ by positivity
  tendsto_a := tendsto_one_div_add_atTop_nhds_zero_nat
  Q := fun t ↦ t ^ 3 / 3; QSeq := fun _ _ ↦ 0
  contDiffAt_Q := fun _ _ ↦ ((contDiff_id.pow 3).div_const 3).contDiffAt
  contDiffAt_QSeq := fun _ _ _ ↦ contDiffAt_const
  cNorm_QSeq_le := fun _ ↦ by rw [cNorm_zero]; positivity
  asymptotic_Q := fun j _ _ t _ ↦ by
    have hs : (2 : ℝ) ^ (-j) ≠ 0 := (zpow_pos two_pos _).ne'
    rw [deriv_cube_fun]; field_simp [hs]; ring
  r := Real.sqrt; rSeq := fun _ _ ↦ 0
  contDiffAt_r := fun s hs ↦
    Real.contDiffAt_sqrt (by linarith [(mem_Icc_of_mem_image_deriv_cube hs).1])
  contDiffAt_rSeq := fun _ _ _ ↦ contDiffAt_const
  cNorm_rSeq_le := fun _ ↦ by rw [cNorm_zero]; positivity
  asymptotic_r := fun j _ hδ s hs ↦ by
    have hsb := mem_Icc_of_mem_image_deriv_cube hs
    have hs_pos : 0 < s := by linarith [hsb.1]
    have hpow : 0 < (2 : ℝ) ^ (-j) := zpow_pos two_pos _
    have hsq_ge := quarter_le_sqrt_of_one_sixteenth_le hsb.1
    rw [deriv_cube_fun, show s * (3 * ((2 : ℝ) ^ (-j)) ^ 2) =
      3 * (Real.sqrt s * (2 : ℝ) ^ (-j)) ^ 2 by rw [mul_pow, Real.sq_sqrt hs_pos.le]; ring,
      derivInvInfty_cube_pos (by nlinarith [hpow]),
      derivInvInfty_cube_pos (by linarith), mul_div_cancel_right₀ _ hpow.ne', add_zero]
  cγ := 1 / 16; cγ_pos := by positivity
  second_deriv_Q_ge := fun t ht ↦ by
    rw [deriv_cube_div_three, deriv_sq_fun, abs_mul, abs_of_pos two_pos]; linarith [ht.1]
  deriv_r_ge := fun s hs ↦ by
    have hsb := mem_Icc_of_mem_image_deriv_cube hs
    have hp : 0 < s := by linarith [hsb.1]
    rw [(Real.hasDerivAt_sqrt hp.ne').deriv, abs_of_pos (by positivity)]
    have hsq := sqrt_le_four_of_le_sixteen hsb.2
    have hden_pos : 0 < 2 * Real.sqrt s := mul_pos two_pos (Real.sqrt_pos.mpr hp)
    exact one_div_le_one_div_of_le hden_pos (by linarith)
  dual_phase_lip_ge := fun t₁ ht₁ t₂ ht₂ hne ↦
    dual_phase_lip_sqrt (mem_Icc_of_mem_image_deriv_cube ht₁)
      (mem_Icc_of_mem_image_deriv_cube ht₂) hne

/-- The cubic monomial $\gamma(t) = t^3$ belongs to $\mathcal{NF}_0$. -/
theorem isNonFlatOrigin_cube : IsNonFlatOrigin (fun t ↦ t ^ 3) := ⟨nonFlatOriginWitnessCube⟩

/-- The cubic monomial $\gamma(t) = t^3$ belongs to $\mathcal{NF}_\infty$. -/
theorem isNonFlatInfty_cube : IsNonFlatInfty (fun t ↦ t ^ 3) := ⟨nonFlatInftyWitnessCube⟩

/-- The cubic monomial $\gamma(t) = t^3$ belongs to $\mathcal{NF}$. -/
theorem isNonFlatCurve_cube : IsNonFlatCurve (fun t ↦ t ^ 3) :=
  ⟨(continuous_pow 3).continuousOn, isNonFlatOrigin_cube, isNonFlatInfty_cube⟩

/-- The cubic monomial $\gamma(t) = t^3$ belongs to $\mathcal{NF}^C$. -/
theorem isNonFlatCurveUpToConst_cube : IsNonFlatCurveUpToConst (fun t ↦ t ^ 3) :=
  isNonFlatCurve_cube.isNonFlatCurveUpToConst

end ExamplesAndWitnesses

end MeasureTheory
