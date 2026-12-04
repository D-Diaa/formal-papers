module

public import PaperLib.Dynamics.Hamiltonian.ActionAngle
public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
public import TauCeti.Analysis.Calculus.PeriodicDeriv
public import TauCeti.Analysis.Holder.Interpolation

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tame $C^k$ Estimates and Landau--Kolmogorov Interpolation

This module develops global $C^k$ seminorms (`Dynamics.derivSup`, `Dynamics.cNorm`) on real normed
spaces, multistep Landau--Kolmogorov derivative interpolation, Moser tame product and composition
estimates, tame operator inversion bounds near the identity, and uniform derivative bounds for
$2\pi\mathbb{Z}^\iota$-periodic and angle-periodic smooth functions.

## Main declarations

- `Dynamics.derivSup`, `Dynamics.cNorm`, `Dynamics.IsSmoothBounded`: global $C^k$ derivative
  suprema and smooth-boundedness predicate.
- `Dynamics.landau_kolmogorov_one_step`, `Dynamics.landau_kolmogorov_multistep`: multiplicative
  Landau--Kolmogorov interpolation inequalities for iterated Fréchet derivatives.
- `Dynamics.tame_bilinear_cNorm`: Moser tame product bound for continuous bilinear maps.
- `Dynamics.tame_comp_norm_iteratedFDeriv`, `Dynamics.tame_comp_cNorm`: Moser tame composition
  estimates for $C^\infty$ maps on open domains.
- `Dynamics.tame_clm_inverse_cNorm`: tame $C^k$ bound for pointwise inverses of continuous linear
  map families within distance $1/2$ of the identity.
- `Dynamics.IsTwoPiPeriodic.isSmoothBounded`,
  `Dynamics.exists_bound_iteratedFDeriv_of_isAnglePeriodicOn`: compactness derivative bounds for
  $2\pi\mathbb{Z}^\iota$-periodic and angle-periodic $C^\infty$ functions.
-/

@[expose] public section

namespace Dynamics

open Set Filter Topology
open scoped ContDiff

/-! ### Global $C^k$ seminorms -/

section CNorm

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The global supremum of the norm of the `j`-th Fréchet derivative of `f`. -/
noncomputable def derivSup (j : ℕ) (f : E → F) : ℝ :=
  ⨆ x : E, ‖iteratedFDeriv ℝ j f x‖

/-- The global $C^k$ norm $\sum_{j=0}^k \sup_x \|D^j f(x)\|$ of `f`. -/
noncomputable def cNorm (k : ℕ) (f : E → F) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), derivSup j f

/-- A function `f : E → F` is smooth and bounded in every $C^k$ norm if it is $C^\infty$ and every
iterated Fréchet derivative is globally bounded. -/
def IsSmoothBounded (f : E → F) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧ ∀ j : ℕ, BddAbove (Set.range fun x : E ↦ ‖iteratedFDeriv ℝ j f x‖)

lemma derivSup_nonneg (j : ℕ) (f : E → F) : 0 ≤ derivSup j f :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _

lemma cNorm_nonneg (k : ℕ) (f : E → F) : 0 ≤ cNorm k f :=
  Finset.sum_nonneg fun j _ ↦ derivSup_nonneg j f

lemma derivSup_le {j : ℕ} {f : E → F} {M : ℝ}
    (h : ∀ x : E, ‖iteratedFDeriv ℝ j f x‖ ≤ M) : derivSup j f ≤ M :=
  ciSup_le h

lemma norm_iteratedFDeriv_le_derivSup {j : ℕ} {f : E → F}
    (hb : BddAbove (Set.range fun x : E ↦ ‖iteratedFDeriv ℝ j f x‖)) (x : E) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ derivSup j f :=
  le_ciSup hb x

lemma derivSup_le_cNorm {j k : ℕ} (hjk : j ≤ k) (f : E → F) :
    derivSup j f ≤ cNorm k f :=
  Finset.single_le_sum (fun i _ ↦ derivSup_nonneg i f)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hjk))

lemma cNorm_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (f : E → F) :
    cNorm k₁ f ≤ cNorm k₂ f :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hk))
    (fun j _ _ ↦ derivSup_nonneg j f)

lemma norm_iteratedFDeriv_le_cNorm {j k : ℕ} {f : E → F} (hjk : j ≤ k)
    (hb : BddAbove (Set.range fun x : E ↦ ‖iteratedFDeriv ℝ j f x‖)) (x : E) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ cNorm k f :=
  (norm_iteratedFDeriv_le_derivSup hb x).trans (derivSup_le_cNorm hjk f)

lemma norm_apply_le_cNorm_zero {f : E → F} (hf : IsSmoothBounded f) (x : E) :
    ‖f x‖ ≤ cNorm 0 f := by
  simpa only [norm_iteratedFDeriv_zero] using
    norm_iteratedFDeriv_le_cNorm (Nat.zero_le 0) (hf.2 0) x

lemma norm_apply_le_cNorm {k : ℕ} {f : E → F} (hf : IsSmoothBounded f) (x : E) :
    ‖f x‖ ≤ cNorm k f :=
  (norm_apply_le_cNorm_zero hf x).trans (cNorm_mono (Nat.zero_le k) f)

lemma norm_fderiv_le_cNorm_one {f : E → F} (hf : IsSmoothBounded f) (x : E) :
    ‖fderiv ℝ f x‖ ≤ cNorm 1 f := by
  simpa only [norm_iteratedFDeriv_one] using
    norm_iteratedFDeriv_le_cNorm le_rfl (hf.2 1) x

lemma derivSup_zero_eq (f : E → F) : derivSup 0 f = ⨆ x : E, ‖f x‖ := by
  simp only [derivSup, norm_iteratedFDeriv_zero]

lemma cNorm_zero_eq (f : E → F) : cNorm 0 f = derivSup 0 f := by
  simp [cNorm]

lemma cNorm_zero_le {f : E → F} {M : ℝ} (h : ∀ x : E, ‖f x‖ ≤ M) :
    cNorm 0 f ≤ M := by
  rw [cNorm_zero_eq]
  exact derivSup_le fun x ↦ by simpa only [norm_iteratedFDeriv_zero] using h x

@[simp]
lemma derivSup_zero_fun (j : ℕ) : derivSup j (0 : E → F) = 0 := by
  refine le_antisymm (derivSup_le fun x ↦ ?_) (derivSup_nonneg j 0)
  simp

@[simp]
lemma cNorm_zero_fun (k : ℕ) : cNorm k (0 : E → F) = 0 := by
  simp [cNorm, derivSup_zero_fun]

lemma derivSup_const (j : ℕ) (c : F) :
    derivSup j (fun _ : E ↦ c) = if j = 0 then ‖c‖ else 0 := by
  split_ifs with hj
  · subst hj
    simp only [derivSup_zero_eq, ciSup_const]
  · refine le_antisymm (derivSup_le fun x ↦ ?_) (derivSup_nonneg j _)
    rw [iteratedFDeriv_const_of_ne hj]; simp

lemma cNorm_const (k : ℕ) (c : F) : cNorm k (fun _ : E ↦ c) = ‖c‖ := by
  rw [cNorm, Finset.sum_eq_single 0]
  · simp [derivSup_const]
  · intro j _ hj; simp [derivSup_const, hj]
  · intro h0; exact (h0 (Finset.mem_range.2 (Nat.succ_pos k))).elim

lemma isSmoothBounded_const (c : F) : IsSmoothBounded (fun _ : E ↦ c) := by
  refine ⟨contDiff_const, fun j ↦ ⟨‖c‖, ?_⟩⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  by_cases hj : j = 0
  · subst hj; simp
  · rw [iteratedFDeriv_const_of_ne hj]; simp [norm_nonneg c]

lemma isSmoothBounded_zero : IsSmoothBounded (0 : E → F) :=
  isSmoothBounded_const 0

@[simp]
lemma derivSup_neg (j : ℕ) (f : E → F) : derivSup j (-f) = derivSup j f := by
  simp only [derivSup, iteratedFDeriv_neg_apply, norm_neg]

@[simp]
lemma cNorm_neg (k : ℕ) (f : E → F) : cNorm k (-f) = cNorm k f := by
  simp only [cNorm, derivSup_neg]

lemma IsSmoothBounded.neg {f : E → F} (hf : IsSmoothBounded f) : IsSmoothBounded (-f) := by
  refine ⟨hf.1.neg, fun j ↦ ?_⟩
  simpa only [iteratedFDeriv_neg_apply, norm_neg] using hf.2 j

lemma derivSup_add_le (j : ℕ) {f g : E → F} (hf : IsSmoothBounded f) (hg : IsSmoothBounded g) :
    derivSup j (f + g) ≤ derivSup j f + derivSup j g := by
  refine derivSup_le fun x ↦ ?_
  rw [iteratedFDeriv_add_apply (hf.1.contDiffAt.of_le (by simp))
    (hg.1.contDiffAt.of_le (by simp))]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_iteratedFDeriv_le_derivSup (hf.2 j) x)
      (norm_iteratedFDeriv_le_derivSup (hg.2 j) x))

lemma IsSmoothBounded.add {f g : E → F} (hf : IsSmoothBounded f) (hg : IsSmoothBounded g) :
    IsSmoothBounded (f + g) := by
  refine ⟨hf.1.add hg.1, fun j ↦ ⟨derivSup j f + derivSup j g, ?_⟩⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [iteratedFDeriv_add_apply (hf.1.contDiffAt.of_le (by simp))
    (hg.1.contDiffAt.of_le (by simp))]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_iteratedFDeriv_le_derivSup (hf.2 j) x)
      (norm_iteratedFDeriv_le_derivSup (hg.2 j) x))

lemma cNorm_add_le (k : ℕ) {f g : E → F} (hf : IsSmoothBounded f) (hg : IsSmoothBounded g) :
    cNorm k (f + g) ≤ cNorm k f + cNorm k g := by
  rw [cNorm, cNorm, cNorm, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ derivSup_add_le j hf hg

lemma IsSmoothBounded.sub {f g : E → F} (hf : IsSmoothBounded f) (hg : IsSmoothBounded g) :
    IsSmoothBounded (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma cNorm_sub_le (k : ℕ) {f g : E → F} (hf : IsSmoothBounded f) (hg : IsSmoothBounded g) :
    cNorm k (f - g) ≤ cNorm k f + cNorm k g := by
  rw [sub_eq_add_neg]
  simpa only [cNorm_neg] using cNorm_add_le k hf hg.neg

lemma derivSup_const_smul_le (j : ℕ) (c : ℝ) {f : E → F} (hf : IsSmoothBounded f) :
    derivSup j (c • f) ≤ |c| * derivSup j f := by
  refine derivSup_le fun x ↦ ?_
  rw [iteratedFDeriv_const_smul_apply (hf.1.contDiffAt.of_le (by simp)), norm_smul,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_le_derivSup (hf.2 j) x) (abs_nonneg c)

lemma IsSmoothBounded.const_smul {f : E → F} (hf : IsSmoothBounded f) (c : ℝ) :
    IsSmoothBounded (c • f) := by
  refine ⟨hf.1.const_smul c, fun j ↦ ⟨|c| * derivSup j f, ?_⟩⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [iteratedFDeriv_const_smul_apply (hf.1.contDiffAt.of_le (by simp)), norm_smul,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_le_derivSup (hf.2 j) x) (abs_nonneg c)

lemma cNorm_const_smul_le (k : ℕ) (c : ℝ) {f : E → F} (hf : IsSmoothBounded f) :
    cNorm k (c • f) ≤ |c| * cNorm k f := by
  rw [cNorm, cNorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ derivSup_const_smul_le j c hf

lemma IsSmoothBounded.comp_clm_left (L : F →L[ℝ] G) {f : E → F} (hf : IsSmoothBounded f) :
    IsSmoothBounded (L ∘ f) := by
  refine ⟨L.contDiff.comp hf.1, fun j ↦ ⟨‖L‖ * derivSup j f, ?_⟩⟩
  rintro _ ⟨x, rfl⟩
  exact (L.norm_iteratedFDeriv_comp_left (hf.1.contDiffAt.of_le (by simp)) le_rfl).trans
    (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_le_derivSup (hf.2 j) x) (norm_nonneg L))

lemma derivSup_comp_clm_left_le (j : ℕ) (L : F →L[ℝ] G) {f : E → F} (hf : IsSmoothBounded f) :
    derivSup j (L ∘ f) ≤ ‖L‖ * derivSup j f :=
  derivSup_le fun x ↦
    (L.norm_iteratedFDeriv_comp_left (hf.1.contDiffAt.of_le (by simp)) le_rfl).trans
      (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_le_derivSup (hf.2 j) x) (norm_nonneg L))

lemma cNorm_comp_clm_left_le (k : ℕ) (L : F →L[ℝ] G) {f : E → F} (hf : IsSmoothBounded f) :
    cNorm k (L ∘ f) ≤ ‖L‖ * cNorm k f := by
  rw [cNorm, cNorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ derivSup_comp_clm_left_le j L hf

lemma derivSup_fderiv (j : ℕ) (f : E → F) :
    derivSup j (fderiv ℝ f) = derivSup (j + 1) f := by
  simp only [derivSup, norm_iteratedFDeriv_fderiv]

lemma IsSmoothBounded.fderiv_self {f : E → F} (hf : IsSmoothBounded f) :
    IsSmoothBounded (fderiv ℝ f) := by
  refine ⟨hf.1.fderiv_right (by simp), fun j ↦ ?_⟩
  simpa only [norm_iteratedFDeriv_fderiv] using hf.2 (j + 1)

lemma cNorm_fderiv_le (k : ℕ) (f : E → F) :
    cNorm k (fderiv ℝ f) ≤ cNorm (k + 1) f := by
  have hsum : ∑ j ∈ Finset.range (k + 1), derivSup j (fderiv ℝ f) =
      ∑ j ∈ Finset.range (k + 1), derivSup (j + 1) f :=
    Finset.sum_congr rfl fun j _ ↦ derivSup_fderiv j f
  rw [cNorm, cNorm, Finset.sum_range_succ' (fun j ↦ derivSup j f), hsum]
  linarith [derivSup_nonneg 0 f]

lemma IsSmoothBounded.lineDeriv {f : E → F} (hf : IsSmoothBounded f) (v : E) :
    IsSmoothBounded (fun x ↦ fderiv ℝ f x v) :=
  hf.fderiv_self.comp_clm_left (ContinuousLinearMap.apply ℝ F v)

lemma cNorm_lineDeriv_le (k : ℕ) {f : E → F} (hf : IsSmoothBounded f) (v : E) :
    cNorm k (fun x ↦ fderiv ℝ f x v) ≤ ‖v‖ * cNorm (k + 1) f := by
  have h1 := cNorm_comp_clm_left_le k (ContinuousLinearMap.apply ℝ F v) hf.fderiv_self
  have hnorm : ‖ContinuousLinearMap.apply ℝ F v‖ ≤ ‖v‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun L ↦ by
      simpa only [ContinuousLinearMap.apply_apply, mul_comm] using L.le_opNorm v
  exact h1.trans <| (mul_le_mul_of_nonneg_right hnorm (cNorm_nonneg k _)).trans
    (mul_le_mul_of_nonneg_left (cNorm_fderiv_le k f) (norm_nonneg v))

lemma IsSmoothBounded.prodMk {f : E → F} {g : E → G}
    (hf : IsSmoothBounded f) (hg : IsSmoothBounded g) :
    IsSmoothBounded (fun x ↦ (f x, g x)) := by
  have h1 := hf.comp_clm_left (ContinuousLinearMap.inl ℝ F G)
  have h2 := hg.comp_clm_left (ContinuousLinearMap.inr ℝ F G)
  have heq : (fun x ↦ (f x, g x)) =
      (ContinuousLinearMap.inl ℝ F G ∘ f) + (ContinuousLinearMap.inr ℝ F G ∘ g) := by
    ext x <;> simp
  rw [heq]
  exact h1.add h2

lemma cNorm_prodMk_le (k : ℕ) {f : E → F} {g : E → G}
    (hf : IsSmoothBounded f) (hg : IsSmoothBounded g) :
    cNorm k (fun x ↦ (f x, g x)) ≤ cNorm k f + cNorm k g := by
  have h1 := hf.comp_clm_left (ContinuousLinearMap.inl ℝ F G)
  have h2 := hg.comp_clm_left (ContinuousLinearMap.inr ℝ F G)
  have heq : (fun x ↦ (f x, g x)) =
      (ContinuousLinearMap.inl ℝ F G ∘ f) + (ContinuousLinearMap.inr ℝ F G ∘ g) := by
    ext x <;> simp
  rw [heq]
  have hadd := cNorm_add_le k h1 h2
  have hinl : ‖ContinuousLinearMap.inl ℝ F G‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  have hinr : ‖ContinuousLinearMap.inr ℝ F G‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  have hl := (cNorm_comp_clm_left_le k (ContinuousLinearMap.inl ℝ F G) hf).trans
    (mul_le_of_le_one_left (cNorm_nonneg k f) hinl)
  have hr := (cNorm_comp_clm_left_le k (ContinuousLinearMap.inr ℝ F G) hg).trans
    (mul_le_of_le_one_left (cNorm_nonneg k g) hinr)
  linarith

lemma cNorm_fst_le (k : ℕ) {f : E → F × G} (hf : IsSmoothBounded f) :
    cNorm k (fun x ↦ (f x).1) ≤ cNorm k f := by
  have hfst : ‖ContinuousLinearMap.fst ℝ F G‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simpa only [one_mul, ContinuousLinearMap.coe_fst'] using norm_fst_le x
  exact (cNorm_comp_clm_left_le k (ContinuousLinearMap.fst ℝ F G) hf).trans
    (mul_le_of_le_one_left (cNorm_nonneg k f) hfst)

lemma cNorm_snd_le (k : ℕ) {f : E → F × G} (hf : IsSmoothBounded f) :
    cNorm k (fun x ↦ (f x).2) ≤ cNorm k f := by
  have hsnd : ‖ContinuousLinearMap.snd ℝ F G‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simpa only [one_mul, ContinuousLinearMap.coe_snd'] using norm_snd_le x
  exact (cNorm_comp_clm_left_le k (ContinuousLinearMap.snd ℝ F G) hf).trans
    (mul_le_of_le_one_left (cNorm_nonneg k f) hsnd)

lemma IsSmoothBounded.sum {α : Type*} (s : Finset α) {f : α → E → F}
    (hf : ∀ a ∈ s, IsSmoothBounded (f a)) :
    IsSmoothBounded (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSmoothBounded_const (0 : F)
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ b ∈ insert a s, f b x) = f a + (fun x ↦ ∑ b ∈ s, f b x) := by
      ext x; simp [Finset.sum_insert ha]
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

lemma cNorm_sum_le {α : Type*} (s : Finset α) (k : ℕ) {f : α → E → F}
    (hf : ∀ a ∈ s, IsSmoothBounded (f a)) :
    cNorm k (fun x ↦ ∑ a ∈ s, f a x) ≤ ∑ a ∈ s, cNorm k (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cNorm_const]
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ b ∈ insert a s, f b x) = f a + (fun x ↦ ∑ b ∈ s, f b x) := by
      ext x; simp [Finset.sum_insert ha]
    rw [hfun, Finset.sum_insert ha]
    exact (cNorm_add_le k (hf a (Finset.mem_insert_self a s))
      (IsSmoothBounded.sum s fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))).trans
      (add_le_add le_rfl (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)))

end CNorm

/-! ### Multistep Landau--Kolmogorov interpolation -/

section LandauKolmogorov

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- One-step multiplicative Landau--Kolmogorov inequality: if `f` is `C^(k+2)` with `‖D^k f‖ ≤ M₀`
and `‖D^(k+2) f‖ ≤ M₂`, then `‖D^(k+1) f x‖² ≤ 9 * M₀ * M₂`. -/
theorem landau_kolmogorov_one_step {f : E → F} {k : ℕ} (hf : ContDiff ℝ (k + 2) f)
    {M₀ M₂ : ℝ} (hM₀ : ∀ y, ‖iteratedFDeriv ℝ k f y‖ ≤ M₀)
    (hM₂ : ∀ y, ‖iteratedFDeriv ℝ (k + 2) f y‖ ≤ M₂) (x : E) :
    ‖iteratedFDeriv ℝ (k + 1) f x‖ ^ 2 ≤ 9 * M₀ * M₂ := by
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ x)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ x)
  rcases hM₀_nn.eq_or_lt with rfl | h0pos
  · have hzero : ‖iteratedFDeriv ℝ (k + 1) f x‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖iteratedFDeriv ℝ (k + 1) f x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      set ε : ℝ := ‖iteratedFDeriv ℝ (k + 1) f x‖ / (2 * (M₂ + 1))
      have hε : 0 < ε := by positivity
      have hb := hf.norm_iteratedFDeriv_succ_le_of_norm_iteratedFDeriv_le hM₀ hM₂ hε x
      simp only [mul_zero, zero_div, zero_add] at hb
      have hlt : M₂ * ε < ‖iteratedFDeriv ℝ (k + 1) f x‖ := by
        rw [show M₂ * ε = (M₂ / (2 * (M₂ + 1))) * ‖iteratedFDeriv ℝ (k + 1) f x‖ by
          simp only [ε]; ring]
        have hfrac : M₂ / (2 * (M₂ + 1)) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        nlinarith
      linarith
    simp [hzero]
  · rcases hM₂_nn.eq_or_lt with rfl | h2pos
    · have hzero : ‖iteratedFDeriv ℝ (k + 1) f x‖ = 0 := by
        by_contra hne
        have hpos : 0 < ‖iteratedFDeriv ℝ (k + 1) f x‖ :=
          lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        set ε : ℝ := 4 * M₀ / ‖iteratedFDeriv ℝ (k + 1) f x‖
        have hε : 0 < ε := by positivity
        have hb := hf.norm_iteratedFDeriv_succ_le_of_norm_iteratedFDeriv_le hM₀ hM₂ hε x
        simp only [zero_mul, add_zero] at hb
        have heq : 2 * M₀ / ε = ‖iteratedFDeriv ℝ (k + 1) f x‖ / 2 := by
          simp only [ε]; field_simp; ring
        linarith
      simp [hzero]
    · set ε : ℝ := Real.sqrt (M₀ / M₂)
      have hε : 0 < ε := Real.sqrt_pos.2 (div_pos h0pos h2pos)
      have hb := hf.norm_iteratedFDeriv_succ_le_of_norm_iteratedFDeriv_le hM₀ hM₂ hε x
      have hsq : (2 * M₀ / ε + M₂ * ε) ^ 2 = 9 * M₀ * M₂ := by
        have hε2 : ε ^ 2 = M₀ / M₂ := Real.sq_sqrt (div_nonneg h0pos.le h2pos.le)
        have hεM : M₂ * ε ^ 2 = M₀ := by rw [hε2]; exact mul_div_cancel₀ M₀ h2pos.ne'
        field_simp [hε.ne']
        nlinarith [hεM]
      calc ‖iteratedFDeriv ℝ (k + 1) f x‖ ^ 2
          ≤ (2 * M₀ / ε + M₂ * ε) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hb 2
        _ = 9 * M₀ * M₂ := hsq

private lemma log_convex_step {N : ℕ} {c : ℕ → ℝ} (hc0 : ∀ k ≤ N, 0 ≤ c k)
    (hc : ∀ k, k + 2 ≤ N → c (k + 1) ^ 2 ≤ c k * c (k + 2)) {k m : ℕ}
    (hkm : k ≤ m) (hm : m + 1 ≤ N) :
    c (k + 1) * c m ≤ c k * c (m + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => simp [mul_comm]
  | succ d ih =>
    have h1 : c (k + 1) * c (k + d) ≤ c k * c (k + d + 1) := ih (by omega) (by omega)
    have h2 : c (k + d + 1) ^ 2 ≤ c (k + d) * c (k + d + 2) := by
      simpa only [Nat.add_assoc] using hc (k + d) (by omega)
    have hrhs_nn : 0 ≤ c k * c (k + (d + 1) + 1) :=
      mul_nonneg (hc0 k (by omega)) (hc0 (k + (d + 1) + 1) (by omega))
    rcases (hc0 (k + d) (by omega)).eq_or_lt with h0 | hpos1
    · have hz : c (k + d + 1) = 0 := by
        rw [← h0, zero_mul] at h2
        exact sq_eq_zero_iff.1 (le_antisymm h2 (sq_nonneg _))
      have heq : k + (d + 1) = k + d + 1 := by omega
      rw [heq, hz, mul_zero]; exact hrhs_nn
    · rcases (hc0 (k + d + 1) (by omega)).eq_or_lt with h0 | hpos2
      · have heq : k + (d + 1) = k + d + 1 := by omega
        rw [heq, ← h0, mul_zero]; exact hrhs_nn
      · have hprod : c (k + 1) * c (k + d + 1) * (c (k + d) * c (k + d + 1)) ≤
            c k * c (k + d + 2) * (c (k + d) * c (k + d + 1)) := by
          calc c (k + 1) * c (k + d + 1) * (c (k + d) * c (k + d + 1))
              = (c (k + 1) * c (k + d)) * c (k + d + 1) ^ 2 := by ring
            _ ≤ (c k * c (k + d + 1)) * (c (k + d) * c (k + d + 2)) :=
                mul_le_mul h1 h2 (sq_nonneg _)
                  (mul_nonneg (hc0 k (by omega)) (hc0 (k + d + 1) (by omega)))
            _ = c k * c (k + d + 2) * (c (k + d) * c (k + d + 1)) := by ring
        have hres := le_of_mul_le_mul_right hprod (mul_pos hpos1 hpos2)
        simpa only [Nat.add_assoc] using hres

private lemma log_convex_prefix {N : ℕ} {c : ℕ → ℝ} (hc0 : ∀ k ≤ N, 0 ≤ c k)
    (hc : ∀ k, k + 2 ≤ N → c (k + 1) ^ 2 ≤ c k * c (k + 2)) {u r : ℕ} (hur : u + r + 1 ≤ N) :
    c (u + r) ^ (r + 1) ≤ c u * c (u + r + 1) ^ r := by
  have haux : ∀ m ≤ r, c (u + m) * c (u + r) ^ m ≤ c u * c (u + r + 1) ^ m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hstep : c (u + m + 1) * c (u + r) ≤ c (u + m) * c (u + r + 1) :=
        log_convex_step hc0 hc (by omega) (by omega)
      rw [← Nat.add_assoc]
      calc c (u + m + 1) * c (u + r) ^ (m + 1)
          = (c (u + m + 1) * c (u + r)) * c (u + r) ^ m := by ring
        _ ≤ (c (u + m) * c (u + r + 1)) * c (u + r) ^ m :=
            mul_le_mul_of_nonneg_right hstep (pow_nonneg (hc0 (u + r) (by omega)) m)
        _ = (c (u + m) * c (u + r) ^ m) * c (u + r + 1) := by ring
        _ ≤ (c u * c (u + r + 1) ^ m) * c (u + r + 1) :=
            mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hm)) (hc0 (u + r + 1) (by omega))
        _ = c u * c (u + r + 1) ^ (m + 1) := by ring
  simpa only [pow_succ'] using haux r le_rfl

private lemma log_convex_interp {N : ℕ} {c : ℕ → ℝ} (hc0 : ∀ k ≤ N, 0 ≤ c k)
    (hc : ∀ k, k + 2 ≤ N → c (k + 1) ^ 2 ≤ c k * c (k + 2)) {a p q : ℕ} (hapq : a + p + q ≤ N) :
    c (a + p) ^ (p + q) ≤ c a ^ q * c (a + p + q) ^ p := by
  induction q with
  | zero => simp
  | succ q ih =>
    rcases Nat.eq_zero_or_pos (p + q) with hpq | hpq
    · have hp : p = 0 := by omega
      have hq : q = 0 := by omega
      subst hp hq; simp
    · have hpref := log_convex_prefix hc0 hc (u := a) (r := p + q) (by omega)
      have hpow : (c (a + p) ^ (p + q + 1)) ^ (p + q) ≤
          (c a ^ (q + 1) * c (a + p + (q + 1)) ^ p) ^ (p + q) := by
        calc (c (a + p) ^ (p + q + 1)) ^ (p + q)
            = (c (a + p) ^ (p + q)) ^ (p + q + 1) := by ring
          _ ≤ (c a ^ q * c (a + p + q) ^ p) ^ (p + q + 1) :=
              pow_le_pow_left₀ (pow_nonneg (hc0 (a + p) (by omega)) _) (ih (by omega)) _
          _ = c a ^ (q * (p + q + 1)) * (c (a + (p + q)) ^ (p + q + 1)) ^ p := by
              rw [Nat.add_assoc]; ring
          _ ≤ c a ^ (q * (p + q + 1)) * (c a * c (a + (p + q) + 1) ^ (p + q)) ^ p :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (pow_nonneg (hc0 (a + (p + q)) (by omega)) _) hpref p)
                (pow_nonneg (hc0 a (by omega)) _)
          _ = (c a ^ (q + 1) * c (a + p + (q + 1)) ^ p) ^ (p + q) := by
              rw [show a + (p + q) + 1 = a + p + (q + 1) by omega]; ring
      exact le_of_pow_le_pow_left₀ hpq.ne'
        (mul_nonneg (pow_nonneg (hc0 a (by omega)) _)
          (pow_nonneg (hc0 (a + p + (q + 1)) (by omega)) _)) hpow

/-- Multistep multiplicative Landau--Kolmogorov inequality on `[a, b]`: for any `C^∞` function `f`
whose derivatives of orders `a, ..., b` are globally bounded,
`(derivSup j f)^(b - a)` is bounded by
`3^((j - a)(b - j)(b - a)) * (derivSup a f)^(b - j) * (derivSup b f)^(j - a)`. -/
theorem landau_kolmogorov_multistep {f : E → F} {a j b : ℕ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hbdd : ∀ k, a ≤ k → k ≤ b → BddAbove (Set.range fun x : E ↦ ‖iteratedFDeriv ℝ k f x‖))
    (haj : a ≤ j) (hjb : j ≤ b) :
    derivSup j f ^ (b - a) ≤
      (3 : ℝ) ^ ((j - a) * (b - j) * (b - a)) *
        derivSup a f ^ (b - j) * derivSup b f ^ (j - a) := by
  let c : ℕ → ℝ := fun k ↦ derivSup (a + k) f * (3 : ℝ) ^ (k ^ 2)
  have hc0 : ∀ k ≤ b - a, 0 ≤ c k := fun k _ ↦
    mul_nonneg (derivSup_nonneg _ f) (by positivity)
  have hc : ∀ k, k + 2 ≤ b - a → c (k + 1) ^ 2 ≤ c k * c (k + 2) := by
    intro k hk
    dsimp only [c]
    have hlk : derivSup (a + k + 1) f ^ 2 ≤
        9 * derivSup (a + k) f * derivSup (a + k + 2) f := by
      have hsup : derivSup (a + k + 1) f ≤
          Real.sqrt (9 * derivSup (a + k) f * derivSup (a + k + 2) f) := by
        refine derivSup_le fun x ↦ ?_
        rw [← Real.sqrt_sq (norm_nonneg _)]
        refine Real.sqrt_le_sqrt ?_
        exact landau_kolmogorov_one_step (hf.of_le (by simp))
          (norm_iteratedFDeriv_le_derivSup (hbdd (a + k) (by omega) (by omega)))
          (norm_iteratedFDeriv_le_derivSup (hbdd (a + k + 2) (by omega) (by omega))) x
      calc derivSup (a + k + 1) f ^ 2
          ≤ Real.sqrt (9 * derivSup (a + k) f * derivSup (a + k + 2) f) ^ 2 :=
            pow_le_pow_left₀ (derivSup_nonneg _ f) hsup 2
        _ = 9 * derivSup (a + k) f * derivSup (a + k + 2) f :=
            Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) (derivSup_nonneg _ f))
              (derivSup_nonneg _ f))
    have hpow3 : (9 : ℝ) * (3 : ℝ) ^ (2 * (k + 1) ^ 2) =
        (3 : ℝ) ^ (k ^ 2) * (3 : ℝ) ^ ((k + 2) ^ 2) := by
      rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, ← pow_add, ← pow_add]
      congr 1; ring
    have ha1 : a + (k + 1) = a + k + 1 := by omega
    have ha2 : a + (k + 2) = a + k + 2 := by omega
    rw [ha1, ha2]
    calc (derivSup (a + k + 1) f * 3 ^ (k + 1) ^ 2) ^ 2
        = derivSup (a + k + 1) f ^ 2 * 3 ^ (2 * (k + 1) ^ 2) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ (9 * derivSup (a + k) f * derivSup (a + k + 2) f) * 3 ^ (2 * (k + 1) ^ 2) :=
          mul_le_mul_of_nonneg_right hlk (by positivity)
      _ = derivSup (a + k) f * derivSup (a + k + 2) f * (9 * 3 ^ (2 * (k + 1) ^ 2)) := by ring
      _ = derivSup (a + k) f * derivSup (a + k + 2) f * (3 ^ k ^ 2 * 3 ^ (k + 2) ^ 2) := by
          rw [hpow3]
      _ = derivSup (a + k) f * 3 ^ k ^ 2 * (derivSup (a + k + 2) f * 3 ^ (k + 2) ^ 2) := by ring
  set p := j - a
  set q := b - j
  have hinterp := log_convex_interp (N := b - a) hc0 hc (a := 0) (p := p) (q := q) (by omega)
  have hap : a + p = j := by omega
  have hab : a + (b - a) = b := by omega
  have hpq : p + q = b - a := by omega
  simp only [c, zero_add, add_zero, hpq, zero_pow two_ne_zero, pow_zero, mul_one,
    mul_pow, ← pow_mul] at hinterp
  rw [hap, hab] at hinterp
  have hexp : p ^ 2 * (b - a) + p * q * (b - a) = (p + q) ^ 2 * p := by
    have : b - a = p + q := hpq.symm
    rw [this]; ring
  have hpos3 : (0 : ℝ) < (3 : ℝ) ^ (p ^ 2 * (b - a)) := by positivity
  refine le_of_mul_le_mul_right ?_ hpos3
  calc derivSup j f ^ (b - a) * 3 ^ (p ^ 2 * (b - a))
      ≤ derivSup a f ^ q * (derivSup b f ^ p * 3 ^ ((b - a) ^ 2 * p)) := hinterp
    _ = 3 ^ (p * q * (b - a)) * derivSup a f ^ q * derivSup b f ^ p *
          3 ^ (p ^ 2 * (b - a)) := by
        rw [show (3 : ℝ) ^ (p * q * (b - a)) * derivSup a f ^ q * derivSup b f ^ p *
              3 ^ (p ^ 2 * (b - a)) =
            derivSup a f ^ q * (derivSup b f ^ p *
              (3 ^ (p ^ 2 * (b - a)) * 3 ^ (p * q * (b - a)))) by ring,
          ← pow_add, hexp, hpq]

end LandauKolmogorov

/-! ### Tame bilinear product, composition, and inverse estimates -/

section TameEstimates

variable {D E F G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Smooth-boundedness is preserved by continuous bilinear maps. -/
theorem IsSmoothBounded.bilinear (B : E →L[ℝ] F →L[ℝ] G) {f : D → E} {g : D → F}
    (hf : IsSmoothBounded f) (hg : IsSmoothBounded g) :
    IsSmoothBounded (fun x ↦ B (f x) (g x)) := by
  refine ⟨B.isBoundedBilinearMap.contDiff.comp (hf.1.prodMk hg.1), fun n ↦ ?_⟩
  refine ⟨‖B‖ * ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * derivSup i f * derivSup (n - i) g, ?_⟩
  rintro _ ⟨x, rfl⟩
  refine (B.norm_iteratedFDeriv_le_of_bilinear hf.1 hg.1 x (n := n) (by simp)).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (norm_nonneg B)
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_le_derivSup (hf.2 i) x) (Nat.cast_nonneg _))
    (norm_iteratedFDeriv_le_derivSup (hg.2 (n - i)) x) (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (derivSup_nonneg i f))

private lemma derivSup_mul_interp_le {f : D → E} {g : D → F}
    (hf : IsSmoothBounded f) (hg : IsSmoothBounded g) {i n : ℕ} (hi : i ≤ n) :
    derivSup i f * derivSup (n - i) g ≤
      (9 : ℝ) ^ (n ^ 2) * (derivSup 0 f * derivSup n g + derivSup n f * derivSup 0 g) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hi0 : i = 0 := by omega
    subst hi0; simp only [Nat.sub_zero, zero_pow two_ne_zero, pow_zero, one_mul]
    linarith [mul_nonneg (derivSup_nonneg 0 f) (derivSup_nonneg 0 g)]
  · have h1 := landau_kolmogorov_multistep hf.1 (fun k _ _ ↦ hf.2 k) (Nat.zero_le i) hi
    have h2 := landau_kolmogorov_multistep hg.1 (fun k _ _ ↦ hg.2 k) (Nat.zero_le (n - i))
      (Nat.sub_le n i)
    simp only [Nat.sub_zero, Nat.sub_sub_self hi] at h1 h2
    set X : ℝ := max (derivSup 0 f * derivSup n g) (derivSup n f * derivSup 0 g)
    have hX0 : 0 ≤ X := le_trans (mul_nonneg (derivSup_nonneg 0 f) (derivSup_nonneg n g))
      (le_max_left _ _)
    have hrhs1_nn : 0 ≤ (3 : ℝ) ^ (i * (n - i) * n) * derivSup 0 f ^ (n - i) *
        derivSup n f ^ i :=
      mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (derivSup_nonneg 0 f) _))
        (pow_nonneg (derivSup_nonneg n f) _)
    have hpow : (derivSup i f * derivSup (n - i) g) ^ n ≤ ((9 : ℝ) ^ (i * (n - i)) * X) ^ n := by
      have h9 : (3 : ℝ) ^ (i * (n - i) * n) * (3 : ℝ) ^ ((n - i) * i * n) =
          ((9 : ℝ) ^ (i * (n - i))) ^ n := by
        rw [← pow_add, show i * (n - i) * n + (n - i) * i * n = 2 * (i * (n - i) * n) by ring,
          pow_mul, show (3 : ℝ) ^ 2 = 9 by norm_num, ← pow_mul]
      calc (derivSup i f * derivSup (n - i) g) ^ n
          = derivSup i f ^ n * derivSup (n - i) g ^ n := mul_pow _ _ n
        _ ≤ ((3 : ℝ) ^ (i * (n - i) * n) * derivSup 0 f ^ (n - i) * derivSup n f ^ i) *
            ((3 : ℝ) ^ ((n - i) * i * n) * derivSup 0 g ^ i * derivSup n g ^ (n - i)) :=
            mul_le_mul h1 h2 (pow_nonneg (derivSup_nonneg _ g) n) hrhs1_nn
        _ = ((3 : ℝ) ^ (i * (n - i) * n) * (3 : ℝ) ^ ((n - i) * i * n)) *
            ((derivSup 0 f * derivSup n g) ^ (n - i) * (derivSup n f * derivSup 0 g) ^ i) := by
            rw [mul_pow, mul_pow]; ring
        _ = ((9 : ℝ) ^ (i * (n - i))) ^ n *
            ((derivSup 0 f * derivSup n g) ^ (n - i) * (derivSup n f * derivSup 0 g) ^ i) := by
            rw [h9]
        _ ≤ ((9 : ℝ) ^ (i * (n - i))) ^ n * (X ^ (n - i) * X ^ i) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul
              (pow_le_pow_left₀ (mul_nonneg (derivSup_nonneg 0 f) (derivSup_nonneg n g))
                (le_max_left _ _) _)
              (pow_le_pow_left₀ (mul_nonneg (derivSup_nonneg n f) (derivSup_nonneg 0 g))
                (le_max_right _ _) _)
              (pow_nonneg (mul_nonneg (derivSup_nonneg n f) (derivSup_nonneg 0 g)) _)
              (pow_nonneg hX0 _)) (by positivity)
        _ = ((9 : ℝ) ^ (i * (n - i)) * X) ^ n := by
            rw [← pow_add, Nat.sub_add_cancel hi, mul_pow]
    have hle := le_of_pow_le_pow_left₀ hn.ne' (mul_nonneg (by positivity) hX0) hpow
    have hXsum : X ≤ derivSup 0 f * derivSup n g + derivSup n f * derivSup 0 g :=
      max_le (le_add_of_nonneg_right (mul_nonneg (derivSup_nonneg n f) (derivSup_nonneg 0 g)))
        (le_add_of_nonneg_left (mul_nonneg (derivSup_nonneg 0 f) (derivSup_nonneg n g)))
    have h9le : (9 : ℝ) ^ (i * (n - i)) ≤ (9 : ℝ) ^ (n ^ 2) :=
      pow_le_pow_right₀ (by norm_num) (by
        calc i * (n - i) ≤ n * n := Nat.mul_le_mul hi (Nat.sub_le n i)
          _ = n ^ 2 := (sq n).symm)
    exact hle.trans (mul_le_mul h9le hXsum hX0 (by positivity))

/-- **Moser tame bilinear product estimate**: for any continuous bilinear map `B` and smooth
bounded maps `f, g`, `cNorm k (fun x ↦ B (f x) (g x))` is bounded by
`(k + 1) * 2^k * 9^(k^2) * ‖B‖ * (cNorm 0 f * cNorm k g + cNorm k f * cNorm 0 g)`. -/
theorem tame_bilinear_cNorm (B : E →L[ℝ] F →L[ℝ] G) (k : ℕ) {f : D → E} {g : D → F}
    (hf : IsSmoothBounded f) (hg : IsSmoothBounded g) :
    cNorm k (fun x ↦ B (f x) (g x)) ≤
      ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k * (9 : ℝ) ^ (k ^ 2) * ‖B‖ *
        (cNorm 0 f * cNorm k g + cNorm k f * cNorm 0 g) := by
  have hterm : ∀ n ≤ k, derivSup n (fun x ↦ B (f x) (g x)) ≤
      (2 : ℝ) ^ k * (9 : ℝ) ^ (k ^ 2) * ‖B‖ *
        (cNorm 0 f * cNorm k g + cNorm k f * cNorm 0 g) := by
    intro n hn
    refine derivSup_le fun x ↦ ?_
    have hbil := B.norm_iteratedFDeriv_le_of_bilinear hf.1 hg.1 x (n := n) (by simp)
    have hsum_le : ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ ≤
        (2 : ℝ) ^ n * ((9 : ℝ) ^ (n ^ 2) * (cNorm 0 f * cNorm k g + cNorm k f * cNorm 0 g)) := by
      calc ∑ i ∈ Finset.range (n + 1),
            (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖
          ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
              ((9 : ℝ) ^ (n ^ 2) * (cNorm 0 f * cNorm k g + cNorm k f * cNorm 0 g)) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have hpt : ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ ≤
                derivSup i f * derivSup (n - i) g :=
              mul_le_mul (norm_iteratedFDeriv_le_derivSup (hf.2 i) x)
                (norm_iteratedFDeriv_le_derivSup (hg.2 (n - i)) x) (norm_nonneg _)
                (derivSup_nonneg i f)
            refine hpt.trans ((derivSup_mul_interp_le hf hg hin).trans ?_)
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact add_le_add
              (mul_le_mul (by rw [cNorm_zero_eq]) (derivSup_le_cNorm hn g)
                (derivSup_nonneg n g) (cNorm_nonneg 0 f))
              (mul_le_mul (derivSup_le_cNorm hn f) (by rw [cNorm_zero_eq])
                (derivSup_nonneg 0 g) (cNorm_nonneg k f))
        _ = (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) *
              ((9 : ℝ) ^ (n ^ 2) * (cNorm 0 f * cNorm k g + cNorm k f * cNorm 0 g)) := by
            rw [Finset.sum_mul]
        _ = (2 : ℝ) ^ n * ((9 : ℝ) ^ (n ^ 2) *
              (cNorm 0 f * cNorm k g + cNorm k f * cNorm 0 g)) := by
            rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    refine hbil.trans ((mul_le_mul_of_nonneg_left hsum_le (norm_nonneg B)).trans ?_)
    have h2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ one_le_two hn
    have h9 : (9 : ℝ) ^ (n ^ 2) ≤ (9 : ℝ) ^ (k ^ 2) :=
      pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left hn 2)
    have hfg : 0 ≤ cNorm 0 f * cNorm k g + cNorm k f * cNorm 0 g :=
      add_nonneg (mul_nonneg (cNorm_nonneg 0 f) (cNorm_nonneg k g))
        (mul_nonneg (cNorm_nonneg k f) (cNorm_nonneg 0 g))
    calc ‖B‖ * ((2 : ℝ) ^ n * ((9 : ℝ) ^ (n ^ 2) * (cNorm 0 f * cNorm k g + cNorm k f * cNorm 0 g)))
        = (2 : ℝ) ^ n * (9 : ℝ) ^ (n ^ 2) * ‖B‖ *
            (cNorm 0 f * cNorm k g + cNorm k f * cNorm 0 g) := by ring
      _ ≤ (2 : ℝ) ^ k * (9 : ℝ) ^ (k ^ 2) * ‖B‖ *
            (cNorm 0 f * cNorm k g + cNorm k f * cNorm 0 g) := by
          gcongr
  calc cNorm k (fun x ↦ B (f x) (g x))
      = ∑ n ∈ Finset.range (k + 1), derivSup n (fun x ↦ B (f x) (g x)) := rfl
    _ ≤ ∑ _n ∈ Finset.range (k + 1),
          (2 : ℝ) ^ k * (9 : ℝ) ^ (k ^ 2) * ‖B‖ *
            (cNorm 0 f * cNorm k g + cNorm k f * cNorm 0 g) :=
        Finset.sum_le_sum fun n hn ↦ hterm n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
    _ = ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k * (9 : ℝ) ^ (k ^ 2) * ‖B‖ *
          (cNorm 0 f * cNorm k g + cNorm k f * cNorm 0 g) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- **Moser tame composition estimate (single derivative order)**: if `g` is `C^∞` on an open set
`U` containing `range f`, `‖D^j g (f x)‖ ≤ Cg` for `j ≤ n`, `‖D^1 f‖ ≤ B` (`1 ≤ B`), and
`‖D^n f‖ ≤ M` (`1 ≤ M`), then `‖D^n (g ∘ f) x‖ ≤ n! * Cg * (3^(n^2) * B)^n * M`. -/
theorem tame_comp_norm_iteratedFDeriv
    {g : E → F} {f : D → E} {U : Set E}
    (hU : IsOpen U) (hfg : Set.range f ⊆ U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {n : ℕ} (hn : 1 ≤ n)
    {Cg B M : ℝ} (hCg : ∀ j ≤ n, ∀ x : D, ‖iteratedFDeriv ℝ j g (f x)‖ ≤ Cg)
    (hB : 1 ≤ B) (hf1 : ∀ x : D, ‖iteratedFDeriv ℝ 1 f x‖ ≤ B)
    (hM : 1 ≤ M) (hfn : ∀ x : D, ‖iteratedFDeriv ℝ n f x‖ ≤ M)
    (hbdd : ∀ j, 1 ≤ j → j ≤ n → BddAbove (Set.range fun x : D ↦ ‖iteratedFDeriv ℝ j f x‖))
    (x : D) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ (n.factorial : ℝ) * Cg * (3 ^ (n ^ 2) * B) ^ n * M := by
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  set R3 : ℝ := (3 : ℝ) ^ (n ^ 2)
  have hR3_1 : 1 ≤ R3 := one_le_pow₀ (by norm_num)
  set K : ℝ := R3 * B * M ^ ((1 : ℝ) / (n : ℝ))
  have hKpos : 0 < K := by positivity
  have hKn : K ^ n = (R3 * B) ^ n * M := by
    simp only [K, mul_pow]
    congr 1
    rw [← Real.rpow_natCast (M ^ ((1 : ℝ) / (n : ℝ))) n, ← Real.rpow_mul hMpos.le]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [one_div_mul_cancel hn_ne, Real.rpow_one]
  have hD : ∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j f x‖ ≤ K ^ j := by
    intro j hj1 hjn
    rcases eq_or_lt_of_le hn with rfl | hn2
    · have hj_eq : j = 1 := by omega
      subst hj_eq
      rw [pow_one]
      have h3B : B ≤ R3 * B := le_mul_of_one_le_left hBpos.le hR3_1
      have hM1 : 1 ≤ M ^ ((1 : ℝ) / (1 : ℕ)) := by simpa using hM
      calc ‖iteratedFDeriv ℝ 1 f x‖ ≤ B := hf1 x
        _ ≤ R3 * B * 1 := by linarith
        _ ≤ R3 * B * M ^ ((1 : ℝ) / (1 : ℕ)) := by gcongr
    · have hlk := landau_kolmogorov_multistep hf hbdd hj1 hjn
      have h1le : derivSup 1 f ≤ B := derivSup_le hf1
      have hnle : derivSup n f ≤ M := derivSup_le hfn
      have h3le : (3 : ℝ) ^ ((j - 1) * (n - j) * (n - 1)) ≤ R3 ^ (n - 1) := by
        simp only [R3, ← pow_mul]
        refine pow_le_pow_right₀ (by norm_num) ?_
        have hmul : (j - 1) * (n - j) ≤ n ^ 2 := by
          calc (j - 1) * (n - j) ≤ n * n := Nat.mul_le_mul (by omega) (by omega)
            _ = n ^ 2 := (sq n).symm
        exact Nat.mul_le_mul_right (n - 1) hmul
      have hlk' : derivSup j f ^ (n - 1) ≤
          R3 ^ (n - 1) * B ^ (n - j) * M ^ (j - 1) := by
        refine hlk.trans ?_
        have h1 : derivSup 1 f ^ (n - j) ≤ B ^ (n - j) :=
          pow_le_pow_left₀ (derivSup_nonneg 1 f) h1le _
        have h2 : derivSup n f ^ (j - 1) ≤ M ^ (j - 1) :=
          pow_le_pow_left₀ (derivSup_nonneg n f) hnle _
        calc (3 : ℝ) ^ ((j - 1) * (n - j) * (n - 1)) * derivSup 1 f ^ (n - j) *
              derivSup n f ^ (j - 1)
            ≤ R3 ^ (n - 1) * B ^ (n - j) * derivSup n f ^ (j - 1) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul h3le h1 (pow_nonneg (derivSup_nonneg 1 f) _) (by positivity))
                (pow_nonneg (derivSup_nonneg n f) _)
          _ ≤ R3 ^ (n - 1) * B ^ (n - j) * M ^ (j - 1) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
      have hpow_big : derivSup j f ^ (n * (n - 1)) ≤ (K ^ j) ^ (n * (n - 1)) := by
        have hK_exp : (K ^ j) ^ (n * (n - 1)) =
            R3 ^ (j * n * (n - 1)) * B ^ (j * n * (n - 1)) * M ^ (j * (n - 1)) := by
          calc (K ^ j) ^ (n * (n - 1))
              = (K ^ n) ^ (j * (n - 1)) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
            _ = ((R3 * B) ^ n * M) ^ (j * (n - 1)) := by rw [hKn]
            _ = (R3 ^ n * B ^ n) ^ (j * (n - 1)) * M ^ (j * (n - 1)) := by rw [mul_pow, mul_pow]
            _ = R3 ^ (n * (j * (n - 1))) * B ^ (n * (j * (n - 1))) * M ^ (j * (n - 1)) := by
                rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
            _ = R3 ^ (j * n * (n - 1)) * B ^ (j * n * (n - 1)) * M ^ (j * (n - 1)) := by
                rw [show n * (j * (n - 1)) = j * n * (n - 1) by ring]
        have h3_exp : (n - 1) * n ≤ j * n * (n - 1) := by
          have : 1 * (n * (n - 1)) ≤ j * (n * (n - 1)) := Nat.mul_le_mul_right _ hj1
          linarith
        have hB_exp : (n - j) * n ≤ j * n * (n - 1) := by
          have hnj : n - j ≤ j * (n - 1) := by
            have hj_le : j ≤ j * n := Nat.le_mul_of_pos_right j (by omega)
            have h1 : j * (n - 1) + j = j * n := by
              rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel hj_le]
            have h2 : n ≤ j * n := by
              calc n = 1 * n := (one_mul n).symm
                _ ≤ j * n := Nat.mul_le_mul_right n hj1
            omega
          calc (n - j) * n ≤ (j * (n - 1)) * n := Nat.mul_le_mul_right n hnj
            _ = j * n * (n - 1) := by ring
        have hM_exp : (j - 1) * n ≤ j * (n - 1) := by
          have h1 : (j - 1) * n + n = j * n := by
            rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by
              calc n = 1 * n := (one_mul n).symm
                _ ≤ j * n := Nat.mul_le_mul_right n hj1)]
          have h2 : j * (n - 1) + j = j * n := by
            rw [Nat.mul_sub_left_distrib, mul_one,
              Nat.sub_add_cancel (Nat.le_mul_of_pos_right j (by omega))]
          omega
        calc derivSup j f ^ (n * (n - 1))
            = (derivSup j f ^ (n - 1)) ^ n := by rw [← pow_mul, mul_comm]
          _ ≤ (R3 ^ (n - 1) * B ^ (n - j) * M ^ (j - 1)) ^ n :=
              pow_le_pow_left₀ (pow_nonneg (derivSup_nonneg j f) _) hlk' n
          _ = R3 ^ ((n - 1) * n) * B ^ ((n - j) * n) * M ^ ((j - 1) * n) := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
          _ ≤ R3 ^ (j * n * (n - 1)) * B ^ (j * n * (n - 1)) * M ^ (j * (n - 1)) := by
              gcongr
          _ = (K ^ j) ^ (n * (n - 1)) := hK_exp.symm
      have hne : n * (n - 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
      exact (norm_iteratedFDeriv_le_derivSup (hbdd j hj1 hjn) x).trans
        (le_of_pow_le_pow_left₀ hne (pow_nonneg hKpos.le j) hpow_big)
  have hcomp := norm_iteratedFDeriv_comp_le' (t := U) hfg hU.uniqueDiffOn hg hf (by simp) x
    (C := Cg) (D := K)
    (fun j hj ↦ by
      rw [iteratedFDerivWithin_of_isOpen j hU (hfg ⟨x, rfl⟩)]
      exact hCg j hj x) hD
  simpa only [hKn, R3, mul_assoc] using hcomp

/-- Smooth-boundedness and tame $C^k$ estimate for composition `g ∘ f` on an open domain `U`. -/
theorem tame_comp_cNorm
    {g : E → F} {f : D → E} {U : Set E}
    (hU : IsOpen U) (hfg : Set.range f ⊆ U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_bdd : ∀ j, 1 ≤ j → BddAbove (Set.range fun x : D ↦ ‖iteratedFDeriv ℝ j f x‖))
    (k : ℕ) {Cg B : ℝ}
    (hCg0 : 0 ≤ Cg) (hCg : ∀ j ≤ k, ∀ x : D, ‖iteratedFDeriv ℝ j g (f x)‖ ≤ Cg)
    (hB : 1 ≤ B) (hf1 : ∀ x : D, ‖iteratedFDeriv ℝ 1 f x‖ ≤ B) :
    cNorm k (g ∘ f) ≤
      (∑ j ∈ Finset.range (k + 1), (j.factorial : ℝ) * ((3 : ℝ) ^ (j ^ 2) * B) ^ j) *
        Cg * (1 + ∑ j ∈ Finset.Icc 1 k, derivSup j f) := by
  set M : ℝ := 1 + ∑ j ∈ Finset.Icc 1 k, derivSup j f
  have hM1 : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ derivSup_nonneg j f)
  have hterm : ∀ j ≤ k, derivSup j (g ∘ f) ≤
      (j.factorial : ℝ) * ((3 : ℝ) ^ (j ^ 2) * B) ^ j * Cg * M := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · refine derivSup_le fun x ↦ ?_
      have h0 := hCg 0 (Nat.zero_le k) x
      simp only [Nat.factorial_zero, Nat.cast_one, zero_pow two_ne_zero, pow_zero, one_mul]
      calc ‖iteratedFDeriv ℝ 0 (g ∘ f) x‖ = ‖g (f x)‖ := norm_iteratedFDeriv_zero
        _ = ‖iteratedFDeriv ℝ 0 g (f x)‖ := norm_iteratedFDeriv_zero.symm
        _ ≤ Cg := h0
        _ = Cg * 1 := (mul_one Cg).symm
        _ ≤ Cg * M := mul_le_mul_of_nonneg_left hM1 hCg0
    · refine derivSup_le fun x ↦ ?_
      have hfj : ∀ y : D, ‖iteratedFDeriv ℝ j f y‖ ≤ M := fun y ↦ by
        have hle : derivSup j f ≤ ∑ i ∈ Finset.Icc 1 k, derivSup i f :=
          Finset.single_le_sum (fun i _ ↦ derivSup_nonneg i f) (Finset.mem_Icc.2 ⟨hj1, hj⟩)
        exact (norm_iteratedFDeriv_le_derivSup (hf_bdd j hj1) y).trans (by linarith)
      have hb := tame_comp_norm_iteratedFDeriv hU hfg hg hf hj1
        (fun i hi y ↦ hCg i (hi.trans hj) y) hB hf1 hM1 hfj
        (fun i hi _ ↦ hf_bdd i hi) x
      linarith
  calc cNorm k (g ∘ f)
      = ∑ j ∈ Finset.range (k + 1), derivSup j (g ∘ f) := rfl
    _ ≤ ∑ j ∈ Finset.range (k + 1),
          (j.factorial : ℝ) * ((3 : ℝ) ^ (j ^ 2) * B) ^ j * Cg * M :=
        Finset.sum_le_sum fun j hj ↦ hterm j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    _ = (∑ j ∈ Finset.range (k + 1), (j.factorial : ℝ) * ((3 : ℝ) ^ (j ^ 2) * B) ^ j) *
          Cg * M := by
        rw [Finset.sum_mul, Finset.sum_mul]

/-- If `g` is `C^∞` on an open set `U` containing `range f` with bounded derivatives along `f`,
and all derivatives of `f` of order `≥ 1` are globally bounded, then `g ∘ f` is smooth and
bounded in every $C^k$ norm. -/
theorem isSmoothBounded_comp_of_bounds
    {g : E → F} {f : D → E} {U : Set E}
    (hU : IsOpen U) (hfg : Set.range f ⊆ U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_bdd : ∀ j, 1 ≤ j → BddAbove (Set.range fun x : D ↦ ‖iteratedFDeriv ℝ j f x‖))
    (hg_bdd : ∀ j : ℕ, ∃ C, ∀ x : D, ‖iteratedFDeriv ℝ j g (f x)‖ ≤ C) :
    IsSmoothBounded (g ∘ f) := by
  refine ⟨hg.comp_contDiff hf (fun x ↦ hfg ⟨x, rfl⟩), fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨C, hC⟩ := hg_bdd 0
    refine ⟨C, ?_⟩
    rintro _ ⟨x, rfl⟩
    simpa only [norm_iteratedFDeriv_zero, Function.comp_apply] using hC x
  · choose Cfun hCfun using hg_bdd
    set Cg : ℝ := ∑ j ∈ Finset.range (n + 1), |Cfun j|
    set B : ℝ := max 1 (derivSup 1 f)
    set M : ℝ := max 1 (derivSup n f)
    refine ⟨(n.factorial : ℝ) * Cg * (3 ^ (n ^ 2) * B) ^ n * M, ?_⟩
    rintro _ ⟨x, rfl⟩
    refine tame_comp_norm_iteratedFDeriv hU hfg hg hf hn (fun j hj y ↦ ?_)
      (le_max_left _ _) (fun y ↦ (norm_iteratedFDeriv_le_derivSup (hf_bdd 1 le_rfl) y).trans
        (le_max_right _ _))
      (le_max_left _ _) (fun y ↦ (norm_iteratedFDeriv_le_derivSup (hf_bdd n hn) y).trans
        (le_max_right _ _))
      (fun j hj _ ↦ hf_bdd j hj) x
    have hsum : |Cfun j| ≤ Cg :=
      Finset.single_le_sum (f := fun i ↦ |Cfun i|) (fun i _ ↦ abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
    exact (hCfun j y).trans ((le_abs_self _).trans hsum)

/-- Every continuous linear endomorphism within distance `< 1` of the identity is invertible. -/
lemma isInvertible_of_norm_sub_one_lt [CompleteSpace E] {A : E →L[ℝ] E} (hA : ‖A - 1‖ < 1) :
    A.IsInvertible := by
  have h1 : (1 : E →L[ℝ] E).IsInvertible :=
    ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ E)
  have hnorm1 : ‖(1 : E →L[ℝ] E).inverse‖ ≤ 1 := by
    have : (1 : E →L[ℝ] E).inverse = (1 : E →L[ℝ] E) :=
      ContinuousLinearMap.inverse_equiv (e := ContinuousLinearEquiv.refl ℝ E)
    rw [this]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  exact h1.of_mul_norm_sub_lt hnorm1 (by simpa using hA)

/-- Neumann bound: if `‖A - 1‖ ≤ 1 / 2`, then `A` is invertible with `‖A.inverse‖ ≤ 2`. -/
lemma norm_inverse_le_two_of_norm_sub_one_le_half [CompleteSpace E] {A : E →L[ℝ] E}
    (hA : ‖A - 1‖ ≤ 1 / 2) : ‖A.inverse‖ ≤ 2 := by
  have h1 : (1 : E →L[ℝ] E).IsInvertible :=
    ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ E)
  have hnorm1 : ‖(1 : E →L[ℝ] E).inverse‖ ≤ 1 := by
    have : (1 : E →L[ℝ] E).inverse = (1 : E →L[ℝ] E) :=
      ContinuousLinearMap.inverse_equiv (e := ContinuousLinearEquiv.refl ℝ E)
    rw [this]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  have hlt : 1 * ‖A - 1‖ < 1 := by linarith
  have hb := h1.norm_inverse_le_of_mul_norm_sub_lt hnorm1 hlt
  have hden : (1 / 2 : ℝ) ≤ 1 - 1 * ‖A - 1‖ := by linarith
  calc ‖A.inverse‖ ≤ 1 / (1 - 1 * ‖A - 1‖) := hb
    _ ≤ 1 / (1 / 2) := one_div_le_one_div_of_le (by norm_num) hden
    _ = 2 := by norm_num

/-- **Tame operator inversion estimate**: on a finite-dimensional real normed space `E`, there
exists a universal constant `C(k)` (depending only on `E`, `k`, and an upper bound `B ≥ 1` on
`cNorm 1 G`) such that every smooth bounded family `G : D → (E →L[ℝ] E)` with `‖G x - 1‖ ≤ 1 / 2`
and `cNorm 1 G ≤ B` has smooth bounded inverse family satisfying
`cNorm k (fun x ↦ (G x).inverse) ≤ C * (1 + cNorm k G)`. -/
theorem tame_clm_inverse_cNorm [FiniteDimensional ℝ E] (k : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : D → E →L[ℝ] E),
      IsSmoothBounded G → (∀ x, ‖G x - 1‖ ≤ 1 / 2) → cNorm 1 G ≤ B →
      IsSmoothBounded (fun x ↦ (G x).inverse) ∧
        cNorm k (fun x ↦ (G x).inverse) ≤ C * (1 + cNorm k G) := by
  let invMap : (E →L[ℝ] E) → (E →L[ℝ] E) := fun A ↦ A.inverse
  have hU_open : IsOpen (Metric.ball (1 : E →L[ℝ] E) 1) := Metric.isOpen_ball
  have hinv_smooth : ContDiffOn ℝ (⊤ : ℕ∞) invMap (Metric.ball (1 : E →L[ℝ] E) 1) :=
    contDiffOn_id.clm_inverse fun A hA ↦
      isInvertible_of_norm_sub_one_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hA)
  have hK_sub : Metric.closedBall (1 : E →L[ℝ] E) (1 / 2) ⊆ Metric.ball (1 : E →L[ℝ] E) 1 :=
    Metric.closedBall_subset_ball (by norm_num)
  have hK_cpt : IsCompact (Metric.closedBall (1 : E →L[ℝ] E) (1 / 2)) :=
    isCompact_closedBall _ _
  have hbd_each : ∀ j : ℕ, ∃ Cj : ℝ, 0 ≤ Cj ∧
      ∀ A ∈ Metric.closedBall (1 : E →L[ℝ] E) (1 / 2), ‖iteratedFDeriv ℝ j invMap A‖ ≤ Cj := by
    intro j
    have hcont : ContinuousOn (iteratedFDeriv ℝ j invMap) (Metric.ball (1 : E →L[ℝ] E) 1) := by
      have hcw := hinv_smooth.continuousOn_iteratedFDerivWithin (m := j) (by simp)
        hU_open.uniqueDiffOn
      exact hcw.congr fun A hA ↦ (iteratedFDerivWithin_of_isOpen j hU_open hA).symm
    obtain ⟨C, hC⟩ := hK_cpt.exists_bound_of_continuousOn (hcont.mono hK_sub)
    exact ⟨max 0 C, le_max_left _ _, fun A hA ↦ (hC A hA).trans (le_max_right _ _)⟩
  choose Cj hCj0 hCj using hbd_each
  set Cg : ℝ := ∑ j ∈ Finset.range (k + 1), Cj j
  have hCg0 : 0 ≤ Cg := Finset.sum_nonneg fun j _ ↦ hCj0 j
  set C : ℝ := (∑ j ∈ Finset.range (k + 1), (j.factorial : ℝ) * ((3 : ℝ) ^ (j ^ 2) * B) ^ j) * Cg
  refine ⟨C, by positivity, fun G hG hGhalf hGB ↦ ?_⟩
  have hrange_K : ∀ x : D, G x ∈ Metric.closedBall (1 : E →L[ℝ] E) (1 / 2) := fun x ↦ by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hGhalf x
  have hrange_U : Set.range G ⊆ Metric.ball (1 : E →L[ℝ] E) 1 := by
    rintro _ ⟨x, rfl⟩; exact hK_sub (hrange_K x)
  have hsb : IsSmoothBounded (invMap ∘ G) :=
    isSmoothBounded_comp_of_bounds hU_open hrange_U hinv_smooth hG.1 (fun j _ ↦ hG.2 j)
      (fun j ↦ ⟨Cj j, fun x ↦ hCj j (G x) (hrange_K x)⟩)
  have hbound := tame_comp_cNorm hU_open hrange_U hinv_smooth hG.1 (fun j _ ↦ hG.2 j) k hCg0
    (fun j hj x ↦ (hCj j (G x) (hrange_K x)).trans
      (Finset.single_le_sum (fun i _ ↦ hCj0 i) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))))
    hB (fun x ↦ (norm_iteratedFDeriv_le_cNorm le_rfl (hG.2 1) x).trans hGB)
  have hsum_le : ∑ j ∈ Finset.Icc 1 k, derivSup j G ≤ cNorm k G := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ ↦ derivSup_nonneg j G)
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact Finset.mem_range.2 (Nat.lt_succ_of_le hj.2)
  refine ⟨hsb, hbound.trans ?_⟩
  change (∑ j ∈ Finset.range (k + 1), (j.factorial : ℝ) * ((3 : ℝ) ^ (j ^ 2) * B) ^ j) * Cg *
      (1 + ∑ j ∈ Finset.Icc 1 k, derivSup j G) ≤ C * (1 + cNorm k G)
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end TameEstimates

/-! ### Periodicity and compactness derivative bounds -/

section PeriodicBounds

variable {ι : Type*} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The fundamental compact period box $[0, 2\pi]^\iota$ in
$\mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$. -/
noncomputable def periodBox (ι : Type*) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i, x.ofLp i ∈ Set.Icc (0 : ℝ) (2 * Real.pi)}

lemma isCompact_periodBox [Finite ι] : IsCompact (periodBox ι) := by
  have := Fintype.ofFinite ι
  have hpi : IsCompact (Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have heq : periodBox ι = (EuclideanSpace.equiv ι ℝ).symm ''
      (Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
    ext x
    simp only [periodBox, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ,
      forall_const]
    constructor
    · intro hx; exact ⟨x.ofLp, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact hy
  rw [heq]
  exact hpi.image (EuclideanSpace.equiv ι ℝ).symm.continuous

/-- Every point in $\mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$ admits a
$2\pi\mathbb{Z}^\iota$-lattice translate lying in `Dynamics.periodBox`. -/
lemma exists_add_twoPiLatticeVec_mem_periodBox (θ : EuclideanSpace ℝ ι) :
    ∃ k : ι → ℤ, θ + twoPiLatticeVec k ∈ periodBox ι := by
  refine ⟨fun i ↦ -⌊θ.ofLp i / (2 * Real.pi)⌋, fun i ↦ ?_⟩
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hcoord : (θ + twoPiLatticeVec (fun j ↦ -⌊θ.ofLp j / (2 * Real.pi)⌋)).ofLp i =
      (2 * Real.pi) * Int.fract (θ.ofLp i / (2 * Real.pi)) := by
    simp only [PiLp.add_apply, twoPiLatticeVec_ofLp, Int.cast_neg, Int.fract]
    field_simp [h2pi.ne']
    ring
  rw [hcoord]
  exact ⟨mul_nonneg h2pi.le (Int.fract_nonneg _),
    (mul_le_mul_of_nonneg_left (Int.fract_lt_one _).le h2pi.le).trans_eq (mul_one _)⟩

/-- The Fréchet derivative of a $2\pi\mathbb{Z}^\iota$-periodic map is
$2\pi\mathbb{Z}^\iota$-periodic. -/
lemma IsTwoPiPeriodic.fderiv_self [Finite ι] {f : EuclideanSpace ℝ ι → F}
    (hf : IsTwoPiPeriodic f) : IsTwoPiPeriodic (fderiv ℝ f) := fun θ k ↦ by
  have := Fintype.ofFinite ι
  exact Function.Periodic.fderiv (c := twoPiLatticeVec k) (fun x ↦ hf x k) θ

/-- Every iterated Fréchet derivative of a $2\pi\mathbb{Z}^\iota$-periodic map is
$2\pi\mathbb{Z}^\iota$-periodic. -/
lemma IsTwoPiPeriodic.iteratedFDeriv_self [Fintype ι] {f : EuclideanSpace ℝ ι → F}
    (hf : IsTwoPiPeriodic f) (j : ℕ) : IsTwoPiPeriodic (iteratedFDeriv ℝ j f) := fun θ k ↦
  Function.Periodic.iteratedFDeriv (c := twoPiLatticeVec k) (fun x ↦ hf x k) j θ

/-- Every $C^\infty$ $2\pi\mathbb{Z}^\iota$-periodic function on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$ is smooth and bounded in every $C^k$ norm. -/
theorem IsTwoPiPeriodic.isSmoothBounded [Fintype ι] {f : EuclideanSpace ℝ ι → F}
    (hf_sm : ContDiff ℝ (⊤ : ℕ∞) f) (hf_per : IsTwoPiPeriodic f) :
    IsSmoothBounded f := by
  refine ⟨hf_sm, fun j ↦ ?_⟩
  have hcont : Continuous (_root_.iteratedFDeriv ℝ j f) :=
    hf_sm.continuous_iteratedFDeriv (by simp)
  obtain ⟨C, hC⟩ := isCompact_periodBox.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨C, ?_⟩
  rintro _ ⟨θ, rfl⟩
  dsimp only
  obtain ⟨k, hk⟩ := exists_add_twoPiLatticeVec_mem_periodBox θ
  have hper := hf_per.iteratedFDeriv_self j θ k
  rw [← hper]
  exact hC _ hk

/-- Every iterated Fréchet derivative of a map angle-periodic on an open set `D` is angle-periodic
on `D`. -/
lemma IsAnglePeriodicOn.iteratedFDeriv_self [Fintype ι]
    {g : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → F}
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D) (hg : IsAnglePeriodicOn g D) (j : ℕ) :
    IsAnglePeriodicOn (_root_.iteratedFDeriv ℝ j g) D := by
  intro θ I hI k
  set c : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι := (twoPiLatticeVec k, 0)
  have hev : (fun y ↦ g (y + c)) =ᶠ[𝓝 (θ, I)] g := by
    filter_upwards [(isOpen_univ.prod hD).mem_nhds (⟨mem_univ θ, hI⟩ : (θ, I) ∈ Set.univ ×ˢ D)]
      with y hy
    have hy' := hg y.1 y.2 hy.2 k
    have hadd : y + c = (y.1 + twoPiLatticeVec k, y.2) := by
      ext <;> simp [c]
    rw [hadd, hy']
  have h1 := (Filter.EventuallyEq.iteratedFDeriv ℝ hev j).eq_of_nhds
  have h2 := congr_fun (iteratedFDeriv_comp_add_right' (𝕜 := ℝ) (f := g) j c) (θ, I)
  simpa only [c, Prod.mk_add_mk, add_zero, Function.comp_apply] using h2.symm.trans h1

/-- Uniform derivative bounds on $\mathbb{R}^\iota \times K$ for a $C^\infty$ map that is
angle-periodic on an open action domain $D$ containing a compact set $K$. -/
theorem exists_bound_iteratedFDeriv_of_isAnglePeriodicOn [Fintype ι]
    {g : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → F}
    {D K : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D)
    (hg_sm : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.univ ×ˢ D)) (hg_per : IsAnglePeriodicOn g D) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.univ ×ˢ K, ‖_root_.iteratedFDeriv ℝ j g x‖ ≤ C := by
  have hopen : IsOpen ((Set.univ : Set (EuclideanSpace ℝ ι)) ×ˢ D) := isOpen_univ.prod hD
  have hcont : ContinuousOn (_root_.iteratedFDeriv ℝ j g) (Set.univ ×ˢ D) :=
    (hg_sm.continuousOn_iteratedFDerivWithin (m := j) (by simp) hopen.uniqueDiffOn).congr
      fun x hx ↦ (iteratedFDerivWithin_of_isOpen j hopen hx).symm
  have hsub : periodBox ι ×ˢ K ⊆ Set.univ ×ˢ D := Set.prod_mono (subset_univ _) hKD
  obtain ⟨C, hC⟩ := (isCompact_periodBox.prod hK).exists_bound_of_continuousOn (hcont.mono hsub)
  refine ⟨max 0 C, le_max_left _ _, fun x hx ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_add_twoPiLatticeVec_mem_periodBox x.1
  have hper := hg_per.iteratedFDeriv_self hD j x.1 x.2 (hKD hx.2) k
  rw [← Prod.eta x, ← hper]
  exact (hC (x.1 + twoPiLatticeVec k, x.2) ⟨hk, hx.2⟩).trans (le_max_right _ _)

end PeriodicBounds

end Dynamics
