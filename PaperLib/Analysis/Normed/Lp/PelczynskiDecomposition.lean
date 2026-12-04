module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Topology.Algebra.Module.Complement
public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Basic

import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Normed.Lp.MapCLM
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Pełczyński Decomposition for $\ell^p$-Sums and $L^p[0, 1]$ Self-Sum Isometry

This module develops Pełczyński's decomposition method for general $\ell^p$-sums
($1 \le p \le \infty$) over any nontrivially normed field, together with its application to
$L^p([0, 1]; \mathbb{K})$ for $1 \le p < \infty$.

## Main Results

* `PaperLib.lp.headSplitEquiv`: topological linear isomorphism
  $\ell^p(\mathbb{N}, Z) \simeq_L Z \times \ell^p(\mathbb{N}, Z)$ for $1 \le p \le \infty$.
* `PaperLib.lp.prodCodomainEquiv`: topological linear isomorphism
  $\ell^p(\alpha, E \times F) \simeq_L \ell^p(\alpha, E) \times \ell^p(\alpha, F)$.
* `PaperLib.lp.mapContinuousLinearEquiv`: coordinatewise topological linear isomorphism
  $\ell^p(\alpha, E) \simeq_L \ell^p(\alpha, F)$ induced by $e : E \simeq_L F$.
* `PaperLib.lp.pelczynskiEquivOfProd` and
  `PaperLib.lp.nonempty_equiv_of_complemented_pelczynski`: Pełczyński's decomposition theorem
  for $\ell^p$-stable normed spaces.
* `PaperLib.NormedSpace.hyperplaneEquiv`: any two closed hyperplanes (kernels of nonzero
  continuous linear functionals) of a normed space are topologically linearly isomorphic.
* `PaperLib.lp.pelczynskiHyperplaneEquiv`: if $Y \simeq_L \ell^p(\mathbb{N}, Y)$ and
  $Y \simeq_L \mathbb{K} \times H$, then $H \simeq_L Y$.
* `PaperLib.MeasureTheory.lpUnitIntervalEquivUnitInterval`: linear isometry equivalence between
  `Lp 𝕜 p (volume.restrict (Set.Icc (0 : ℝ) 1))` and `Lp 𝕜 p (volume : Measure unitInterval)`.
* `PaperLib.MeasureTheory.unitInterval.lpSelfSumEquiv`: linear isometry equivalence
  $L^p([0, 1]; \mathbb{K}) \simeq_{\ell i} \ell^p(\mathbb{N}, L^p([0, 1]; \mathbb{K}))$
  for $1 \le p < \infty$.
* `PaperLib.MeasureTheory.unitInterval.haarHyperplaneEquiv`: isomorphism of the codimension-one
  Haar hyperplane with $L^p([0, 1]; \mathbb{K})$.
* `PaperLib.MeasureTheory.unitInterval.equiv_lp_of_isTopCompl_of_retract_haarHyperplane`: any
  complemented subspace of $L^p([0, 1]; \mathbb{K})$ containing a complemented copy of the Haar
  hyperplane is isomorphic to $L^p([0, 1]; \mathbb{K})$.

All proofs use only standard Lean axioms.
-/

open scoped ENNReal unitInterval
open MeasureTheory Filter Topology

public section

noncomputable section

namespace PaperLib

/-! ### Section 1: Hyperplane Equivalence in Normed Spaces -/

namespace NormedSpace

private lemma exists_mem_ker_apply_eq_one {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f₁ f₂ : StrongDual 𝕜 E}
    (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hne : f₁.ker ≠ f₂.ker) :
    ∃ u ∈ f₁.ker, f₂ u = 1 := by
  by_contra h
  push Not at h
  have hle : f₁.ker ≤ f₂.ker := by
    intro x hx
    rw [LinearMap.mem_ker]
    by_contra hfx
    have hfx' : f₂ x ≠ 0 := hfx
    exact h ((f₂ x)⁻¹ • x) (f₁.ker.smul_mem _ hx)
      (by rw [map_smul, smul_eq_mul]; exact inv_mul_cancel₀ hfx')
  obtain ⟨w, hw⟩ : ∃ w, f₁ w ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hf₁ (ContinuousLinearMap.ext hall)
  have hfw : f₂ w ≠ 0 := by
    intro hzero
    apply hf₂
    ext x
    have hmem : x - (f₁ x / f₁ w) • w ∈ f₁.ker := by
      rw [LinearMap.mem_ker]
      change f₁ (x - (f₁ x / f₁ w) • w) = 0
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw, sub_self]
    have h2 : f₂ (x - (f₁ x / f₁ w) • w) = 0 := hle hmem
    simpa [hzero] using h2
  apply hne
  apply le_antisymm hle
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  change f₂ x = 0 at hx
  change f₁ x = 0
  have hmem : x - (f₁ x / f₁ w) • w ∈ f₁.ker := by
    rw [LinearMap.mem_ker]
    change f₁ (x - (f₁ x / f₁ w) • w) = 0
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw, sub_self]
  have h2 : f₂ (x - (f₁ x / f₁ w) • w) = 0 := hle hmem
  rw [map_sub, map_smul, smul_eq_mul, hx, zero_sub, neg_eq_zero, mul_eq_zero] at h2
  rcases h2 with hdiv | h2w
  · exact (div_eq_zero_iff.mp hdiv).resolve_right hw
  · exact (hfw h2w).elim

/-- Any two closed hyperplanes (kernels of nonzero continuous linear functionals) of a normed
space over a nontrivially normed field are topologically linearly isomorphic. -/
def hyperplaneEquiv {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f₁ f₂ : StrongDual 𝕜 E}
    (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) : f₁.ker ≃L[𝕜] f₂.ker := by
  classical
  by_cases hker : f₁.ker = f₂.ker
  · exact
      { toFun := fun x ↦ ⟨x.1, hker ▸ x.2⟩
        invFun := fun y ↦ ⟨y.1, hker.symm ▸ y.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl
        map_add' := fun _ _ ↦ Subtype.ext rfl
        map_smul' := fun _ _ ↦ Subtype.ext rfl
        continuous_toFun := continuous_subtype_val.subtype_mk _
        continuous_invFun := continuous_subtype_val.subtype_mk _ }
  · have hex₁ := exists_mem_ker_apply_eq_one hf₁ hf₂ hker
    have hex₂ := exists_mem_ker_apply_eq_one hf₂ hf₁ (Ne.symm hker)
    let u : E := Classical.choose hex₁
    have hu1 : f₁ u = 0 := (Classical.choose_spec hex₁).1
    have hu2 : f₂ u = 1 := (Classical.choose_spec hex₁).2
    let v : E := Classical.choose hex₂
    have hv2 : f₂ v = 0 := (Classical.choose_spec hex₂).1
    have hv1 : f₁ v = 1 := (Classical.choose_spec hex₂).2
    let φ : f₁.ker →L[𝕜] f₂.ker :=
      (f₁.ker.subtypeL + (f₂.comp f₁.ker.subtypeL).smulRight (v - u)).codRestrict f₂.ker fun x ↦ by
        change f₂ (x.1 + f₂ x.1 • (v - u)) = 0
        simp [hv2, hu2]
    let ψ : f₂.ker →L[𝕜] f₁.ker :=
      (f₂.ker.subtypeL + (f₁.comp f₂.ker.subtypeL).smulRight (u - v)).codRestrict f₁.ker fun y ↦ by
        change f₁ (y.1 + f₁ y.1 • (u - v)) = 0
        simp [hu1, hv1]
    exact ContinuousLinearEquiv.equivOfInverse φ ψ
      (fun x ↦ by
        apply Subtype.ext
        have hx1 : f₁ x.1 = 0 := x.2
        have h1 : f₁ (φ x).1 = f₂ x.1 := by
          change f₁ (x.1 + f₂ x.1 • (v - u)) = f₂ x.1
          simp [hx1, hv1, hu1]
        change (x.1 + f₂ x.1 • (v - u)) + f₁ (φ x).1 • (u - v) = x.1
        rw [h1, add_assoc, ← smul_add, sub_add_sub_cancel', sub_self, smul_zero, add_zero])
      (fun y ↦ by
        apply Subtype.ext
        have hy2 : f₂ y.1 = 0 := y.2
        have h2 : f₂ (ψ y).1 = f₁ y.1 := by
          change f₂ (y.1 + f₁ y.1 • (u - v)) = f₁ y.1
          simp [hy2, hu2, hv2]
        change (y.1 + f₁ y.1 • (u - v)) + f₂ (ψ y).1 • (v - u) = y.1
        rw [h2, add_assoc, ← smul_add, sub_add_sub_cancel', sub_self, smul_zero, add_zero])

end NormedSpace

/-! ### Section 2: General Pełczyński Decomposition Method for $\ell^p$-Sums -/

namespace lp

section BasicEquivs

private lemma p_pos {p : ℝ≥0∞} [Fact (1 ≤ p)] : 0 < p :=
  zero_lt_one.trans_le (Fact.out : 1 ≤ p)

private lemma p_ne_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] : p ≠ 0 :=
  (p_pos (p := p)).ne'

private def tailCLM (𝕜 Z : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lp (fun _ : ℕ ↦ Z) p →L[𝕜] lp (fun _ : ℕ ↦ Z) p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun n ↦ f (n + 1), (TauCeti.memℓp_nat_add_iff 1).mpr f.2⟩
      map_add' := fun _ _ ↦ by ext n; rfl
      map_smul' := fun _ _ ↦ by ext n; rfl }
    1
    (fun f ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_eq_comp Nat.succ_injective (fun _ ↦ rfl))

private def shiftCLM (𝕜 Z : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lp (fun _ : ℕ ↦ Z) p →L[𝕜] lp (fun _ : ℕ ↦ Z) p :=
  LinearMap.mkContinuous
    { toFun := fun g ↦
        ⟨fun n ↦ match n with | 0 => 0 | k + 1 => g k,
          (TauCeti.memℓp_nat_add_iff 1).mp g.2⟩
      map_add' := fun x y ↦ by
        ext n
        cases n with
        | zero => exact (add_zero (0 : Z)).symm
        | succ k => rfl
      map_smul' := fun c x ↦ by
        ext n
        cases n with
        | zero => exact (smul_zero c).symm
        | succ k => rfl }
    1
    (fun g ↦ by
      rw [one_mul]
      have hinj : (Set.Ici (1 : ℕ)).InjOn Nat.pred := by
        intro a ha b hb hab
        simp only [Set.mem_Ici] at ha hb
        rw [Nat.pred_eq_sub_one, Nat.pred_eq_sub_one] at hab
        omega
      refine lp.norm_le_of_forall_eq_indicator_comp hinj (fun n ↦ ?_)
      cases n with
      | zero => simp [Set.indicator]
      | succ k => simp [Set.indicator])

private def singleZeroCLM (𝕜 Z : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Z →L[𝕜] lp (fun _ : ℕ ↦ Z) p :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ lp.single (E := fun _ : ℕ ↦ Z) p 0 z
      map_add' := fun x y ↦ by
        ext n
        by_cases h : n = 0 <;> simp [h]
      map_smul' := fun c x ↦ by
        ext n
        by_cases h : n = 0 <;> simp [h] }
    1
    (fun z ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, lp.norm_single (p_pos (p := p))])

private def headCLM (𝕜 Z : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lp (fun _ : ℕ ↦ Z) p →L[𝕜] Z :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul]
      exact lp.norm_apply_le_norm (p_ne_zero (p := p)) f 0)

/-- Splitting off the $0$-th coordinate yields a continuous linear equivalence
$\ell^p(\mathbb{N}, Z) \simeq_L[\mathbb{K}] Z \times \ell^p(\mathbb{N}, Z)$ for all
$1 \le p \le \infty$. -/
def headSplitEquiv (𝕜 Z : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lp (fun _ : ℕ ↦ Z) p ≃L[𝕜] Z × lp (fun _ : ℕ ↦ Z) p :=
  ContinuousLinearEquiv.equivOfInverse
    ((headCLM 𝕜 Z p).prod (tailCLM 𝕜 Z p))
    ((singleZeroCLM 𝕜 Z p).comp (ContinuousLinearMap.fst 𝕜 Z _) +
      (shiftCLM 𝕜 Z p).comp (ContinuousLinearMap.snd 𝕜 Z _))
    (fun f ↦ by
      ext n
      change lp.single (E := fun _ : ℕ ↦ Z) p 0 (f 0) n +
        (match n with | 0 => (0 : Z) | k + 1 => f (k + 1)) = f n
      cases n with
      | zero => simp
      | succ k => simp)
    (fun x ↦ by
      ext n
      · change lp.single (E := fun _ : ℕ ↦ Z) p 0 x.1 0 + (0 : Z) = x.1
        simp
      · change lp.single (E := fun _ : ℕ ↦ Z) p 0 x.1 (n + 1) + x.2 n = x.2 n
        simp)

@[simp]
theorem headSplitEquiv_fst (𝕜 Z : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : lp (fun _ : ℕ ↦ Z) p) : (headSplitEquiv 𝕜 Z p f).1 = f 0 := by
  change headCLM 𝕜 Z p f = f 0
  rfl

@[simp]
theorem headSplitEquiv_snd_apply (𝕜 Z : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : lp (fun _ : ℕ ↦ Z) p) (n : ℕ) : (headSplitEquiv 𝕜 Z p f).2 n = f (n + 1) := by
  change tailCLM 𝕜 Z p f n = f (n + 1)
  rfl

@[simp]
theorem headSplitEquiv_symm_zero (𝕜 Z : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : Z × lp (fun _ : ℕ ↦ Z) p) : (headSplitEquiv 𝕜 Z p).symm x 0 = x.1 := by
  change lp.single (E := fun _ : ℕ ↦ Z) p 0 x.1 0 + (0 : Z) = x.1
  simp

@[simp]
theorem headSplitEquiv_symm_succ (𝕜 Z : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : Z × lp (fun _ : ℕ ↦ Z) p) (n : ℕ) :
    (headSplitEquiv 𝕜 Z p).symm x (n + 1) = x.2 n := by
  change lp.single (E := fun _ : ℕ ↦ Z) p 0 x.1 (n + 1) + x.2 n = x.2 n
  simp

/-- Continuous linear equivalence
$\ell^p(\alpha, E \times F) \simeq_L[\mathbb{K}] \ell^p(\alpha, E) \times \ell^p(\alpha, F)$
for all $1 \le p \le \infty$. -/
def prodCodomainEquiv (𝕜 α E F : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lp (fun _ : α ↦ E × F) p ≃L[𝕜] lp (fun _ : α ↦ E) p × lp (fun _ : α ↦ F) p :=
  let fstL := lp.ampliation α p (ContinuousLinearMap.fst 𝕜 E F)
  let sndL := lp.ampliation α p (ContinuousLinearMap.snd 𝕜 E F)
  let inlL := lp.ampliation α p (ContinuousLinearMap.inl 𝕜 E F)
  let inrL := lp.ampliation α p (ContinuousLinearMap.inr 𝕜 E F)
  ContinuousLinearEquiv.equivOfInverse
    (fstL.prod sndL)
    (inlL.comp (ContinuousLinearMap.fst 𝕜 _ _) + inrL.comp (ContinuousLinearMap.snd 𝕜 _ _))
    (fun f ↦ by
      ext a
      · simp [fstL, sndL, inlL, inrL, lp.ampliation_apply_apply]
      · simp [fstL, sndL, inlL, inrL, lp.ampliation_apply_apply])
    (fun x ↦ by
      ext a
      · simp [fstL, sndL, inlL, inrL, lp.ampliation_apply_apply]
      · simp [fstL, sndL, inlL, inrL, lp.ampliation_apply_apply])

@[simp]
theorem prodCodomainEquiv_fst_apply (𝕜 α E F : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : lp (fun _ : α ↦ E × F) p) (a : α) :
    (prodCodomainEquiv 𝕜 α E F p f).1 a = (f a).1 := by
  change lp.ampliation α p (ContinuousLinearMap.fst 𝕜 E F) f a = (f a).1
  simp [lp.ampliation_apply_apply]

@[simp]
theorem prodCodomainEquiv_snd_apply (𝕜 α E F : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : lp (fun _ : α ↦ E × F) p) (a : α) :
    (prodCodomainEquiv 𝕜 α E F p f).2 a = (f a).2 := by
  change lp.ampliation α p (ContinuousLinearMap.snd 𝕜 E F) f a = (f a).2
  simp [lp.ampliation_apply_apply]

@[simp]
theorem prodCodomainEquiv_symm_apply (𝕜 α E F : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : lp (fun _ : α ↦ E) p × lp (fun _ : α ↦ F) p) (a : α) :
    (prodCodomainEquiv 𝕜 α E F p).symm x a = (x.1 a, x.2 a) := by
  change (lp.ampliation α p (ContinuousLinearMap.inl 𝕜 E F) x.1 +
    lp.ampliation α p (ContinuousLinearMap.inr 𝕜 E F) x.2) a = (x.1 a, x.2 a)
  ext <;> simp [lp.ampliation_apply_apply]

/-- Coordinatewise continuous linear equivalence
$\ell^p(\alpha, E) \simeq_L[\mathbb{K}] \ell^p(\alpha, F)$ induced by a continuous linear
equivalence $e : E \simeq_L[\mathbb{K}] F$, for all $1 \le p \le \infty$. -/
def mapContinuousLinearEquiv (α : Type*) {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : E ≃L[𝕜] F) :
    lp (fun _ : α ↦ E) p ≃L[𝕜] lp (fun _ : α ↦ F) p :=
  ContinuousLinearEquiv.equivOfInverse
    (lp.ampliation α p e.toContinuousLinearMap)
    (lp.ampliation α p e.symm.toContinuousLinearMap)
    (fun f ↦ by ext a; simp [lp.ampliation_apply_apply])
    (fun g ↦ by ext a; simp [lp.ampliation_apply_apply])

@[simp]
theorem mapContinuousLinearEquiv_apply (α : Type*) {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : E ≃L[𝕜] F)
    (f : lp (fun _ : α ↦ E) p) (a : α) :
    mapContinuousLinearEquiv α p e f a = e (f a) := by
  change lp.ampliation α p e.toContinuousLinearMap f a = e (f a)
  simp [lp.ampliation_apply_apply]

@[simp]
theorem mapContinuousLinearEquiv_symm_apply (α : Type*) {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : E ≃L[𝕜] F)
    (g : lp (fun _ : α ↦ F) p) (a : α) :
    (mapContinuousLinearEquiv α p e).symm g a = e.symm (g a) := by
  change lp.ampliation α p e.symm.toContinuousLinearMap g a = e.symm (g a)
  simp [lp.ampliation_apply_apply]

end BasicEquivs

section Pelczynski

variable {𝕜 X Y A B H : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup A] [NormedSpace 𝕜 A]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]

private def pelczynskiAbsorbRight {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (eY : Y ≃L[𝕜] X × A) (eStab : Y ≃L[𝕜] lp (fun _ : ℕ ↦ Y) p) : Y ≃L[𝕜] X × Y :=
  let eLY_XA : lp (fun _ : ℕ ↦ Y) p ≃L[𝕜] lp (fun _ : ℕ ↦ X) p × lp (fun _ : ℕ ↦ A) p :=
    (mapContinuousLinearEquiv ℕ p eY).trans (prodCodomainEquiv 𝕜 ℕ X A p)
  eStab.trans <| eLY_XA.trans <|
    ((headSplitEquiv 𝕜 X p).prodCongr
      (ContinuousLinearEquiv.refl 𝕜 (lp (fun _ : ℕ ↦ A) p))).trans <|
      (ContinuousLinearEquiv.prodAssoc 𝕜 X (lp (fun _ : ℕ ↦ X) p) (lp (fun _ : ℕ ↦ A) p)).trans <|
        (ContinuousLinearEquiv.refl 𝕜 X).prodCongr (eLY_XA.symm.trans eStab.symm)

private def pelczynskiAbsorbLeft {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (eX : X ≃L[𝕜] Y × B) (eStab : Y ≃L[𝕜] lp (fun _ : ℕ ↦ Y) p) : X ≃L[𝕜] X × Y :=
  eX.trans <| (eStab.prodCongr (ContinuousLinearEquiv.refl 𝕜 B)).trans <|
    ((headSplitEquiv 𝕜 Y p).prodCongr (ContinuousLinearEquiv.refl 𝕜 B)).trans <|
      (ContinuousLinearEquiv.prodAssoc 𝕜 Y (lp (fun _ : ℕ ↦ Y) p) B).trans <|
        ((ContinuousLinearEquiv.refl 𝕜 Y).prodCongr
          (ContinuousLinearEquiv.prodComm 𝕜 (lp (fun _ : ℕ ↦ Y) p) B)).trans <|
          (ContinuousLinearEquiv.prodAssoc 𝕜 Y B (lp (fun _ : ℕ ↦ Y) p)).symm.trans <|
            eX.symm.prodCongr eStab.symm

/-- **Pełczyński's Decomposition Method** for $\ell^p$-sums ($1 \le p \le \infty$): if
$Y \simeq_L X \times A$, $X \simeq_L Y \times B$, and $Y \simeq_L \ell^p(\mathbb{N}, Y)$, then
$X \simeq_L Y$. -/
def pelczynskiEquivOfProd {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (eY : Y ≃L[𝕜] X × A) (eX : X ≃L[𝕜] Y × B)
    (eStab : Y ≃L[𝕜] lp (fun _ : ℕ ↦ Y) p) : X ≃L[𝕜] Y :=
  (pelczynskiAbsorbLeft eX eStab).trans (pelczynskiAbsorbRight eY eStab).symm

/-- Retraction form of Pełczyński's decomposition method for $\ell^p$-sums: if $X$ is a
continuous linear retract of $Y$, $Y$ is a continuous linear retract of $X$, and
$Y \simeq_L \ell^p(\mathbb{N}, Y)$, then $X \simeq_L Y$. -/
theorem nonempty_equiv_of_complemented_pelczynski {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (J₁ : X →L[𝕜] Y) (R₁ : Y →L[𝕜] X) (h₁ : R₁.comp J₁ = ContinuousLinearMap.id 𝕜 X)
    (J₂ : Y →L[𝕜] X) (R₂ : X →L[𝕜] Y) (h₂ : R₂.comp J₂ = ContinuousLinearMap.id 𝕜 Y)
    (hStab : Nonempty (Y ≃L[𝕜] lp (fun _ : ℕ ↦ Y) p)) :
    Nonempty (X ≃L[𝕜] Y) := by
  obtain ⟨eStab⟩ := hStab
  have eY : Y ≃L[𝕜] X × R₁.ker :=
    ContinuousLinearEquiv.equivOfRightInverse R₁ J₁ fun x ↦ congr_arg (fun T ↦ T x) h₁
  have eX : X ≃L[𝕜] Y × R₂.ker :=
    ContinuousLinearEquiv.equivOfRightInverse R₂ J₂ fun y ↦ congr_arg (fun T ↦ T y) h₂
  exact ⟨pelczynskiEquivOfProd eY eX eStab⟩

private def kerFstCompEquiv {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (e : Y ≃L[𝕜] 𝕜 × Z) :
    Z ≃L[𝕜] ((ContinuousLinearMap.fst 𝕜 𝕜 Z).comp e.toContinuousLinearMap).ker :=
  ContinuousLinearEquiv.equivOfInverse
    ((e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr 𝕜 𝕜 Z)).codRestrict _ fun z ↦ by
      rw [LinearMap.mem_ker]
      simp)
    ((ContinuousLinearMap.snd 𝕜 𝕜 Z).comp (e.toContinuousLinearMap.comp (Submodule.subtypeL _)))
    (fun z ↦ by
      change (e (e.symm (0, z))).2 = z
      simp)
    (fun y ↦ by
      apply Subtype.ext
      have hy : (e y.1).1 = 0 := y.2
      change e.symm (0, (e y.1).2) = y.1
      rw [← hy, Prod.mk.eta, e.symm_apply_apply])

/-- Hyperplane stability via Pełczyński's method: if $Y \simeq_L \ell^p(\mathbb{N}, Y)$ and
$Y \simeq_L \mathbb{K} \times H$, then $H \simeq_L Y$. -/
def pelczynskiHyperplaneEquiv {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (eStab : Y ≃L[𝕜] lp (fun _ : ℕ ↦ Y) p) (eH : Y ≃L[𝕜] 𝕜 × H) : H ≃L[𝕜] Y :=
  let eSelf : Y ≃L[𝕜] 𝕜 × Y := pelczynskiAbsorbRight eH eStab
  let f₁ : StrongDual 𝕜 Y := (ContinuousLinearMap.fst 𝕜 𝕜 H).comp eH.toContinuousLinearMap
  let f₂ : StrongDual 𝕜 Y := (ContinuousLinearMap.fst 𝕜 𝕜 Y).comp eSelf.toContinuousLinearMap
  have hf₁ : f₁ ≠ 0 := by
    intro h0
    have hval : f₁ (eH.symm (1, 0)) = 0 := by rw [h0]; rfl
    simp [f₁] at hval
  have hf₂ : f₂ ≠ 0 := by
    intro h0
    have hval : f₂ (eSelf.symm (1, 0)) = 0 := by rw [h0]; rfl
    simp [f₂] at hval
  (kerFstCompEquiv eH).trans <|
    (NormedSpace.hyperplaneEquiv hf₁ hf₂).trans (kerFstCompEquiv eSelf).symm

end Pelczynski

end lp

/-! ### Section 3: Isometric Equivalence Between Restricted and Subtype `L^p([0, 1])` -/

namespace MeasureTheory

private lemma measurePreserving_projIcc_unitInterval :
    MeasurePreserving (Set.projIcc (0 : ℝ) 1 zero_le_one)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (volume : Measure I) := by
  have hf : MeasurePreserving ((↑) : I → ℝ) volume (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    _root_.unitInterval.measurePreserving_coe
  have hg_meas : Measurable (Set.projIcc (0 : ℝ) 1 zero_le_one) :=
    (continuous_projIcc (a := (0 : ℝ)) (b := 1)).measurable
  have hgf : Set.projIcc (0 : ℝ) 1 zero_le_one ∘ ((↑) : I → ℝ) = id := by
    funext x
    exact Set.projIcc_of_mem zero_le_one x.2
  refine ⟨hg_meas, ?_⟩
  rw [← hf.map_eq, Measure.map_map hg_meas hf.measurable, hgf, Measure.map_id]

private lemma coe_comp_projIcc_ae_eq :
    ((↑) : I → ℝ) ∘ Set.projIcc (0 : ℝ) 1 zero_le_one =ᵐ[
      volume.restrict (Set.Icc (0 : ℝ) 1)] id := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact congr_arg Subtype.val (Set.projIcc_of_mem zero_le_one hx)

/-- Canonical linear isometry equivalence between
`Lp 𝕜 p (volume.restrict (Set.Icc (0 : ℝ) 1))` (definitionally `lpUnitInterval 𝕜 p`) and
`Lp 𝕜 p (volume : Measure (Set.Icc (0 : ℝ) 1))`. -/
def lpUnitIntervalEquivUnitInterval (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp 𝕜 p (volume.restrict (Set.Icc (0 : ℝ) 1)) ≃ₗᵢ[𝕜]
      Lp 𝕜 p (volume : Measure (Set.Icc (0 : ℝ) 1)) :=
  Lp.compMeasurePreservingₗᵢEquiv 𝕜 _root_.unitInterval.measurePreserving_coe
    measurePreserving_projIcc_unitInterval coe_comp_projIcc_ae_eq

theorem lpUnitIntervalEquivUnitInterval_ae_eq (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp 𝕜 p (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    ⇑(lpUnitIntervalEquivUnitInterval 𝕜 p f) =ᵐ[volume] fun x : I ↦ f (x : ℝ) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv 𝕜 _root_.unitInterval.measurePreserving_coe
    measurePreserving_projIcc_unitInterval coe_comp_projIcc_ae_eq f

theorem lpUnitIntervalEquivUnitInterval_symm_ae_eq (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (g : Lp 𝕜 p (volume : Measure (Set.Icc (0 : ℝ) 1))) :
    ⇑((lpUnitIntervalEquivUnitInterval 𝕜 p).symm g) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      fun x : ℝ ↦ g (Set.projIcc 0 1 zero_le_one x) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm 𝕜 _root_.unitInterval.measurePreserving_coe
    measurePreserving_projIcc_unitInterval coe_comp_projIcc_ae_eq g

end MeasureTheory

/-! ### Section 4: Dyadic Self-Sum Isometry and Haar Hyperplane on `L^p(I)` -/

namespace MeasureTheory.unitInterval

private abbrev dyadicStep (n : ℕ) : ℝ := (2 : ℝ) ^ (-(n + 1 : ℤ))

private lemma dyadicStep_pos (n : ℕ) : 0 < dyadicStep n := by
  unfold dyadicStep
  positivity

private lemma dyadicStep_le_half (n : ℕ) : dyadicStep n ≤ 2⁻¹ := by
  unfold dyadicStep
  have h : -(n + 1 : ℤ) ≤ -1 := by omega
  calc (2 : ℝ) ^ (-(n + 1 : ℤ)) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) h
    _ = 2⁻¹ := by norm_num

private lemma two_mul_dyadicStep (n : ℕ) : 2 * dyadicStep n = (2 : ℝ) ^ (-(n : ℤ)) := by
  unfold dyadicStep
  rw [← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1
  omega

private def dyadicShell (n : ℕ) : Set I :=
  ((↑) : I → ℝ) ⁻¹' Set.Ioc (dyadicStep n) (2 * dyadicStep n)

private lemma measurableSet_dyadicShell (n : ℕ) : MeasurableSet (dyadicShell n) :=
  measurableSet_Ioc.preimage measurable_subtype_coe

private lemma pairwise_disjoint_dyadicShell :
    Pairwise fun m n ↦ Disjoint (dyadicShell m) (dyadicShell n) := by
  intro m n hmn
  wlog hlt : m < n generalizing m n
  · exact (this (Ne.symm hmn) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hmn))).symm
  rw [Set.disjoint_left]
  intro x hxm hxn
  simp only [dyadicShell, Set.mem_preimage, Set.mem_Ioc] at hxm hxn
  have hle : 2 * dyadicStep n ≤ dyadicStep m := by
    rw [two_mul_dyadicStep]
    unfold dyadicStep
    refine zpow_le_zpow_right₀ (by norm_num) ?_
    omega
  linarith [hxm.1, hxn.2]

private lemma iUnion_dyadicShell : (⋃ n : ℕ, dyadicShell n) = {x : I | (0 : ℝ) < x} := by
  ext x
  simp only [Set.mem_iUnion, dyadicShell, Set.mem_preimage, Set.mem_Ioc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, h1, _⟩
    exact (dyadicStep_pos n).trans h1
  · intro hx0
    have hx1 : (x : ℝ) ≤ 1 := x.2.2
    have hlim : Tendsto (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hlt_ev : ∀ᶠ k : ℕ in atTop, ((2 : ℝ)⁻¹) ^ k < (x : ℝ) :=
      hlim.eventually (gt_mem_nhds hx0)
    obtain ⟨K, hK⟩ := hlt_ev.exists
    have hEx : ∃ k : ℕ, ((2 : ℝ)⁻¹) ^ k < (x : ℝ) := ⟨K, hK⟩
    let m := Nat.find hEx
    have hm_lt : ((2 : ℝ)⁻¹) ^ m < (x : ℝ) := Nat.find_spec hEx
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
      rw [hm0, pow_zero] at hm_lt
      linarith
    refine ⟨m - 1, ?_, ?_⟩
    · have hpow : dyadicStep (m - 1) = ((2 : ℝ)⁻¹) ^ m := by
        unfold dyadicStep
        have hm1 : (-(↑(m - 1) + 1 : ℤ)) = -(m : ℤ) := by omega
        rw [hm1, zpow_neg, zpow_natCast, inv_pow]
      rwa [hpow]
    · have hle : (x : ℝ) ≤ ((2 : ℝ)⁻¹) ^ (m - 1) := by
        by_contra hgt
        push Not at hgt
        exact Nat.find_min hEx (Nat.sub_lt hm_pos Nat.one_pos) hgt
      have hpow : 2 * dyadicStep (m - 1) = ((2 : ℝ)⁻¹) ^ (m - 1) := by
        rw [two_mul_dyadicStep, zpow_neg, zpow_natCast, inv_pow]
      rwa [hpow]

private lemma iUnion_dyadicShell_ae_eq_univ :
    (⋃ n : ℕ, dyadicShell n : Set I) =ᵐ[volume] Set.univ := by
  rw [iUnion_dyadicShell, MeasureTheory.ae_eq_set]
  constructor
  · rw [Set.sdiff_eq_empty.mpr (Set.subset_univ _), measure_empty]
  · have hset : (Set.univ : Set I) \ {x : I | (0 : ℝ) < x} = {(0 : I)} := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_ofPred_eq, true_and, not_lt,
        Set.mem_singleton_iff]
      constructor
      · intro hle; exact Subtype.ext (le_antisymm hle x.2.1)
      · intro hx; rw [hx]; exact le_rfl
    rw [hset]
    exact measure_singleton (0 : I)

private def affineToShell (n : ℕ) (t : I) : I :=
  ⟨dyadicStep n * (1 + (t : ℝ)), by
    constructor
    · exact mul_nonneg (dyadicStep_pos n).le (by linarith [t.2.1])
    · have h1 : (1 + (t : ℝ)) ≤ 2 := by linarith [t.2.2]
      calc dyadicStep n * (1 + (t : ℝ)) ≤ dyadicStep n * 2 :=
            mul_le_mul_of_nonneg_left h1 (dyadicStep_pos n).le
        _ ≤ 2⁻¹ * 2 := mul_le_mul_of_nonneg_right (dyadicStep_le_half n) (by norm_num)
        _ = 1 := by norm_num⟩

private def affineFromShell (n : ℕ) (x : I) : I :=
  Set.projIcc 0 1 zero_le_one (((x : ℝ) - dyadicStep n) / dyadicStep n)

private lemma continuous_affineToShell (n : ℕ) : Continuous (affineToShell n) := by
  unfold affineToShell
  fun_prop

private lemma measurable_affineToShell (n : ℕ) : Measurable (affineToShell n) :=
  (continuous_affineToShell n).measurable

private lemma measurable_affineFromShell (n : ℕ) : Measurable (affineFromShell n) := by
  unfold affineFromShell
  exact (continuous_projIcc (a := (0 : ℝ)) (b := 1)).measurable.comp
    ((measurable_subtype_coe.sub measurable_const).div_const (dyadicStep n))

private lemma affineFromShell_comp_affineToShell (n : ℕ) (t : I) :
    affineFromShell n (affineToShell n t) = t := by
  apply Subtype.ext
  have hcalc : (dyadicStep n * (1 + (t : ℝ)) - dyadicStep n) / dyadicStep n = (t : ℝ) := by
    have hpos : dyadicStep n ≠ 0 := (dyadicStep_pos n).ne'
    field_simp
    ring
  change (Set.projIcc 0 1 zero_le_one
    ((dyadicStep n * (1 + (t : ℝ)) - dyadicStep n) / dyadicStep n) : ℝ) = t
  rw [hcalc]
  exact congr_arg Subtype.val (Set.projIcc_of_mem zero_le_one t.2)

private lemma affineToShell_mem_dyadicShell (n : ℕ) {t : I} (ht : (0 : ℝ) < t) :
    affineToShell n t ∈ dyadicShell n := by
  change dyadicStep n < dyadicStep n * (1 + (t : ℝ)) ∧
    dyadicStep n * (1 + (t : ℝ)) ≤ 2 * dyadicStep n
  have hpos := dyadicStep_pos n
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  exact ⟨by nlinarith, by nlinarith⟩

private lemma range_affineToShell (n : ℕ) :
    Set.range (affineToShell n) =
      ((↑) : I → ℝ) ⁻¹' Set.Icc (dyadicStep n) (2 * dyadicStep n) := by
  ext x
  simp only [Set.mem_range, Set.mem_preimage, Set.mem_Icc]
  constructor
  · rintro ⟨t, rfl⟩
    have hpos := dyadicStep_pos n
    change dyadicStep n ≤ dyadicStep n * (1 + (t : ℝ)) ∧
      dyadicStep n * (1 + (t : ℝ)) ≤ 2 * dyadicStep n
    exact ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
  · rintro ⟨h1, h2⟩
    have hpos := dyadicStep_pos n
    let t : I := ⟨((x : ℝ) - dyadicStep n) / dyadicStep n,
      div_nonneg (by linarith) hpos.le,
      (div_le_one hpos).mpr (by linarith)⟩
    refine ⟨t, Subtype.ext ?_⟩
    change dyadicStep n * (1 + ((x : ℝ) - dyadicStep n) / dyadicStep n) = x
    have hne : dyadicStep n ≠ 0 := hpos.ne'
    field_simp
    ring

private lemma map_affineToShell_eq (n : ℕ) :
    ENNReal.ofReal (dyadicStep n) • Measure.map (affineToShell n) (volume : Measure I) =
      (volume : Measure I).restrict (dyadicShell n) := by
  ext s hs
  rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_affineToShell n) hs,
    Measure.restrict_apply hs, _root_.unitInterval.volume_apply, _root_.unitInterval.volume_apply]
  have hpre : ((↑) : I → ℝ) '' (affineToShell n ⁻¹' s) =
      (fun r : ℝ ↦ dyadicStep n + dyadicStep n • r) ⁻¹'
        (((↑) : I → ℝ) '' (s ∩ Set.range (affineToShell n))) := by
    ext r
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Set.mem_range, smul_eq_mul]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨affineToShell n t, ⟨ht, t, rfl⟩, ?_⟩
      change dyadicStep n * (1 + (t : ℝ)) = dyadicStep n + dyadicStep n * (t : ℝ)
      ring
    · rintro ⟨x, ⟨hxs, t, rfl⟩, heq⟩
      have hcalc : dyadicStep n * (1 + (t : ℝ)) = dyadicStep n + dyadicStep n * r := heq
      have htr : (t : ℝ) = r := mul_left_cancel₀ (dyadicStep_pos n).ne' (by linarith)
      exact ⟨t, hxs, htr⟩
  have hvol_img : ENNReal.ofReal (dyadicStep n) *
      (volume : Measure ℝ) (((↑) : I → ℝ) '' (affineToShell n ⁻¹' s)) =
      (volume : Measure ℝ) (((↑) : I → ℝ) '' (s ∩ Set.range (affineToShell n))) := by
    rw [hpre]
    have h := Measure.ofReal_abs_pow_mul_addHaar_preimage_add_smul
      (μ := (volume : Measure ℝ)) (dyadicStep n) (dyadicStep_pos n).ne'
      (((↑) : I → ℝ) '' (s ∩ Set.range (affineToShell n)))
    simpa [Module.finrank_self, abs_of_pos (dyadicStep_pos n)] using h
  rw [hvol_img]
  have hdiff_null : (volume : Measure I) (Set.range (affineToShell n) \ dyadicShell n) = 0 := by
    have hdiff : Set.range (affineToShell n) \ dyadicShell n ⊆ {affineToShell n 0} := by
      rw [range_affineToShell, dyadicShell]
      intro x hx
      simp only [Set.mem_sdiff, Set.mem_preimage, Set.mem_Icc, Set.mem_Ioc, not_and] at hx
      simp only [Set.mem_singleton_iff]
      apply Subtype.ext
      have hle : (x : ℝ) ≤ dyadicStep n := by
        by_contra hgt
        exact hx.2 (lt_of_not_ge hgt) hx.1.2
      have heq : (x : ℝ) = dyadicStep n := le_antisymm hle hx.1.1
      change (x : ℝ) = dyadicStep n * (1 + (0 : ℝ))
      linarith
    exact measure_mono_null hdiff (measure_singleton _)
  have hsub : dyadicShell n ⊆ Set.range (affineToShell n) := by
    rw [range_affineToShell, dyadicShell]
    exact Set.preimage_mono Set.Ioc_subset_Icc_self
  have hae : (s ∩ Set.range (affineToShell n) : Set I) =ᵐ[volume] s ∩ dyadicShell n := by
    rw [MeasureTheory.ae_eq_set]
    constructor
    · refine measure_mono_null (fun x hx ↦ ?_) hdiff_null
      exact ⟨hx.1.2, fun h ↦ hx.2 ⟨hx.1.1, h⟩⟩
    · refine measure_mono_null (fun x hx ↦ ?_) (measure_empty (μ := (volume : Measure I)))
      exact (hx.2 ⟨hx.1.1, hsub hx.1.2⟩).elim
  have hmeq : (volume : Measure I) (s ∩ Set.range (affineToShell n)) =
      (volume : Measure I) (s ∩ dyadicShell n) := measure_congr hae
  rw [_root_.unitInterval.volume_apply, _root_.unitInterval.volume_apply] at hmeq
  exact hmeq

private lemma map_affineFromShell_restrict_eq (n : ℕ) :
    Measure.map (affineFromShell n) ((volume : Measure I).restrict (dyadicShell n)) =
      ENNReal.ofReal (dyadicStep n) • (volume : Measure I) := by
  rw [← map_affineToShell_eq n,
    Measure.map_smul (ENNReal.ofReal (dyadicStep n)) (measurable_affineFromShell n).aemeasurable,
    Measure.map_map (measurable_affineFromShell n) (measurable_affineToShell n)]
  have hcomp : affineFromShell n ∘ affineToShell n = id :=
    funext (affineFromShell_comp_affineToShell n)
  rw [hcomp, Measure.map_id]

private lemma quasiMeasurePreserving_affineToShell (n : ℕ) :
    MeasureTheory.QuasiMeasurePreserving (affineToShell n) (volume : Measure I) volume := by
  refine ⟨(measurable_affineToShell n).aemeasurable, ?_⟩
  refine Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ ?_
  have hpos : ENNReal.ofReal (dyadicStep n) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (dyadicStep_pos n)).ne'
  have hmul : ENNReal.ofReal (dyadicStep n) *
      Measure.map (affineToShell n) (volume : Measure I) s =
      (volume : Measure I).restrict (dyadicShell n) s := by
    have h := congr_arg (fun μ : Measure I ↦ μ s) (map_affineToShell_eq n)
    simpa [smul_apply, smul_eq_mul] using h
  have hres0 : (volume : Measure I).restrict (dyadicShell n) s = 0 :=
    Measure.restrict_le_self.absolutelyContinuous hs0
  rw [hres0] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left hpos

private lemma quasiMeasurePreserving_affineFromShell (n : ℕ) :
    MeasureTheory.QuasiMeasurePreserving (affineFromShell n)
      ((volume : Measure I).restrict (dyadicShell n)) volume := by
  refine ⟨(measurable_affineFromShell n).aemeasurable, ?_⟩
  rw [map_affineFromShell_restrict_eq n]
  exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _

private lemma lintegral_comp_affineToShell (n : ℕ) {g : I → ℝ≥0∞}
    (hg : AEMeasurable g (volume : Measure I)) :
    ENNReal.ofReal (dyadicStep n) * ∫⁻ t, g (affineToShell n t) ∂(volume : Measure I) =
      ∫⁻ x in dyadicShell n, g x ∂(volume : Measure I) := by
  have hg' : AEMeasurable g (Measure.map (affineToShell n) (volume : Measure I)) :=
    hg.mono_ac (quasiMeasurePreserving_affineToShell n).absolutelyContinuous
  rw [← lintegral_map' hg' (measurable_affineToShell n).aemeasurable, ← smul_eq_mul,
    ← lintegral_smul_measure, map_affineToShell_eq n]

private lemma lintegral_comp_affineFromShell (n : ℕ) {g : I → ℝ≥0∞}
    (hg : AEMeasurable g (volume : Measure I)) :
    ∫⁻ x in dyadicShell n, g (affineFromShell n x) ∂(volume : Measure I) =
      ENNReal.ofReal (dyadicStep n) * ∫⁻ t, g t ∂(volume : Measure I) := by
  have hg' : AEMeasurable g
      (Measure.map (affineFromShell n) ((volume : Measure I).restrict (dyadicShell n))) :=
    hg.mono_ac (quasiMeasurePreserving_affineFromShell n).absolutelyContinuous
  rw [← lintegral_map' hg' (measurable_affineFromShell n).aemeasurable,
    map_affineFromShell_restrict_eq n, lintegral_smul_measure, smul_eq_mul]

private lemma p_toReal_pos {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) : 0 < p.toReal :=
  ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top

private lemma eNorm_rpow_scale {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (c : ℝ) (hc : 0 < c) (z : 𝕜) :
    ‖((c ^ (1 / p.toReal) : ℝ) • z)‖ₑ ^ p.toReal = ENNReal.ofReal c * ‖z‖ₑ ^ p.toReal := by
  have hp : 0 < p.toReal := p_toReal_pos hp_top
  rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  congr 1
  rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hc.le _),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hc.le _) hp.le,
    ← Real.rpow_mul hc.le, one_div_mul_cancel hp.ne', Real.rpow_one]

private lemma eNorm_rpow_invScale {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (c : ℝ) (hc : 0 < c) (z : 𝕜) :
    ‖((c ^ (-(1 / p.toReal)) : ℝ) • z)‖ₑ ^ p.toReal =
      (ENNReal.ofReal c)⁻¹ * ‖z‖ₑ ^ p.toReal := by
  have hp : 0 < p.toReal := p_toReal_pos hp_top
  rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  congr 1
  rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hc.le _),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hc.le _) hp.le,
    ← Real.rpow_mul hc.le, neg_mul, one_div_mul_cancel hp.ne', Real.rpow_neg_one,
    ENNReal.ofReal_inv_of_pos hc]

private lemma shellComp_memLp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (n : ℕ) (f : Lp 𝕜 p (volume : Measure I)) :
    MemLp (fun t : I ↦ ((dyadicStep n) ^ (1 / p.toReal) : ℝ) • f (affineToShell n t)) p
      (volume : Measure I) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp : 0 < p.toReal := p_toReal_pos hp_top
  have hmeas : AEStronglyMeasurable
      (fun t : I ↦ ((dyadicStep n) ^ (1 / p.toReal) : ℝ) • f (affineToShell n t)) volume :=
    ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
      (quasiMeasurePreserving_affineToShell n)).const_smul _
  change eLpNorm (fun t : I ↦ ((dyadicStep n) ^ (1 / p.toReal) : ℝ) • f (affineToShell n t)) p
    (volume : Measure I) < ∞
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hmeas]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  have hint : ∫⁻ t, ‖((dyadicStep n) ^ (1 / p.toReal) : ℝ) • f (affineToShell n t)‖ₑ ^ p.toReal
      ∂(volume : Measure I) =
      ∫⁻ x in dyadicShell n, ‖f x‖ₑ ^ p.toReal ∂(volume : Measure I) := by
    calc ∫⁻ t, ‖((dyadicStep n) ^ (1 / p.toReal) : ℝ) • f (affineToShell n t)‖ₑ ^ p.toReal
          ∂(volume : Measure I)
        = ∫⁻ t, ENNReal.ofReal (dyadicStep n) * ‖f (affineToShell n t)‖ₑ ^ p.toReal
          ∂(volume : Measure I) := by
            congr 1; ext t; exact eNorm_rpow_scale hp_top _ (dyadicStep_pos n) _
      _ = ENNReal.ofReal (dyadicStep n) *
          ∫⁻ t, ‖f (affineToShell n t)‖ₑ ^ p.toReal ∂(volume : Measure I) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ∫⁻ x in dyadicShell n, ‖f x‖ₑ ^ p.toReal ∂(volume : Measure I) :=
            lintegral_comp_affineToShell n ((Lp.aestronglyMeasurable f).eNorm.pow_const _)
  rw [hint]
  have hlt : ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂(volume : Measure I) < ⊤ := by
    have hf := Lp.eLpNorm_lt_top f
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (Lp.aestronglyMeasurable f)] at hf
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hf
    exact lt_irrefl _ hf
  exact ((setLIntegral_le_lintegral _ _).trans_lt hlt).ne

private def shellComp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (n : ℕ) (f : Lp 𝕜 p (volume : Measure I)) : Lp 𝕜 p (volume : Measure I) :=
  (shellComp_memLp hp_top n f).toLp _

private lemma eNorm_shellComp_rpow {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (n : ℕ) (f : Lp 𝕜 p (volume : Measure I)) :
    ‖shellComp hp_top n f‖ₑ ^ p.toReal =
      ∫⁻ x in dyadicShell n, ‖f x‖ₑ ^ p.toReal ∂(volume : Measure I) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp : 0 < p.toReal := p_toReal_pos hp_top
  have hcongr : eLpNorm (⇑(shellComp hp_top n f)) p (volume : Measure I) =
      eLpNorm (fun t : I ↦ ((dyadicStep n) ^ (1 / p.toReal) : ℝ) • f (affineToShell n t)) p
        (volume : Measure I) :=
    eLpNorm_congr_ae (shellComp_memLp hp_top n f).coeFn_toLp
  rw [Lp.eNorm_def, hcongr,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
      (shellComp_memLp hp_top n f).aestronglyMeasurable,
    ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  calc ∫⁻ t, ‖((dyadicStep n) ^ (1 / p.toReal) : ℝ) • f (affineToShell n t)‖ₑ ^ p.toReal
        ∂(volume : Measure I)
      = ∫⁻ t, ENNReal.ofReal (dyadicStep n) * ‖f (affineToShell n t)‖ₑ ^ p.toReal
        ∂(volume : Measure I) := by
          congr 1; ext t; exact eNorm_rpow_scale hp_top _ (dyadicStep_pos n) _
    _ = ENNReal.ofReal (dyadicStep n) *
        ∫⁻ t, ‖f (affineToShell n t)‖ₑ ^ p.toReal ∂(volume : Measure I) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ∫⁻ x in dyadicShell n, ‖f x‖ₑ ^ p.toReal ∂(volume : Measure I) :=
          lintegral_comp_affineToShell n ((Lp.aestronglyMeasurable f).eNorm.pow_const _)

private lemma tsum_eNorm_shellComp_rpow {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (f : Lp 𝕜 p (volume : Measure I)) :
    ∑' n : ℕ, ‖shellComp hp_top n f‖ₑ ^ p.toReal = ‖f‖ₑ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp : 0 < p.toReal := p_toReal_pos hp_top
  simp_rw [eNorm_shellComp_rpow hp_top _ f]
  rw [← lintegral_iUnion measurableSet_dyadicShell pairwise_disjoint_dyadicShell,
    Measure.restrict_congr_set iUnion_dyadicShell_ae_eq_univ, Measure.restrict_univ,
    Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (Lp.aestronglyMeasurable f),
    ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

private lemma memℓp_shellComp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (f : Lp 𝕜 p (volume : Measure I)) : Memℓp (fun n : ℕ ↦ shellComp hp_top n f) p := by
  have hp : 0 < p.toReal := p_toReal_pos hp_top
  rw [memℓp_gen_iff hp]
  have hsum : ∑' n : ℕ, ENNReal.ofReal (‖shellComp hp_top n f‖ ^ p.toReal) =
      ‖f‖ₑ ^ p.toReal := by
    simpa [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm] using
      tsum_eNorm_shellComp_rpow hp_top f
  have hfin : ∑' n : ℕ, ENNReal.ofReal (‖shellComp hp_top n f‖ ^ p.toReal) ≠ ⊤ := by
    rw [hsum]
    exact ENNReal.rpow_ne_top_of_nonneg hp.le eNorm_ne_top
  have hsbl := ENNReal.summable_toReal hfin
  refine hsbl.congr fun n ↦ ?_
  exact ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)

private def toSelfSumₗᵢ (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    Lp 𝕜 p (volume : Measure I) →ₗᵢ[𝕜] lp (fun _ : ℕ ↦ Lp 𝕜 p (volume : Measure I)) p where
  toFun f := ⟨fun n ↦ shellComp hp_top n f, memℓp_shellComp hp_top f⟩
  map_add' f g := by
    apply lp.ext
    funext n
    apply Lp.ext
    have hfg : ⇑(f + g) =ᵐ[volume] fun x ↦ f x + g x := Lp.coeFn_add f g
    have hcomp : (fun t ↦ (f + g) (affineToShell n t)) =ᵐ[volume]
        fun t ↦ f (affineToShell n t) + g (affineToShell n t) :=
      (quasiMeasurePreserving_affineToShell n).ae_eq_comp hfg
    filter_upwards [(shellComp_memLp hp_top n (f + g)).coeFn_toLp,
      (shellComp_memLp hp_top n f).coeFn_toLp,
      (shellComp_memLp hp_top n g).coeFn_toLp,
      Lp.coeFn_add (shellComp hp_top n f) (shellComp hp_top n g), hcomp]
      with t ht1 ht2 ht3 ht4 htc
    change (shellComp_memLp hp_top n (f + g)).toLp _ t =
      (shellComp hp_top n f + shellComp hp_top n g) t
    rw [ht4, Pi.add_apply]
    change (shellComp_memLp hp_top n (f + g)).toLp _ t =
      (shellComp_memLp hp_top n f).toLp _ t + (shellComp_memLp hp_top n g).toLp _ t
    rw [ht1, ht2, ht3, htc, smul_add]
  map_smul' c f := by
    apply lp.ext
    funext n
    apply Lp.ext
    have hcf : ⇑(c • f) =ᵐ[volume] fun x ↦ c • f x := Lp.coeFn_smul c f
    have hcomp : (fun t ↦ (c • f) (affineToShell n t)) =ᵐ[volume]
        fun t ↦ c • f (affineToShell n t) :=
      (quasiMeasurePreserving_affineToShell n).ae_eq_comp hcf
    filter_upwards [(shellComp_memLp hp_top n (c • f)).coeFn_toLp,
      (shellComp_memLp hp_top n f).coeFn_toLp,
      Lp.coeFn_smul c (shellComp hp_top n f), hcomp]
      with t ht1 ht2 ht3 htc
    change (shellComp_memLp hp_top n (c • f)).toLp _ t = (c • shellComp hp_top n f) t
    rw [ht3, Pi.smul_apply]
    change (shellComp_memLp hp_top n (c • f)).toLp _ t =
      c • (shellComp_memLp hp_top n f).toLp _ t
    rw [ht1, ht2, htc, smul_comm]
  norm_map' f := by
    have hp : 0 < p.toReal := p_toReal_pos hp_top
    rw [lp.norm_eq_tsum_rpow hp]
    have hsum : ∑' n : ℕ, ENNReal.ofReal (‖shellComp hp_top n f‖ ^ p.toReal) =
        ENNReal.ofReal (‖f‖ ^ p.toReal) := by
      simpa [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm] using
        tsum_eNorm_shellComp_rpow hp_top f
    have hsbl : Summable (fun n : ℕ ↦ ‖shellComp hp_top n f‖ ^ p.toReal) :=
      (memℓp_gen_iff hp).mp (memℓp_shellComp hp_top f)
    have htsum : (∑' n : ℕ, ‖shellComp hp_top n f‖ ^ p.toReal) = ‖f‖ ^ p.toReal := by
      have h1 := ENNReal.ofReal_tsum_of_nonneg (fun n ↦ Real.rpow_nonneg (norm_nonneg _) _) hsbl
      rw [hsum] at h1
      exact (ENNReal.ofReal_eq_ofReal_iff
        (tsum_nonneg fun n ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg f) _)).mp h1
    change (∑' n : ℕ, ‖shellComp hp_top n f‖ ^ p.toReal) ^ (1 / p.toReal) = ‖f‖
    rw [htsum, ← Real.rpow_mul (norm_nonneg f), mul_one_div_cancel hp.ne', Real.rpow_one]

private def shellPiece {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (v : lp (fun _ : ℕ ↦ Lp 𝕜 p (volume : Measure I)) p) (n : ℕ) (x : I) : 𝕜 :=
  (dyadicShell n).indicator
    (fun y ↦ ((dyadicStep n) ^ (-(1 / p.toReal)) : ℝ) • v n (affineFromShell n y)) x

private lemma aestronglyMeasurable_shellPiece {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (v : lp (fun _ : ℕ ↦ Lp 𝕜 p (volume : Measure I)) p) (n : ℕ) :
    AEStronglyMeasurable (shellPiece v n) (volume : Measure I) := by
  have hres : AEStronglyMeasurable
      (fun y : I ↦ ((dyadicStep n) ^ (-(1 / p.toReal)) : ℝ) • v n (affineFromShell n y))
      ((volume : Measure I).restrict (dyadicShell n)) :=
    ((Lp.aestronglyMeasurable (v n)).comp_quasiMeasurePreserving
      (quasiMeasurePreserving_affineFromShell n)).const_smul _
  exact (aestronglyMeasurable_indicator_iff (measurableSet_dyadicShell n)).mpr hres

private lemma toSelfSumₗᵢ_surjective (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) : Function.Surjective (toSelfSumₗᵢ 𝕜 p hp_top) := by
  intro v
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp : 0 < p.toReal := p_toReal_pos hp_top
  let g : I → 𝕜 := fun x ↦ ∑' n : ℕ, shellPiece v n x
  have hg_eq_on : ∀ n (x : I), x ∈ dyadicShell n →
      g x = ((dyadicStep n) ^ (-(1 / p.toReal)) : ℝ) • v n (affineFromShell n x) := by
    intro n x hx
    have hsingle : g x = shellPiece v n x := by
      refine tsum_eq_single n fun m hm ↦ ?_
      have hnot : x ∉ dyadicShell m :=
        Set.disjoint_left.mp (pairwise_disjoint_dyadicShell (Ne.symm hm)) hx
      simp [shellPiece, Set.indicator_of_notMem hnot]
    rw [hsingle, shellPiece, Set.indicator_of_mem hx]
  have hg_meas : AEStronglyMeasurable g (volume : Measure I) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N x ↦ ∑ n ∈ Finset.range N, shellPiece v n x)
      (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦ aestronglyMeasurable_shellPiece v n)
      ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    by_cases hx : ∃ m, x ∈ dyadicShell m
    · obtain ⟨m, hm⟩ := hx
      refine tendsto_atTop_of_eventually_const (i₀ := m + 1) fun N hN ↦ ?_
      have hsum : ∑ n ∈ Finset.range N, shellPiece v n x = shellPiece v m x := by
        refine Finset.sum_eq_single m (fun n _ hnm ↦ ?_) (fun hnot ↦ ?_)
        · have hxnot : x ∉ dyadicShell n :=
            Set.disjoint_left.mp (pairwise_disjoint_dyadicShell (Ne.symm hnm)) hm
          simp [shellPiece, Set.indicator_of_notMem hxnot]
        · exact (hnot (Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hN))).elim
      rw [hsum, hg_eq_on m x hm, shellPiece, Set.indicator_of_mem hm]
    · push Not at hx
      refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ ↦ ?_
      have h0 : ∀ n, shellPiece v n x = 0 := fun n ↦ by
        simp [shellPiece, Set.indicator_of_notMem (hx n)]
      simp [g, h0]
  have hg_memLp : MemLp g p (volume : Measure I) := by
    change eLpNorm g p (volume : Measure I) < ∞
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hg_meas]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have hint_n : ∀ n, ∫⁻ x in dyadicShell n, ‖g x‖ₑ ^ p.toReal ∂(volume : Measure I) =
        ‖v n‖ₑ ^ p.toReal := by
      intro n
      have hcongr : ∫⁻ x in dyadicShell n, ‖g x‖ₑ ^ p.toReal ∂(volume : Measure I) =
          ∫⁻ x in dyadicShell n,
            (ENNReal.ofReal (dyadicStep n))⁻¹ * ‖v n (affineFromShell n x)‖ₑ ^ p.toReal
            ∂(volume : Measure I) := by
        refine setLIntegral_congr_fun (measurableSet_dyadicShell n) fun x hx ↦ ?_
        rw [hg_eq_on n x hx, eNorm_rpow_invScale hp_top _ (dyadicStep_pos n)]
      rw [hcongr, lintegral_const_mul' _ _
        (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (dyadicStep_pos n)).ne'),
        lintegral_comp_affineFromShell n ((Lp.aestronglyMeasurable (v n)).eNorm.pow_const _),
        ← mul_assoc,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (dyadicStep_pos n)).ne'
          ENNReal.ofReal_ne_top,
        one_mul, Lp.eNorm_def,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (Lp.aestronglyMeasurable (v n)),
        ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
    have htotal : ∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂(volume : Measure I) =
        ∑' n : ℕ, ‖v n‖ₑ ^ p.toReal := by
      calc ∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂(volume : Measure I)
          = ∫⁻ x in Set.univ, ‖g x‖ₑ ^ p.toReal ∂(volume : Measure I) := by
              rw [Measure.restrict_univ]
        _ = ∫⁻ x in (⋃ n : ℕ, dyadicShell n), ‖g x‖ₑ ^ p.toReal ∂(volume : Measure I) := by
              rw [Measure.restrict_congr_set iUnion_dyadicShell_ae_eq_univ]
        _ = ∑' n : ℕ, ∫⁻ x in dyadicShell n, ‖g x‖ₑ ^ p.toReal ∂(volume : Measure I) :=
              lintegral_iUnion measurableSet_dyadicShell pairwise_disjoint_dyadicShell _
        _ = ∑' n : ℕ, ‖v n‖ₑ ^ p.toReal := by simp_rw [hint_n]
    rw [htotal]
    have hsbl : Summable (fun n : ℕ ↦ ‖v n‖ ^ p.toReal) := (memℓp_gen_iff hp).mp v.2
    have hfin : ∑' n : ℕ, ENNReal.ofReal (‖v n‖ ^ p.toReal) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ Real.rpow_nonneg (norm_nonneg _) _) hsbl]
      exact ENNReal.ofReal_ne_top
    simpa [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm] using hfin
  refine ⟨hg_memLp.toLp g, ?_⟩
  apply lp.ext
  funext n
  apply Lp.ext
  have hcomp : (fun t ↦ (hg_memLp.toLp g) (affineToShell n t)) =ᵐ[volume]
      fun t ↦ g (affineToShell n t) :=
    (quasiMeasurePreserving_affineToShell n).ae_eq_comp hg_memLp.coeFn_toLp
  have hpos_ae : ∀ᵐ t : I ∂(volume : Measure I), (0 : ℝ) < t := by
    have hmem : ∀ᵐ t : I ∂(volume : Measure I), t ∈ (⋃ m : ℕ, dyadicShell m) := by
      rw [ae_iff]
      have h := iUnion_dyadicShell_ae_eq_univ
      rw [MeasureTheory.ae_eq_set] at h
      have hset : {t : I | ¬ t ∈ ⋃ m : ℕ, dyadicShell m} =
          (Set.univ : Set I) \ ⋃ m : ℕ, dyadicShell m := by
        ext a
        simp
      rw [hset]
      exact h.2
    filter_upwards [hmem] with t ht
    rwa [iUnion_dyadicShell] at ht
  filter_upwards [(shellComp_memLp hp_top n (hg_memLp.toLp g)).coeFn_toLp, hcomp, hpos_ae]
    with t ht1 ht2 htpos
  change (shellComp_memLp hp_top n (hg_memLp.toLp g)).toLp _ t = v n t
  rw [ht1, ht2, hg_eq_on n (affineToShell n t) (affineToShell_mem_dyadicShell n htpos),
    affineFromShell_comp_affineToShell n t, smul_smul,
    ← Real.rpow_add (dyadicStep_pos n), add_neg_cancel, Real.rpow_zero, one_smul]

/-- For $1 \le p < \infty$, the dyadic shell decomposition yields a linear isometry equivalence
$L^p([0, 1]; \mathbb{K}) \simeq_{\ell i} \ell^p(\mathbb{N}, L^p([0, 1]; \mathbb{K}))$. -/
def lpSelfSumEquiv (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    Lp 𝕜 p (volume : Measure unitInterval) ≃ₗᵢ[𝕜]
      lp (fun _ : ℕ ↦ Lp 𝕜 p (volume : Measure unitInterval)) p :=
  LinearIsometryEquiv.ofSurjective (toSelfSumₗᵢ 𝕜 p hp_top) (toSelfSumₗᵢ_surjective 𝕜 p hp_top)

/-- For $1 \le p < \infty$, the codimension-one hyperplane $\ker(\mathrm{coord}_0)$ of the Haar
basis in $L^p([0, 1]; \mathbb{K})$ is topologically linearly isomorphic to
$L^p([0, 1]; \mathbb{K})$. -/
def haarHyperplaneEquiv (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    ((TauCeti.unitInterval.haarBasis 𝕜 p hp_top).coord 0).ker ≃L[𝕜]
      Lp 𝕜 p (volume : Measure unitInterval) :=
  let b := TauCeti.unitInterval.haarBasis 𝕜 p hp_top
  let f₁ : StrongDual 𝕜 (Lp 𝕜 p (volume : Measure unitInterval)) := b.coord 0
  let f₂ : 𝕜 →L[𝕜] Lp 𝕜 p (volume : Measure unitInterval) :=
    (ContinuousLinearMap.id 𝕜 𝕜).smulRight (b 0)
  have hright : Function.RightInverse f₂ f₁ := fun c ↦ by
    simp [f₁, f₂, GeneralSchauderBasis.ortho]
  let eH : Lp 𝕜 p (volume : Measure unitInterval) ≃L[𝕜] 𝕜 × f₁.ker :=
    ContinuousLinearEquiv.equivOfRightInverse f₁ f₂ hright
  lp.pelczynskiHyperplaneEquiv (lpSelfSumEquiv 𝕜 p hp_top).toContinuousLinearEquiv eH

/-- If $U$ is a topologically complemented subspace of $L^p([0, 1]; \mathbb{K})$
($1 \le p < \infty$) that admits the Haar hyperplane as a continuous linear retract, then $U$ is
topologically linearly isomorphic to $L^p([0, 1]; \mathbb{K})$. -/
theorem equiv_lp_of_isTopCompl_of_retract_haarHyperplane {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {U V : Submodule 𝕜 (Lp 𝕜 p (volume : Measure unitInterval))} (hUV : U.IsTopCompl V)
    (J : ((TauCeti.unitInterval.haarBasis 𝕜 p hp_top).coord 0).ker →L[𝕜] U)
    (R : U →L[𝕜] ((TauCeti.unitInterval.haarBasis 𝕜 p hp_top).coord 0).ker)
    (hRJ : R.comp J = ContinuousLinearMap.id 𝕜 _) :
    Nonempty (U ≃L[𝕜] Lp 𝕜 p (volume : Measure unitInterval)) := by
  let eY : Lp 𝕜 p (volume : Measure unitInterval) ≃L[𝕜] U × V :=
    (Submodule.prodEquivOfIsTopCompl U V hUV).symm
  let eUH : U ≃L[𝕜] ((TauCeti.unitInterval.haarBasis 𝕜 p hp_top).coord 0).ker × R.ker :=
    ContinuousLinearEquiv.equivOfRightInverse R J fun x ↦ congr_arg (fun T ↦ T x) hRJ
  let eX : U ≃L[𝕜] Lp 𝕜 p (volume : Measure unitInterval) × R.ker :=
    eUH.trans ((haarHyperplaneEquiv 𝕜 hp_top).prodCongr (ContinuousLinearEquiv.refl 𝕜 R.ker))
  exact ⟨lp.pelczynskiEquivOfProd eY eX (lpSelfSumEquiv 𝕜 p hp_top).toContinuousLinearEquiv⟩

end MeasureTheory.unitInterval

end PaperLib

end

end
