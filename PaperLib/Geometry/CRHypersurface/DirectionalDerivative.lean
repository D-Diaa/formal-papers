module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Directional Derivatives, Coordinate Partials, and Recentered Graphing Functions

Calculus infrastructure for complexified graphing functions in CR geometry:
1. Directional derivatives (`TauCeti.dirDeriv`) and iterated directional derivatives
   (`TauCeti.iteratedDirDeriv`) on normed spaces over a nontrivially normed field.
2. Recentered graphing functions $\Theta_{[p]}(x) = \Theta(x + p) - \Theta(p)$
   (`TauCeti.recenterGraphingFun`) and translation invariance of positive-order directional
   derivatives.
3. Mixed coordinate partial derivatives $\Theta_{z^j \underline{z}^k \underline{w}^l}$ on
   $\mathbb{C} \times \mathbb{C} \times \mathbb{C}$ (`TauCeti.partialDerivC3`) and coordinate
   partial derivatives $\partial_{z_k}, \partial_{\underline{t}_\mu}$ on
   $(\mathrm{Fin}\, n \to \mathbb{C}) \times (\mathrm{Fin}\, (n + 1) \to \mathbb{C})$
   (`TauCeti.partialDerivZCn1`, `TauCeti.partialDerivTBarCn1`).

## Main declarations

- `TauCeti.dirDeriv`, `TauCeti.iteratedDirDeriv`, `TauCeti.recenterGraphingFun`,
  `TauCeti.iteratedDirDeriv_recenterGraphingFun`.
- `TauCeti.dirZ`, `TauCeti.dirZBar`, `TauCeti.dirWBar`, `TauCeti.partialDerivC3`,
  `TauCeti.partialDerivC3_recenterGraphingFun`.
- `TauCeti.dirZCn1`, `TauCeti.dirTBarCn1`, `TauCeti.partialDerivZCn1`,
  `TauCeti.partialDerivTBarCn1`, `TauCeti.partialDerivZCn1_partialDerivTBarCn1_comm`,
  `TauCeti.differentiableAt_fst_apply_cn1`, `TauCeti.differentiableAt_snd_apply_cn1`.
-/

namespace TauCeti

@[expose] public section

section DirDeriv

open Filter ContinuousLinearMap
open scoped Topology ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

variable (𝕜) in
/-- Directional derivative $\mathrm{D}f(x)(v)$ of $f : E \to F$ along $v \in E$ at $x \in E$. -/
noncomputable def dirDeriv (v : E) (f : E → F) (x : E) : F :=
  fderiv 𝕜 f x v

lemma dirDeriv_def (v : E) (f : E → F) (x : E) :
    dirDeriv 𝕜 v f x = fderiv 𝕜 f x v :=
  rfl

lemma dirDeriv_of_hasFDerivAt {f : E → F} {f' : E →L[𝕜] F} {x : E}
    (hf : HasFDerivAt f f' x) (v : E) :
    dirDeriv 𝕜 v f x = f' v := by
  rw [dirDeriv_def, hf.fderiv]

lemma dirDeriv_eventuallyEq {f g : E → F} {x : E} (h : f =ᶠ[𝓝 x] g) (v : E) :
    dirDeriv 𝕜 v f =ᶠ[𝓝 x] dirDeriv 𝕜 v g :=
  h.fderiv.mono fun _ hy ↦ by rw [dirDeriv_def, dirDeriv_def, hy]

lemma dirDeriv_eventuallyEq_eq {f g : E → F} {x : E} (h : f =ᶠ[𝓝 x] g) (v : E) :
    dirDeriv 𝕜 v f x = dirDeriv 𝕜 v g x := by
  rw [dirDeriv_def, dirDeriv_def, h.fderiv_eq]

@[simp]
lemma dirDeriv_zero_dir (f : E → F) (x : E) :
    dirDeriv 𝕜 (0 : E) f x = 0 := by
  simp [dirDeriv_def]

@[simp]
lemma dirDeriv_zero (v : E) (x : E) :
    dirDeriv 𝕜 v (0 : E → F) x = 0 := by
  simp [dirDeriv_def]

@[simp]
lemma dirDeriv_const (v : E) (c : F) (x : E) :
    dirDeriv 𝕜 v (fun _ ↦ c) x = 0 := by
  simp [dirDeriv_def]

@[simp]
lemma dirDeriv_clm (L : E →L[𝕜] F) (v : E) (x : E) :
    dirDeriv 𝕜 v L x = L v := by
  rw [dirDeriv_def, L.fderiv]

lemma dirDeriv_add (v : E) {f g : E → F} {x : E}
    (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x) :
    dirDeriv 𝕜 v (fun y ↦ f y + g y) x = dirDeriv 𝕜 v f x + dirDeriv 𝕜 v g x := by
  simp [dirDeriv_def, fderiv_fun_add hf hg]

lemma dirDeriv_sub (v : E) {f g : E → F} {x : E}
    (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x) :
    dirDeriv 𝕜 v (fun y ↦ f y - g y) x = dirDeriv 𝕜 v f x - dirDeriv 𝕜 v g x := by
  simp [dirDeriv_def, fderiv_fun_sub hf hg]

@[simp]
lemma dirDeriv_neg (v : E) (f : E → F) (x : E) :
    dirDeriv 𝕜 v (fun y ↦ -f y) x = -dirDeriv 𝕜 v f x := by
  simp [dirDeriv_def]

@[simp]
lemma dirDeriv_add_const (v : E) (f : E → F) (c : F) (x : E) :
    dirDeriv 𝕜 v (fun y ↦ f y + c) x = dirDeriv 𝕜 v f x := by
  simp [dirDeriv_def, fderiv_add_const]

@[simp]
lemma dirDeriv_sub_const (v : E) (f : E → F) (c : F) (x : E) :
    dirDeriv 𝕜 v (fun y ↦ f y - c) x = dirDeriv 𝕜 v f x := by
  simp [dirDeriv_def, fderiv_sub_const]

lemma dirDeriv_mul {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra 𝕜 𝔸] (v : E)
    {f g : E → 𝔸} {x : E} (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x) :
    dirDeriv 𝕜 v (fun y ↦ f y * g y) x =
      dirDeriv 𝕜 v f x * g x + f x * dirDeriv 𝕜 v g x := by
  rw [dirDeriv_def, fderiv_fun_mul hf hg]
  simp [dirDeriv_def, mul_comm, add_comm]

lemma dirDeriv_const_mul {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra 𝕜 𝔸] (v : E) (c : 𝔸)
    {f : E → 𝔸} {x : E} (hf : DifferentiableAt 𝕜 f x) :
    dirDeriv 𝕜 v (fun y ↦ c * f y) x = c * dirDeriv 𝕜 v f x := by
  simp [dirDeriv_def, fderiv_const_mul hf]

lemma dirDeriv_pow {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra 𝕜 𝔸] (v : E)
    {f : E → 𝔸} {x : E} (hf : DifferentiableAt 𝕜 f x) (n : ℕ) :
    dirDeriv 𝕜 v (fun y ↦ f y ^ n) x = n * f x ^ (n - 1) * dirDeriv 𝕜 v f x := by
  rw [dirDeriv_def, fderiv_fun_pow n hf]
  simp [dirDeriv_def]

lemma dirDeriv_inv (v : E) {g : E → 𝕜} {x : E}
    (hg : DifferentiableAt 𝕜 g x) (hgx : g x ≠ 0) :
    dirDeriv 𝕜 v (fun y ↦ (g y)⁻¹) x = -dirDeriv 𝕜 v g x / g x ^ 2 := by
  have hcomp : HasFDerivAt (fun y ↦ (g y)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton 𝕜 (-(g x ^ 2)⁻¹)).comp (fderiv 𝕜 g x)) x :=
    (hasFDerivAt_inv hgx).comp x hg.hasFDerivAt
  rw [dirDeriv_of_hasFDerivAt hcomp]
  simp [dirDeriv_def, div_eq_mul_inv, mul_comm]

lemma dirDeriv_div (v : E) {f g : E → 𝕜} {x : E}
    (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x) (hgx : g x ≠ 0) :
    dirDeriv 𝕜 v (fun y ↦ f y / g y) x =
      (dirDeriv 𝕜 v f x * g x - f x * dirDeriv 𝕜 v g x) / g x ^ 2 := by
  have hdiv : (fun y ↦ f y / g y) = fun y ↦ f y * (g y)⁻¹ :=
    funext fun y ↦ div_eq_mul_inv (f y) (g y)
  rw [hdiv, dirDeriv_mul v hf (hg.fun_inv hgx), dirDeriv_inv v hg hgx]
  have hgx2 : g x ^ 2 ≠ 0 := pow_ne_zero 2 hgx
  field_simp [hgx, hgx2]
  ring

lemma dirDeriv_finset_sum {ι : Type*} (v : E) (s : Finset ι) {f : ι → E → F} {x : E}
    (hf : ∀ i ∈ s, DifferentiableAt 𝕜 (f i) x) :
    dirDeriv 𝕜 v (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, dirDeriv 𝕜 v (f i) x := by
  rw [dirDeriv_def, fderiv_fun_sum hf, sum_apply]
  rfl

lemma dirDeriv_finset_sum_mul {ι : Type*} {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra 𝕜 𝔸]
    (v : E) (s : Finset ι) {f g : ι → E → 𝔸} {x : E}
    (hf : ∀ i ∈ s, DifferentiableAt 𝕜 (f i) x) (hg : ∀ i ∈ s, DifferentiableAt 𝕜 (g i) x) :
    dirDeriv 𝕜 v (fun y ↦ ∑ i ∈ s, f i y * g i y) x =
      ∑ i ∈ s, (dirDeriv 𝕜 v (f i) x * g i x + f i x * dirDeriv 𝕜 v (g i) x) := by
  rw [dirDeriv_finset_sum v s (fun i hi ↦ (hf i hi).fun_mul (hg i hi))]
  exact Finset.sum_congr rfl fun i hi ↦ dirDeriv_mul v (hf i hi) (hg i hi)

lemma dirDeriv_comp_add_right (v : E) (f : E → F) (p x : E) :
    dirDeriv 𝕜 v (fun y ↦ f (y + p)) x = dirDeriv 𝕜 v f (x + p) := by
  simp [dirDeriv_def, fderiv_comp_add_right]

@[fun_prop]
lemma analyticAt_dirDeriv [CompleteSpace F] {f : E → F} {x : E}
    (hf : AnalyticAt 𝕜 f x) (v : E) :
    AnalyticAt 𝕜 (dirDeriv 𝕜 v f) x :=
  (ContinuousLinearMap.apply 𝕜 F v).analyticAt _ |>.comp hf.fderiv

@[fun_prop]
lemma analyticOnNhd_dirDeriv [CompleteSpace F] {f : E → F} {U : Set E}
    (hf : AnalyticOnNhd 𝕜 f U) (v : E) :
    AnalyticOnNhd 𝕜 (dirDeriv 𝕜 v f) U :=
  fun _ hx ↦ analyticAt_dirDeriv (hf _ hx) v

private lemma dirDeriv_dirDeriv_eq_fderiv_fderiv {f : E → F} {x : E}
    (hf : DifferentiableAt 𝕜 (fderiv 𝕜 f) x) (v w : E) :
    dirDeriv 𝕜 v (dirDeriv 𝕜 w f) x = fderiv 𝕜 (fderiv 𝕜 f) x v w := by
  have hcomp : HasFDerivAt (dirDeriv 𝕜 w f)
      ((ContinuousLinearMap.apply 𝕜 F w).comp (fderiv 𝕜 (fderiv 𝕜 f) x)) x :=
    (ContinuousLinearMap.apply 𝕜 F w).hasFDerivAt.comp x hf.hasFDerivAt
  rw [dirDeriv_of_hasFDerivAt hcomp]
  rfl

/-- Mixed directional derivatives commute at any point where $f : E \to F$ is analytic with $F$
complete. -/
lemma dirDeriv_comm_of_analyticAt [CompleteSpace F] {f : E → F} {x : E}
    (hf : AnalyticAt 𝕜 f x) (v w : E) :
    dirDeriv 𝕜 v (dirDeriv 𝕜 w f) x = dirDeriv 𝕜 w (dirDeriv 𝕜 v f) x := by
  have hc : ContDiffAt 𝕜 ω f x := hf.contDiffAt
  have hdiff : DifferentiableAt 𝕜 (fderiv 𝕜 f) x :=
    (hc.fderiv_right le_top).differentiableAt one_ne_zero
  rw [dirDeriv_dirDeriv_eq_fderiv_fderiv hdiff, dirDeriv_dirDeriv_eq_fderiv_fderiv hdiff]
  exact (hc.isSymmSndFDerivAt le_top).eq v w

end DirDeriv

section IteratedDirDeriv

open Filter
open scoped Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

variable (𝕜) in
/-- Iterated directional derivative $D_{v_1} \cdots D_{v_m} f$ along a list of direction vectors
$l = [v_1, \dots, v_m]$ in $E$. -/
noncomputable def iteratedDirDeriv : List E → (E → F) → (E → F)
  | [], f => f
  | v :: l, f => dirDeriv 𝕜 v (iteratedDirDeriv l f)

@[simp]
lemma iteratedDirDeriv_nil (f : E → F) :
    iteratedDirDeriv 𝕜 [] f = f := rfl

@[simp]
lemma iteratedDirDeriv_cons (v : E) (l : List E) (f : E → F) :
    iteratedDirDeriv 𝕜 (v :: l) f = dirDeriv 𝕜 v (iteratedDirDeriv 𝕜 l f) := rfl

lemma iteratedDirDeriv_add_const_of_ne_nil {l : List E} (hl : l ≠ [])
    (f : E → F) (c : F) (x : E) :
    iteratedDirDeriv 𝕜 l (fun y ↦ f y + c) x = iteratedDirDeriv 𝕜 l f x := by
  induction l generalizing x with
  | nil => contradiction
  | cons v l ih =>
    rcases eq_or_ne l [] with rfl | hl'
    · simp
    · rw [iteratedDirDeriv_cons, funext (ih hl')]
      rfl

lemma iteratedDirDeriv_sub_const_of_ne_nil {l : List E} (hl : l ≠ [])
    (f : E → F) (c : F) (x : E) :
    iteratedDirDeriv 𝕜 l (fun y ↦ f y - c) x = iteratedDirDeriv 𝕜 l f x := by
  simp only [sub_eq_add_neg]
  exact iteratedDirDeriv_add_const_of_ne_nil hl f (-c) x

lemma iteratedDirDeriv_comp_add_right (l : List E) (f : E → F) (p x : E) :
    iteratedDirDeriv 𝕜 l (fun y ↦ f (y + p)) x = iteratedDirDeriv 𝕜 l f (x + p) := by
  induction l generalizing x with
  | nil => rfl
  | cons v l ih =>
    have hfun : iteratedDirDeriv 𝕜 l (fun y ↦ f (y + p)) =
        fun y ↦ iteratedDirDeriv 𝕜 l f (y + p) := funext ih
    rw [iteratedDirDeriv_cons, hfun, dirDeriv_comp_add_right, iteratedDirDeriv_cons]

lemma iteratedDirDeriv_eventuallyEq {f g : E → F} {x : E} (h : f =ᶠ[𝓝 x] g) (l : List E) :
    iteratedDirDeriv 𝕜 l f =ᶠ[𝓝 x] iteratedDirDeriv 𝕜 l g := by
  induction l with
  | nil => exact h
  | cons v l ih => exact dirDeriv_eventuallyEq ih v

lemma analyticAt_iteratedDirDeriv [CompleteSpace F] {f : E → F} {x : E}
    (hf : AnalyticAt 𝕜 f x) (l : List E) :
    AnalyticAt 𝕜 (iteratedDirDeriv 𝕜 l f) x := by
  induction l generalizing x with
  | nil => exact hf
  | cons v l ih =>
    obtain ⟨U, hU, hUx⟩ := hf.exists_mem_nhds_analyticOnNhd
    obtain ⟨V, hVU, _, hxV⟩ := mem_nhds_iff.mp hU
    exact analyticOnNhd_dirDeriv (fun y hy ↦ ih (hUx y (hVU hy))) v x hxV

lemma analyticOnNhd_iteratedDirDeriv [CompleteSpace F] {f : E → F} {U : Set E}
    (hf : AnalyticOnNhd 𝕜 f U) (l : List E) :
    AnalyticOnNhd 𝕜 (iteratedDirDeriv 𝕜 l f) U :=
  fun _ hx ↦ analyticAt_iteratedDirDeriv (hf _ hx) l

lemma iteratedDirDeriv_perm_of_analyticAt [CompleteSpace F] {f : E → F} {x : E}
    (hf : AnalyticAt 𝕜 f x) {l₁ l₂ : List E} (hperm : l₁.Perm l₂) :
    iteratedDirDeriv 𝕜 l₁ f x = iteratedDirDeriv 𝕜 l₂ f x := by
  induction hperm generalizing x with
  | nil => rfl
  | @cons v l₁' l₂' _ ih =>
    obtain ⟨U, hU, hUx⟩ := hf.exists_mem_nhds_analyticOnNhd
    have heq : iteratedDirDeriv 𝕜 l₁' f =ᶠ[𝓝 x] iteratedDirDeriv 𝕜 l₂' f := by
      filter_upwards [hU] with y hy using ih (hUx y hy)
    exact dirDeriv_eventuallyEq_eq heq v
  | swap v w l =>
    exact dirDeriv_comm_of_analyticAt (analyticAt_iteratedDirDeriv hf l) w v
  | trans _ _ ih₁ ih₂ =>
    exact (ih₁ hf).trans (ih₂ hf)

end IteratedDirDeriv

section RecenterGraphingFun

/-- Recentered graphing function $\Theta_{[p]}(x) = \Theta(x + p) - \Theta(p)$ shifting $p$ to the
origin. -/
def recenterGraphingFun {E F : Type*} [Add E] [Sub F] (Θ : E → F) (p : E) (x : E) : F :=
  Θ (x + p) - Θ p

lemma recenterGraphingFun_def {E F : Type*} [Add E] [Sub F] (Θ : E → F) (p x : E) :
    recenterGraphingFun Θ p x = Θ (x + p) - Θ p := rfl

@[simp]
lemma recenterGraphingFun_zero {E F : Type*} [AddZeroClass E] [AddGroup F] (Θ : E → F) (p : E) :
    recenterGraphingFun Θ p 0 = 0 := by
  simp [recenterGraphingFun]

section Normed

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

lemma analyticAt_recenterGraphingFun {Θ : E → F} {p x : E} (hΘ : AnalyticAt 𝕜 Θ (x + p)) :
    AnalyticAt 𝕜 (recenterGraphingFun Θ p) x :=
  (hΘ.comp_of_eq (analyticAt_id.add analyticAt_const) rfl).sub analyticAt_const

@[simp]
lemma dirDeriv_recenterGraphingFun (v : E) (Θ : E → F) (p x : E) :
    dirDeriv 𝕜 v (recenterGraphingFun Θ p) x = dirDeriv 𝕜 v Θ (x + p) := by
  change dirDeriv 𝕜 v (fun y ↦ Θ (y + p) - Θ p) x = dirDeriv 𝕜 v Θ (x + p)
  rw [dirDeriv_sub_const, dirDeriv_comp_add_right]

/-- Positive-order iterated directional derivatives of `recenterGraphingFun Θ p` at $x$ coincide
with those of $\Theta$ at $x + p$. -/
theorem iteratedDirDeriv_recenterGraphingFun {l : List E} (hl : l ≠ [])
    (Θ : E → F) (p x : E) :
    iteratedDirDeriv 𝕜 l (recenterGraphingFun Θ p) x = iteratedDirDeriv 𝕜 l Θ (x + p) := by
  change iteratedDirDeriv 𝕜 l (fun y ↦ Θ (y + p) - Θ p) x = iteratedDirDeriv 𝕜 l Θ (x + p)
  rw [iteratedDirDeriv_sub_const_of_ne_nil hl, iteratedDirDeriv_comp_add_right]

end Normed

end RecenterGraphingFun

section PartialDerivC3

open scoped Topology

/-- Standard basis vector $(1, 0, 0)$ in $\mathbb{C} \times \mathbb{C} \times \mathbb{C}$. -/
def dirZ : ℂ × ℂ × ℂ := (1, 0, 0)

lemma dirZ_def : dirZ = (1, 0, 0) := rfl

/-- Standard basis vector $(0, 1, 0)$ in $\mathbb{C} \times \mathbb{C} \times \mathbb{C}$. -/
def dirZBar : ℂ × ℂ × ℂ := (0, 1, 0)

lemma dirZBar_def : dirZBar = (0, 1, 0) := rfl

/-- Standard basis vector $(0, 0, 1)$ in $\mathbb{C} \times \mathbb{C} \times \mathbb{C}$. -/
def dirWBar : ℂ × ℂ × ℂ := (0, 0, 1)

lemma dirWBar_def : dirWBar = (0, 0, 1) := rfl

/-- Direction list of $j$ copies of `dirZ`, $k$ copies of `dirZBar`, and $l$ copies of `dirWBar`. -/
def partialDerivC3Dirs (j k l : ℕ) : List (ℂ × ℂ × ℂ) :=
  List.replicate j dirZ ++ List.replicate k dirZBar ++ List.replicate l dirWBar

@[simp]
lemma length_partialDerivC3Dirs (j k l : ℕ) :
    (partialDerivC3Dirs j k l).length = j + k + l := by
  simp [partialDerivC3Dirs, Nat.add_assoc]

lemma partialDerivC3Dirs_ne_nil_of_pos {j k l : ℕ} (h : 1 ≤ j + k + l) :
    partialDerivC3Dirs j k l ≠ [] := by
  intro hnil
  have hlen := congr_arg List.length hnil
  simp only [length_partialDerivC3Dirs, List.length_nil] at hlen
  omega

/-- Mixed coordinate partial derivative $\Theta_{z^j \underline{z}^k \underline{w}^l}$ on
$\mathbb{C} \times \mathbb{C} \times \mathbb{C}$. -/
noncomputable def partialDerivC3 (j k l : ℕ) (Θ : ℂ × ℂ × ℂ → ℂ) : ℂ × ℂ × ℂ → ℂ :=
  iteratedDirDeriv ℂ (partialDerivC3Dirs j k l) Θ

lemma partialDerivC3_def (j k l : ℕ) (Θ : ℂ × ℂ × ℂ → ℂ) :
    partialDerivC3 j k l Θ = iteratedDirDeriv ℂ (partialDerivC3Dirs j k l) Θ := rfl

@[simp]
lemma partialDerivC3_zero_zero_zero (Θ : ℂ × ℂ × ℂ → ℂ) :
    partialDerivC3 0 0 0 Θ = Θ := rfl

lemma partialDerivC3_one_zero_zero_eq (Θ : ℂ × ℂ × ℂ → ℂ) :
    partialDerivC3 1 0 0 Θ = dirDeriv ℂ dirZ Θ := rfl

lemma partialDerivC3_zero_one_zero_eq (Θ : ℂ × ℂ × ℂ → ℂ) :
    partialDerivC3 0 1 0 Θ = dirDeriv ℂ dirZBar Θ := rfl

lemma partialDerivC3_zero_zero_one_eq (Θ : ℂ × ℂ × ℂ → ℂ) :
    partialDerivC3 0 0 1 Θ = dirDeriv ℂ dirWBar Θ := rfl

lemma partialDerivC3_one_one_zero_eq (Θ : ℂ × ℂ × ℂ → ℂ) :
    partialDerivC3 1 1 0 Θ = dirDeriv ℂ dirZ (dirDeriv ℂ dirZBar Θ) := rfl

lemma partialDerivC3_one_zero_one_eq (Θ : ℂ × ℂ × ℂ → ℂ) :
    partialDerivC3 1 0 1 Θ = dirDeriv ℂ dirZ (dirDeriv ℂ dirWBar Θ) := rfl

lemma partialDerivC3_succ_z (j k l : ℕ) (Θ : ℂ × ℂ × ℂ → ℂ) :
    partialDerivC3 (j + 1) k l Θ = dirDeriv ℂ dirZ (partialDerivC3 j k l Θ) := by
  simp [partialDerivC3, partialDerivC3Dirs, List.replicate_succ]

lemma dirDeriv_dirZBar_partialDerivC3 {Θ : ℂ × ℂ × ℂ → ℂ} {x : ℂ × ℂ × ℂ}
    (hΘ : AnalyticAt ℂ Θ x) (j k l : ℕ) :
    dirDeriv ℂ dirZBar (partialDerivC3 j k l Θ) x = partialDerivC3 j (k + 1) l Θ x := by
  change iteratedDirDeriv ℂ (dirZBar :: partialDerivC3Dirs j k l) Θ x =
    iteratedDirDeriv ℂ (partialDerivC3Dirs j (k + 1) l) Θ x
  apply iteratedDirDeriv_perm_of_analyticAt hΘ
  simp only [partialDerivC3Dirs, List.replicate_succ]
  exact List.perm_middle.symm.append_right (List.replicate l dirWBar)

lemma dirDeriv_dirWBar_partialDerivC3 {Θ : ℂ × ℂ × ℂ → ℂ} {x : ℂ × ℂ × ℂ}
    (hΘ : AnalyticAt ℂ Θ x) (j k l : ℕ) :
    dirDeriv ℂ dirWBar (partialDerivC3 j k l Θ) x = partialDerivC3 j k (l + 1) Θ x := by
  change iteratedDirDeriv ℂ (dirWBar :: partialDerivC3Dirs j k l) Θ x =
    iteratedDirDeriv ℂ (partialDerivC3Dirs j k (l + 1)) Θ x
  apply iteratedDirDeriv_perm_of_analyticAt hΘ
  simp only [partialDerivC3Dirs, List.replicate_succ]
  exact List.perm_middle.symm

@[fun_prop]
lemma analyticAt_partialDerivC3 {Θ : ℂ × ℂ × ℂ → ℂ} {x : ℂ × ℂ × ℂ}
    (hΘ : AnalyticAt ℂ Θ x) (j k l : ℕ) :
    AnalyticAt ℂ (partialDerivC3 j k l Θ) x :=
  analyticAt_iteratedDirDeriv hΘ (partialDerivC3Dirs j k l)

@[fun_prop]
lemma analyticOnNhd_partialDerivC3 {Θ : ℂ × ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ × ℂ)}
    (hΘ : AnalyticOnNhd ℂ Θ U) (j k l : ℕ) :
    AnalyticOnNhd ℂ (partialDerivC3 j k l Θ) U :=
  analyticOnNhd_iteratedDirDeriv hΘ (partialDerivC3Dirs j k l)

lemma partialDerivC3_eventuallyEq {Θ₁ Θ₂ : ℂ × ℂ × ℂ → ℂ} {x : ℂ × ℂ × ℂ}
    (h : Θ₁ =ᶠ[𝓝 x] Θ₂) (j k l : ℕ) :
    partialDerivC3 j k l Θ₁ =ᶠ[𝓝 x] partialDerivC3 j k l Θ₂ :=
  iteratedDirDeriv_eventuallyEq h (partialDerivC3Dirs j k l)

@[simp]
lemma dirDeriv_fst_c3 (v x : ℂ × ℂ × ℂ) :
    dirDeriv ℂ v (fun y : ℂ × ℂ × ℂ ↦ y.1) x = v.1 :=
  dirDeriv_clm (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)) v x

@[simp]
lemma dirDeriv_snd_fst_c3 (v x : ℂ × ℂ × ℂ) :
    dirDeriv ℂ v (fun y : ℂ × ℂ × ℂ ↦ y.2.1) x = v.2.1 :=
  dirDeriv_clm
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))) v x

@[simp]
lemma dirDeriv_snd_snd_c3 (v x : ℂ × ℂ × ℂ) :
    dirDeriv ℂ v (fun y : ℂ × ℂ × ℂ ↦ y.2.2) x = v.2.2 :=
  dirDeriv_clm
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))) v x

lemma dirDeriv_fst_pow_c3 (v x : ℂ × ℂ × ℂ) (n : ℕ) :
    dirDeriv ℂ v (fun y : ℂ × ℂ × ℂ ↦ y.1 ^ n) x = n * x.1 ^ (n - 1) * v.1 := by
  rw [dirDeriv_pow v differentiableAt_fst n, dirDeriv_fst_c3]

lemma dirDeriv_snd_fst_pow_c3 (v x : ℂ × ℂ × ℂ) (n : ℕ) :
    dirDeriv ℂ v (fun y : ℂ × ℂ × ℂ ↦ y.2.1 ^ n) x = n * x.2.1 ^ (n - 1) * v.2.1 := by
  have h21 : DifferentiableAt ℂ (fun y : ℂ × ℂ × ℂ ↦ y.2.1) x :=
    differentiableAt_fst.comp x differentiableAt_snd
  rw [dirDeriv_pow v h21 n, dirDeriv_snd_fst_c3]

/-- Positive-order mixed partials on $\mathbb{C}^3$ are translation-invariant under recentering. -/
theorem partialDerivC3_recenterGraphingFun {j k l : ℕ} (h : 1 ≤ j + k + l)
    (Θ : ℂ × ℂ × ℂ → ℂ) (p x : ℂ × ℂ × ℂ) :
    partialDerivC3 j k l (recenterGraphingFun Θ p) x = partialDerivC3 j k l Θ (x + p) :=
  iteratedDirDeriv_recenterGraphingFun (partialDerivC3Dirs_ne_nil_of_pos h) Θ p x

end PartialDerivC3

section PartialDerivCn1

open ContinuousLinearMap
open scoped Topology

variable {n : ℕ}

/-- $k$-th unit coordinate vector $(e_k, 0)$ in the $z$-variables of
$(\mathrm{Fin}\, n \to \mathbb{C}) \times (\mathrm{Fin}\, (n + 1) \to \mathbb{C})$. -/
def dirZCn1 (k : Fin n) : (Fin n → ℂ) × (Fin (n + 1) → ℂ) := (Pi.single k 1, 0)

lemma dirZCn1_def (k : Fin n) :
    dirZCn1 k = (Pi.single (M := fun _ ↦ ℂ) k 1, (0 : Fin (n + 1) → ℂ)) := rfl

@[simp]
lemma dirZCn1_fst (k j : Fin n) :
    (dirZCn1 k).1 j = Pi.single (M := fun _ ↦ ℂ) k 1 j := rfl

@[simp]
lemma dirZCn1_snd (k : Fin n) (μ : Fin (n + 1)) : (dirZCn1 k).2 μ = 0 := rfl

/-- $\mu$-th unit coordinate vector $(0, e_\mu)$ in the $\underline{t}$-variables of
$(\mathrm{Fin}\, n \to \mathbb{C}) \times (\mathrm{Fin}\, (n + 1) \to \mathbb{C})$. -/
def dirTBarCn1 (μ : Fin (n + 1)) : (Fin n → ℂ) × (Fin (n + 1) → ℂ) := (0, Pi.single μ 1)

lemma dirTBarCn1_def (μ : Fin (n + 1)) :
    dirTBarCn1 μ = ((0 : Fin n → ℂ), Pi.single (M := fun _ ↦ ℂ) μ 1) := rfl

@[simp]
lemma dirTBarCn1_fst (μ : Fin (n + 1)) (j : Fin n) : (dirTBarCn1 μ).1 j = 0 := rfl

@[simp]
lemma dirTBarCn1_snd (μ ν : Fin (n + 1)) :
    (dirTBarCn1 μ).2 ν = Pi.single (M := fun _ ↦ ℂ) μ 1 ν := rfl

/-- Partial derivative operator $\partial_{z_k}$ along `dirZCn1 k`. -/
noncomputable def partialDerivZCn1 (k : Fin n) (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ) :
    (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ := dirDeriv ℂ (dirZCn1 k) Θ

/-- Partial derivative operator $\partial_{\underline{t}_\mu}$ along `dirTBarCn1 μ`. -/
noncomputable def partialDerivTBarCn1 (μ : Fin (n + 1))
    (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ) :
    (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ := dirDeriv ℂ (dirTBarCn1 μ) Θ

lemma partialDerivZCn1_def (k : Fin n) (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ) :
    partialDerivZCn1 k Θ = dirDeriv ℂ (dirZCn1 k) Θ := rfl

lemma partialDerivTBarCn1_def (μ : Fin (n + 1)) (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ) :
    partialDerivTBarCn1 μ Θ = dirDeriv ℂ (dirTBarCn1 μ) Θ := rfl

private noncomputable def projFstCn1 (j : Fin n) : ((Fin n → ℂ) × (Fin (n + 1) → ℂ)) →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).comp
    (ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin (n + 1) → ℂ))

private noncomputable def projSndCn1 (ν : Fin (n + 1)) :
    ((Fin n → ℂ) × (Fin (n + 1) → ℂ)) →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) ↦ ℂ) ν).comp
    (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fin (n + 1) → ℂ))

/-- Complex differentiability of the $j$-th $z$-coordinate projection on
$(\mathrm{Fin}\, n \to \mathbb{C}) \times (\mathrm{Fin}\, (n + 1) \to \mathbb{C})$. -/
@[fun_prop]
lemma differentiableAt_fst_apply_cn1 (j : Fin n) (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    DifferentiableAt ℂ (fun q : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ q.1 j) x :=
  (projFstCn1 j).differentiableAt

/-- Complex differentiability of the $\nu$-th $\underline{t}$-coordinate projection on
$(\mathrm{Fin}\, n \to \mathbb{C}) \times (\mathrm{Fin}\, (n + 1) \to \mathbb{C})$. -/
@[fun_prop]
lemma differentiableAt_snd_apply_cn1 (ν : Fin (n + 1)) (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    DifferentiableAt ℂ (fun q : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ q.2 ν) x :=
  (projSndCn1 ν).differentiableAt

@[simp]
lemma dirDeriv_fst_apply_cn1 (j : Fin n) (v x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    dirDeriv ℂ v (fun q : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ q.1 j) x = v.1 j :=
  dirDeriv_clm (projFstCn1 j) v x

@[simp]
lemma dirDeriv_snd_apply_cn1 (ν : Fin (n + 1)) (v x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    dirDeriv ℂ v (fun q : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ q.2 ν) x = v.2 ν :=
  dirDeriv_clm (projSndCn1 ν) v x

@[simp]
lemma dirDeriv_fst_sq_cn1 (j : Fin n) (v x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    dirDeriv ℂ v (fun q : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ q.1 j ^ 2) x = 2 * x.1 j * v.1 j := by
  rw [dirDeriv_pow v (differentiableAt_fst_apply_cn1 j x) 2, dirDeriv_fst_apply_cn1]; simp

@[simp]
lemma dirDeriv_snd_sq_cn1 (ν : Fin (n + 1)) (v x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    dirDeriv ℂ v (fun q : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ q.2 ν ^ 2) x = 2 * x.2 ν * v.2 ν := by
  rw [dirDeriv_pow v (differentiableAt_snd_apply_cn1 ν x) 2, dirDeriv_snd_apply_cn1]; simp

@[fun_prop]
lemma analyticAt_partialDerivZCn1 {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    {x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)} (hΘ : AnalyticAt ℂ Θ x) (k : Fin n) :
    AnalyticAt ℂ (partialDerivZCn1 k Θ) x :=
  analyticAt_dirDeriv hΘ (dirZCn1 k)

@[fun_prop]
lemma analyticAt_partialDerivTBarCn1 {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    {x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)} (hΘ : AnalyticAt ℂ Θ x) (μ : Fin (n + 1)) :
    AnalyticAt ℂ (partialDerivTBarCn1 μ Θ) x :=
  analyticAt_dirDeriv hΘ (dirTBarCn1 μ)

@[fun_prop]
lemma analyticOnNhd_partialDerivZCn1 {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    {U : Set ((Fin n → ℂ) × (Fin (n + 1) → ℂ))} (hΘ : AnalyticOnNhd ℂ Θ U) (k : Fin n) :
    AnalyticOnNhd ℂ (partialDerivZCn1 k Θ) U :=
  analyticOnNhd_dirDeriv hΘ (dirZCn1 k)

@[fun_prop]
lemma analyticOnNhd_partialDerivTBarCn1 {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    {U : Set ((Fin n → ℂ) × (Fin (n + 1) → ℂ))} (hΘ : AnalyticOnNhd ℂ Θ U) (μ : Fin (n + 1)) :
    AnalyticOnNhd ℂ (partialDerivTBarCn1 μ Θ) U :=
  analyticOnNhd_dirDeriv hΘ (dirTBarCn1 μ)

/-- Mixed coordinate partial derivatives $\partial_{z_k}$ and $\partial_{\underline{t}_\mu}$ commute
at any point where $\Theta$ is complex-analytic. -/
theorem partialDerivZCn1_partialDerivTBarCn1_comm {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    {x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)} (hΘ : AnalyticAt ℂ Θ x) (k : Fin n) (μ : Fin (n + 1)) :
    partialDerivZCn1 k (partialDerivTBarCn1 μ Θ) x =
      partialDerivTBarCn1 μ (partialDerivZCn1 k Θ) x :=
  dirDeriv_comm_of_analyticAt hΘ (dirZCn1 k) (dirTBarCn1 μ)

@[simp]
lemma partialDerivZCn1_recenterGraphingFun (k : Fin n)
    (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ) (p x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    partialDerivZCn1 k (recenterGraphingFun Θ p) x = partialDerivZCn1 k Θ (x + p) :=
  dirDeriv_recenterGraphingFun (dirZCn1 k) Θ p x

@[simp]
lemma partialDerivTBarCn1_recenterGraphingFun (μ : Fin (n + 1))
    (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ) (p x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    partialDerivTBarCn1 μ (recenterGraphingFun Θ p) x = partialDerivTBarCn1 μ Θ (x + p) :=
  dirDeriv_recenterGraphingFun (dirTBarCn1 μ) Θ p x

@[simp]
lemma partialDerivZCn1_partialDerivTBarCn1_recenterGraphingFun (k : Fin n) (μ : Fin (n + 1))
    (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ) (p x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    partialDerivZCn1 k (partialDerivTBarCn1 μ (recenterGraphingFun Θ p)) x =
      partialDerivZCn1 k (partialDerivTBarCn1 μ Θ) (x + p) := by
  have hfun : partialDerivTBarCn1 μ (recenterGraphingFun Θ p) =
      fun y ↦ partialDerivTBarCn1 μ Θ (y + p) :=
    funext (partialDerivTBarCn1_recenterGraphingFun μ Θ p)
  rw [partialDerivZCn1_def, hfun, dirDeriv_comp_add_right, ← partialDerivZCn1_def]

end PartialDerivCn1

end

end TauCeti
