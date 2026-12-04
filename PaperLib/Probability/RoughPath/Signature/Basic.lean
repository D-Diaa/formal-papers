module

public import PaperLib.LinearAlgebra.TensorAlgebra.InnerProduct
public import PaperLib.Probability.RoughPath.PVariation.Young
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import PaperLib.Analysis.ODE.Caratheodory
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Truncated Signatures of Bounded-Variation Paths: Picard Iteration and Chen's Relation

This module develops path concatenation, Sobolev $H^1$ regularity, the signature vector field,
Picard Young iterates, truncated signatures, exact levelwise stabilization, uniqueness of the linear
Young signature equation, and Chen's multiplicative relation on subintervals and concatenations:

1. **Path concatenation (`RoughPath.pathConcat`)**: concatenation $x \sqcup_{T_1} y$ at time
   $T_1 \in \mathbb{R}$, with continuity and bounded-variation preservation on $[0, T_1 + T_2]$.
2. **Sobolev $H^1$ paths (`RoughPath.IsSobolevH1On`)**: $L^2$-derivative Bochner integral predicate
   on $[s_0, t_0]$ with $L^1$ integrability, absolute continuity, bounded variation, finite
   $1$-variation, and almost-everywhere differentiability.
3. **Signature vector field, Picard Young iterates, and truncated signature
   (`RoughPath.sigFieldCLM`, `RoughPath.sigPicard`, `RoughPath.truncatedSignature`)**: continuous
   bilinear right-generator operator $F_{\mathrm{sig}}(X)(v) = X \otimes \iota_1(v)$, recursive
   Picard Young iterates $S_N^{(m)}(x)_{s, t}$, and the $N$-truncated signature
   $S_N(x)_{s, t} = S_N^{(N)}(x)_{s, t}$.
4. **Stabilization, uniqueness, and Chen's relation**: continuity and bounded variation of all
   Picard iterates, exact level-$j$ stabilization for $m \ge j$, the linear Young integral equation,
   uniqueness for arbitrary initial data $\xi_0$, and Chen's multiplicative identity on subintervals
   and path concatenations.

## Main declarations

- `RoughPath.pathConcat`, `RoughPath.pathConcat_def`, `RoughPath.pathConcat_apply_of_le`,
  `RoughPath.pathConcat_apply_of_gt`, `RoughPath.continuousOn_pathConcat`,
  `RoughPath.boundedVariationOn_pathConcat`.
- `RoughPath.IsSobolevH1On`, `RoughPath.isSobolevH1On_def`, `RoughPath.isSobolevH1On_iff`,
  `RoughPath.IsSobolevH1On.integrableOn`, `RoughPath.IsSobolevH1On.absolutelyContinuousOnInterval`,
  `RoughPath.IsSobolevH1On.boundedVariationOn`, `RoughPath.IsSobolevH1On.hasFinitePVariationOn_one`,
  `RoughPath.IsSobolevH1On.ae_hasDerivAt`.
- `RoughPath.sigFieldCLM`, `RoughPath.sigFieldCLM_def`, `RoughPath.sigFieldCLM_apply`,
  `RoughPath.sigPicard`, `RoughPath.sigPicard_def`, `RoughPath.sigPicard_zero`,
  `RoughPath.sigPicard_succ`, `RoughPath.truncatedSignature`, `RoughPath.truncatedSignature_def`,
  `RoughPath.truncatedSignature_zero`, `RoughPath.truncatedSignature_succ`.
- `RoughPath.exists_dyadic_step_lt`, `RoughPath.youngIntegral_zero_left`,
  `RoughPath.sewingMap_congr_dyadic`, `RoughPath.youngIntegral_congr_uIcc`,
  `RoughPath.map_youngIntegral_clm`, `RoughPath.continuousOn_and_pVar_one_youngIntegral`,
  `RoughPath.coeffCLM`, `RoughPath.coeffCLM_def`, `RoughPath.coeffCLM_apply`,
  `RoughPath.coeff_sigFieldCLM_zero`, `RoughPath.coeff_sigFieldCLM_succ`,
  `RoughPath.hasFinitePVariationOn_sigFieldCLM_comp`.
- `RoughPath.continuousOn_sigPicard`, `RoughPath.hasFinitePVariationOn_one_sigPicard`,
  `RoughPath.boundedVariationOn_sigPicard`, `RoughPath.coeff_sigPicard_eq_of_le`,
  `RoughPath.sigPicard_succ_eq_self`, `RoughPath.truncatedSignature_eq_one_add_youngIntegral`,
  `RoughPath.truncatedSignature_self`, `RoughPath.levelZero_truncatedSignature`,
  `RoughPath.continuousOn_truncatedSignature`, `RoughPath.boundedVariationOn_truncatedSignature`,
  `RoughPath.hasFinitePVariationOn_one_truncatedSignature`,
  `RoughPath.eqOn_truncatedSignature_of_youngIntegral_eq`,
  `RoughPath.truncatedSignature_mul_truncatedSignature`, `RoughPath.truncatedSignature_pathConcat`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace RoughPath

/-! ### 1. Path concatenation -/

section PathConcat

/-- Concatenation $x \sqcup_{T_1} y : \mathbb{R} \to E$ of two paths $x, y : \mathbb{R} \to E$ at
time $T_1 \in \mathbb{R}$, equal to $x(s)$ for $s \le T_1$ and $y(s - T_1) - y(0) + x(T_1)$ for
$s > T_1$. -/
noncomputable def pathConcat {E : Type*} [AddCommGroup E] (x y : ℝ → E) (T₁ s : ℝ) : E :=
  if s ≤ T₁ then x s else y (s - T₁) - y 0 + x T₁

/-- Explicit equational unfolding of `RoughPath.pathConcat`. -/
theorem pathConcat_def {E : Type*} [AddCommGroup E] (x y : ℝ → E) (T₁ : ℝ) :
    pathConcat x y T₁ = fun s ↦ if s ≤ T₁ then x s else y (s - T₁) - y 0 + x T₁ := rfl

@[simp, grind =]
theorem pathConcat_apply_of_le {E : Type*} [AddCommGroup E] (x y : ℝ → E) {T₁ s : ℝ}
    (hs : s ≤ T₁) : pathConcat x y T₁ s = x s :=
  ite_eq_left hs

@[simp, grind =]
theorem pathConcat_apply_of_gt {E : Type*} [AddCommGroup E] (x y : ℝ → E) {T₁ s : ℝ}
    (hs : T₁ < s) : pathConcat x y T₁ s = y (s - T₁) - y 0 + x T₁ :=
  ite_eq_right (not_le.mpr hs)

private lemma pathConcat_apply_of_ge {E : Type*} [AddCommGroup E] (x y : ℝ → E) {T₁ s : ℝ}
    (hs : T₁ ≤ s) : pathConcat x y T₁ s = y (s - T₁) - y 0 + x T₁ := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · simp
  · exact pathConcat_apply_of_gt x y hlt

/-- Continuity of `RoughPath.pathConcat x y T₁` on $[0, T_1 + T_2]$ when $T_1, T_2 \ge 0$ and
$x, y$ are continuous on $[0, T_1]$ and $[0, T_2]$ respectively. -/
theorem continuousOn_pathConcat {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [IsTopologicalAddGroup E] {x y : ℝ → E} {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (hx : ContinuousOn x (Icc 0 T₁)) (hy : ContinuousOn y (Icc 0 T₂)) :
    ContinuousOn (pathConcat x y T₁) (Icc 0 (T₁ + T₂)) := by
  have hunion : Icc 0 T₁ ∪ Icc T₁ (T₁ + T₂) = Icc 0 (T₁ + T₂) :=
    Icc_union_Icc_eq_Icc hT₁ (by linarith)
  have hcont₁ : ContinuousOn (pathConcat x y T₁) (Icc 0 T₁) :=
    hx.congr fun s hs ↦ pathConcat_apply_of_le x y hs.2
  have hshift : ContinuousOn (fun s ↦ y (s - T₁) - y 0 + x T₁) (Icc T₁ (T₁ + T₂)) :=
    ((hy.comp (continuousOn_id.sub continuousOn_const) fun s hs ↦
      ⟨by change (0 : ℝ) ≤ s - T₁; linarith [hs.1],
       by change s - T₁ ≤ T₂; linarith [hs.2]⟩).sub continuousOn_const).add continuousOn_const
  have hcont₂ : ContinuousOn (pathConcat x y T₁) (Icc T₁ (T₁ + T₂)) :=
    hshift.congr fun s hs ↦ pathConcat_apply_of_ge x y hs.1
  rw [← hunion]
  intro s _
  rw [continuousWithinAt_union]
  refine ⟨?_, ?_⟩
  · by_cases hs₁ : s ∈ Icc 0 T₁
    · exact hcont₁ s hs₁
    · exact continuousWithinAt_of_notMem_closure fun hcl ↦ hs₁ (isClosed_Icc.closure_subset hcl)
  · by_cases hs₂ : s ∈ Icc T₁ (T₁ + T₂)
    · exact hcont₂ s hs₂
    · exact continuousWithinAt_of_notMem_closure fun hcl ↦ hs₂ (isClosed_Icc.closure_subset hcl)

/-- Bounded variation of `RoughPath.pathConcat x y T₁` on $[0, T_1 + T_2]$ when $T_1, T_2 \ge 0$
and $x, y$ have bounded variation on $[0, T_1]$ and $[0, T_2]$ respectively. -/
theorem boundedVariationOn_pathConcat {E : Type*} [NormedAddCommGroup E] {x y : ℝ → E}
    {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (hx : BoundedVariationOn x (Icc 0 T₁)) (hy : BoundedVariationOn y (Icc 0 T₂)) :
    BoundedVariationOn (pathConcat x y T₁) (Icc 0 (T₁ + T₂)) := by
  rw [← hasFinitePVariationOn_one_iff] at hx hy ⊢
  have h₁ : HasFinitePVariationOn 1 (pathConcat x y T₁) (Icc 0 T₁) :=
    hx.congr fun s hs ↦ (pathConcat_apply_of_le x y hs.2).symm
  have h₂_shift : HasFinitePVariationOn 1 (fun s ↦ y (s - T₁)) (Icc T₁ (T₁ + T₂)) := by
    rw [hasFinitePVariationOn_iff] at hy ⊢
    refine ne_top_of_le_ne_top hy ?_
    exact ePVariationOn.comp_le_of_monotoneOn (p := 1) y (s := Icc 0 T₂) (t := Icc T₁ (T₁ + T₂))
      (fun s ↦ s - T₁) (fun _ _ _ _ hab ↦ sub_le_sub_right hab T₁)
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h₂ : HasFinitePVariationOn 1 (pathConcat x y T₁) (Icc T₁ (T₁ + T₂)) :=
    (h₂_shift.add_const (x T₁ - y 0)).congr fun s hs ↦ by
      rw [pathConcat_apply_of_ge x y hs.1]; abel_nf
  rw [hasFinitePVariationOn_iff] at h₁ h₂ ⊢
  have hle : ePVariationOn 1 (pathConcat x y T₁) (Icc 0 (T₁ + T₂)) ≤
      ePVariationOn 1 (pathConcat x y T₁) (Icc 0 T₁) +
        ePVariationOn 1 (pathConcat x y T₁) (Icc T₁ (T₁ + T₂)) := by
    rw [ePVariationOn_one, ePVariationOn_one, ePVariationOn_one]
    have hsum := eVariationOn.Icc_add_Icc (pathConcat x y T₁) (s := univ) hT₁
      (by linarith : T₁ ≤ T₁ + T₂) (mem_univ _)
    simpa only [univ_inter] using hsum.symm.le
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩) hle

end PathConcat

/-! ### 2. Sobolev $H^1$ paths -/

section SobolevH1

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Sobolev $H^1([s_0, t_0], F)$ predicate for a path $x : \mathbb{R} \to F$ with Bochner
derivative $a : \mathbb{R} \to F$: $s_0 \le t_0$, $x$ is continuous on $[s_0, t_0]$,
$a \in L^2([s_0, t_0], F)$, and $x(t) = x(s_0) + \int_{s_0}^t a(r)\,\mathrm{d}r$ for all
$t \in [s_0, t_0]$. -/
def IsSobolevH1On (x a : ℝ → F) (s₀ t₀ : ℝ) : Prop :=
  s₀ ≤ t₀ ∧ ContinuousOn x (Icc s₀ t₀) ∧ MemLp a 2 (volume.restrict (Icc s₀ t₀)) ∧
    ∀ t ∈ Icc s₀ t₀, x t = x s₀ + ∫ r in s₀..t, a r

/-- Explicit equational unfolding of `RoughPath.IsSobolevH1On`. -/
theorem isSobolevH1On_def (x a : ℝ → F) (s₀ t₀ : ℝ) :
    IsSobolevH1On x a s₀ t₀ =
      (s₀ ≤ t₀ ∧ ContinuousOn x (Icc s₀ t₀) ∧ MemLp a 2 (volume.restrict (Icc s₀ t₀)) ∧
        ∀ t ∈ Icc s₀ t₀, x t = x s₀ + ∫ r in s₀..t, a r) := rfl

@[simp, grind =]
theorem isSobolevH1On_iff {x a : ℝ → F} {s₀ t₀ : ℝ} :
    IsSobolevH1On x a s₀ t₀ ↔
      s₀ ≤ t₀ ∧ ContinuousOn x (Icc s₀ t₀) ∧ MemLp a 2 (volume.restrict (Icc s₀ t₀)) ∧
        ∀ t ∈ Icc s₀ t₀, x t = x s₀ + ∫ r in s₀..t, a r := Iff.rfl

/-- Endpoint ordering $s_0 \le t_0$ extracted from `IsSobolevH1On x a s₀ t₀`. -/
theorem IsSobolevH1On.le {x a : ℝ → F} {s₀ t₀ : ℝ} (h : IsSobolevH1On x a s₀ t₀) : s₀ ≤ t₀ := h.1

/-- Continuity of $x$ on $[s_0, t_0]$ extracted from `IsSobolevH1On x a s₀ t₀`. -/
theorem IsSobolevH1On.continuousOn {x a : ℝ → F} {s₀ t₀ : ℝ} (h : IsSobolevH1On x a s₀ t₀) :
    ContinuousOn x (Icc s₀ t₀) := h.2.1

/-- $L^2([s_0, t_0], F)$ membership of the derivative $a$ extracted from
`IsSobolevH1On x a s₀ t₀`. -/
theorem IsSobolevH1On.memLp {x a : ℝ → F} {s₀ t₀ : ℝ} (h : IsSobolevH1On x a s₀ t₀) :
    MemLp a 2 (volume.restrict (Icc s₀ t₀)) := h.2.2.1

/-- Bochner integral representation $x(t) = x(s_0) + \int_{s_0}^t a(r)\,\mathrm{d}r$ extracted from
`IsSobolevH1On x a s₀ t₀`. -/
theorem IsSobolevH1On.eq_add_intervalIntegral {x a : ℝ → F} {s₀ t₀ : ℝ}
    (h : IsSobolevH1On x a s₀ t₀) : ∀ t ∈ Icc s₀ t₀, x t = x s₀ + ∫ r in s₀..t, a r := h.2.2.2

/-- Every $H^1$ derivative $a \in L^2([s_0, t_0], F)$ is Bochner integrable on $[s_0, t_0]$. -/
theorem IsSobolevH1On.integrableOn {x a : ℝ → F} {s₀ t₀ : ℝ} (h : IsSobolevH1On x a s₀ t₀) :
    IntegrableOn a (Icc s₀ t₀) volume := by
  let _ : Fact (volume (Icc s₀ t₀) < ⊤) := ⟨measure_Icc_lt_top⟩
  exact memLp_one_iff_integrable.mp (h.memLp.mono_exponent one_le_two)

/-- Every Sobolev path `IsSobolevH1On x a s₀ t₀` is absolutely continuous on $[s_0, t_0]$. -/
theorem IsSobolevH1On.absolutelyContinuousOnInterval {x a : ℝ → F} {s₀ t₀ : ℝ}
    (h : IsSobolevH1On x a s₀ t₀) : AbsolutelyContinuousOnInterval x s₀ t₀ := by
  have ha_int : IntervalIntegrable a volume s₀ t₀ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h.le).mpr h.integrableOn
  have hprim : AbsolutelyContinuousOnInterval (fun t ↦ x s₀ + ∫ r in s₀..t, a r) s₀ t₀ :=
    ((LipschitzWith.const (x s₀)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (ha_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)
  exact hprim.congr fun t ht ↦ (h.eq_add_intervalIntegral t (uIcc_of_le h.le ▸ ht)).symm

/-- Every Sobolev path `IsSobolevH1On x a s₀ t₀` has bounded variation on $[s_0, t_0]$. -/
theorem IsSobolevH1On.boundedVariationOn {x a : ℝ → F} {s₀ t₀ : ℝ}
    (h : IsSobolevH1On x a s₀ t₀) : BoundedVariationOn x (Icc s₀ t₀) := by
  simpa only [uIcc_of_le h.le] using h.absolutelyContinuousOnInterval.boundedVariationOn

/-- Every Sobolev path `IsSobolevH1On x a s₀ t₀` has finite $1$-variation on $[s_0, t_0]$. -/
theorem IsSobolevH1On.hasFinitePVariationOn_one {x a : ℝ → F} {s₀ t₀ : ℝ}
    (h : IsSobolevH1On x a s₀ t₀) : HasFinitePVariationOn 1 x (Icc s₀ t₀) :=
  (hasFinitePVariationOn_one_iff x (Icc s₀ t₀)).mpr h.boundedVariationOn

/-- Almost-everywhere Fréchet/time derivative `HasDerivAt x (a t) t` on $[s_0, t_0]$ for a
Banach-space-valued Sobolev path `IsSobolevH1On x a s₀ t₀`. -/
theorem IsSobolevH1On.ae_hasDerivAt [CompleteSpace F] {x a : ℝ → F} {s₀ t₀ : ℝ}
    (h : IsSobolevH1On x a s₀ t₀) :
    ∀ᵐ t ∂volume.restrict (Icc s₀ t₀), HasDerivAt x (a t) t :=
  ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral h.le
    h.integrableOn).mpr h.eq_add_intervalIntegral).2

end SobolevH1

/-! ### 3. Signature vector field, Picard Young iterates, and truncated signature -/

section SignatureDefs

/-- Continuous linear signature vector-field operator
$F_{\mathrm{sig}} : T^{\le N}(E) \to \mathcal{L}(E, T^{\le N}(E))$ sending $X$ and $v$ to
$X \otimes \iota_1(v)$. -/
noncomputable def sigFieldCLM {ι : Type*} [Fintype ι] {N : ℕ} :
    TruncatedTensor ℝ ι N →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] TruncatedTensor ℝ ι N :=
  LinearMap.mkContinuous₂
    { toFun := fun X ↦
        { toFun := fun v ↦ X * TruncatedTensor.inclEuclideanCLM ι N v
          map_add' := fun _ _ ↦ by simp [mul_add]
          map_smul' := fun _ _ ↦ by simp }
      map_add' := fun _ _ ↦ by ext; simp [add_mul]
      map_smul' := fun _ _ ↦ by ext; simp }
    1 (fun X v ↦ by rw [one_mul]; exact TruncatedTensor.norm_mul_inclEuclideanCLM_le X v)

/-- Explicit equational unfolding of `RoughPath.sigFieldCLM`. -/
theorem sigFieldCLM_def {ι : Type*} [Fintype ι] {N : ℕ} :
    (sigFieldCLM (ι := ι) (N := N)) =
      LinearMap.mkContinuous₂
        { toFun := fun X ↦
            { toFun := fun v ↦ X * TruncatedTensor.inclEuclideanCLM ι N v
              map_add' := fun _ _ ↦ by simp [mul_add]
              map_smul' := fun _ _ ↦ by simp }
          map_add' := fun _ _ ↦ by ext; simp [add_mul]
          map_smul' := fun _ _ ↦ by ext; simp }
        1 (fun X v ↦ by rw [one_mul]; exact TruncatedTensor.norm_mul_inclEuclideanCLM_le X v) := rfl

@[simp, grind =]
theorem sigFieldCLM_apply {ι : Type*} [Fintype ι] {N : ℕ}
    (X : TruncatedTensor ℝ ι N) (v : EuclideanSpace ℝ ι) :
    sigFieldCLM X v = X * TruncatedTensor.inclLinearMap ℝ ι N (⇑v) := rfl

/-- Evaluation of `RoughPath.sigFieldCLM` in terms of `TruncatedTensor.inclEuclideanCLM`. -/
theorem sigFieldCLM_apply_inclEuclideanCLM {ι : Type*} [Fintype ι] {N : ℕ}
    (X : TruncatedTensor ℝ ι N) (v : EuclideanSpace ℝ ι) :
    sigFieldCLM X v = X * TruncatedTensor.inclEuclideanCLM ι N v := rfl

/-- Sharp Frobenius norm bound `‖sigFieldCLM X v‖ ≤ ‖X‖ * ‖v‖`. -/
theorem norm_sigFieldCLM_apply_le {ι : Type*} [Fintype ι] {N : ℕ}
    (X : TruncatedTensor ℝ ι N) (v : EuclideanSpace ℝ ι) :
    ‖sigFieldCLM X v‖ ≤ ‖X‖ * ‖v‖ :=
  TruncatedTensor.norm_mul_inclEuclideanCLM_le X v

/-- Operator norm bound `‖sigFieldCLM X‖ ≤ ‖X‖`. -/
theorem opNorm_sigFieldCLM_apply_le {ι : Type*} [Fintype ι] {N : ℕ}
    (X : TruncatedTensor ℝ ι N) : ‖sigFieldCLM X‖ ≤ ‖X‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X) (norm_sigFieldCLM_apply_le X)

/-- Recursive Picard Young signature iterates $S_N^{(m)}(x)_{s, t} \in T^{\le N}(\mathbb{R}^\iota)$
of a path $x : \mathbb{R} \to \mathrm{EuclideanSpace}\ \mathbb{R}\ \iota$, initialized at
$S_N^{(0)}(x)_{s, t} = 1$ and iterated via
$S_N^{(m+1)}(x)_{s, t} = 1 + \int_s^t F_{\mathrm{sig}}(S_N^{(m)}(x)_{s, r})\,\mathrm{d}x_r$. -/
noncomputable def sigPicard {ι : Type*} [Fintype ι] (N : ℕ) :
    ℕ → (ℝ → EuclideanSpace ℝ ι) → ℝ → ℝ → TruncatedTensor ℝ ι N
  | 0, _, _, _ => 1
  | m + 1, x, s, t => 1 + youngIntegral (fun r ↦ sigFieldCLM (sigPicard N m x s r)) x (s, t)

/-- Explicit equational unfolding of `RoughPath.sigPicard`. -/
theorem sigPicard_def {ι : Type*} [Fintype ι] (N m : ℕ) (x : ℝ → EuclideanSpace ℝ ι) (s t : ℝ) :
    sigPicard N m x s t =
      match m with
      | 0 => 1
      | m + 1 => 1 + youngIntegral (fun r ↦ sigFieldCLM (sigPicard N m x s r)) x (s, t) := by
  cases m <;> rfl

@[simp, grind =]
theorem sigPicard_zero {ι : Type*} [Fintype ι] (N : ℕ) (x : ℝ → EuclideanSpace ℝ ι) (s t : ℝ) :
    sigPicard N 0 x s t = 1 := rfl

@[grind =]
theorem sigPicard_succ {ι : Type*} [Fintype ι] (N m : ℕ) (x : ℝ → EuclideanSpace ℝ ι) (s t : ℝ) :
    sigPicard N (m + 1) x s t =
      1 + youngIntegral (fun r ↦ sigFieldCLM (sigPicard N m x s r)) x (s, t) := rfl

/-- The $N$-truncated signature $S_N(x)_{s, t} := S_N^{(N)}(x)_{s, t}$ of a path
$x : \mathbb{R} \to \mathrm{EuclideanSpace}\ \mathbb{R}\ \iota$ over $[s, t]$. -/
noncomputable def truncatedSignature {ι : Type*} [Fintype ι] (N : ℕ)
    (x : ℝ → EuclideanSpace ℝ ι) (s t : ℝ) : TruncatedTensor ℝ ι N :=
  sigPicard N N x s t

/-- Explicit equational unfolding of `RoughPath.truncatedSignature`. -/
theorem truncatedSignature_def {ι : Type*} [Fintype ι] (N : ℕ)
    (x : ℝ → EuclideanSpace ℝ ι) (s t : ℝ) :
    truncatedSignature N x s t = sigPicard N N x s t := rfl

@[simp, grind =]
theorem truncatedSignature_zero {ι : Type*} [Fintype ι]
    (x : ℝ → EuclideanSpace ℝ ι) (s t : ℝ) :
    truncatedSignature 0 x s t = 1 := rfl

/-- Recursive unfolding of `RoughPath.truncatedSignature` at truncation step $N + 1$. -/
theorem truncatedSignature_succ {ι : Type*} [Fintype ι] (N : ℕ)
    (x : ℝ → EuclideanSpace ℝ ι) (s t : ℝ) :
    truncatedSignature (N + 1) x s t =
      1 + youngIntegral (fun r ↦ sigFieldCLM (sigPicard (N + 1) N x s r)) x (s, t) := rfl

end SignatureDefs

/-! ### 4. Young integral helpers, Picard stabilization, uniqueness, and Chen's relation -/

section Helpers

private lemma dyadicInterpNode_self (n : ℕ) (s : ℝ) (k : Fin (2 ^ n + 1)) :
    dyadicInterpNode n s s k = s := by
  simp [dyadicInterpNode_apply]

private lemma youngIntegral_self_uncond {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Y : ℝ → V →L[ℝ] F) (X : ℝ → V) (s : ℝ) :
    youngIntegral Y X (s, s) = 0 := by
  rw [youngIntegral_apply]
  refine sewingMap_of_tendsto_of_le le_rfl ?_
  have h0 : ∀ n, dyadicGermSum n (youngGerm Y X) (s, s) = 0 := fun n ↦ by
    rw [dyadicGermSum_apply, partitionGermSum_def]
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [dyadicInterpNode_self]
  simp_rw [h0]
  exact tendsto_const_nhds

/-- For any $\delta > 0$ and endpoints $s, t \in \mathbb{R}$, all sufficiently fine dyadic partition
steps satisfy $(t - s) / 2^n < \delta$. -/
theorem exists_dyadic_step_lt {s t δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, (t - s) / (2 : ℝ) ^ n < δ := by
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < δ / (|t - s| + 1) by positivity)
    (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N₀ :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hn
  have h1 : (t - s) * (1 / 2 : ℝ) ^ n ≤ (|t - s| + 1) * (1 / 2 : ℝ) ^ N₀ :=
    mul_le_mul (by linarith [le_abs_self (t - s)]) hpow (by positivity) (by positivity)
  have h2 : (|t - s| + 1) * (1 / 2 : ℝ) ^ N₀ < δ := by
    simpa [mul_comm] using (lt_div_iff₀ (show (0 : ℝ) < |t - s| + 1 by positivity)).mp hN₀
  linarith [show (t - s) / (2 : ℝ) ^ n = (t - s) * (1 / 2 : ℝ) ^ n by
    rw [div_eq_mul_inv, one_div, inv_pow]]

/-- Left-zero annihilation of the Young integral: integrating the zero operator path against any
driving path $X$ vanishes on every endpoint pair. -/
theorem youngIntegral_zero_left {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (X : ℝ → V) (st : ℝ × ℝ) :
    youngIntegral (0 : ℝ → V →L[ℝ] F) X st = 0 := by
  have hle : ∀ u v : ℝ, u ≤ v → youngIntegral (0 : ℝ → V →L[ℝ] F) X (u, v) = 0 := fun u v huv ↦ by
    rw [youngIntegral_apply]
    refine sewingMap_of_tendsto_of_le huv ?_
    have h0 : ∀ n, dyadicGermSum n (youngGerm (0 : ℝ → V →L[ℝ] F) X) (u, v) = 0 := fun n ↦ by
      rw [dyadicGermSum_apply, partitionGermSum_def]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp
    simp_rw [h0]
    exact tendsto_const_nhds
  rcases st with ⟨s, t⟩
  rcases le_or_gt s t with hst | hts
  · exact hle s t hst
  · rw [youngIntegral_apply, sewingMap_swap_of_lt _ hts, ← youngIntegral_apply, hle t s hts.le,
      neg_zero]

/-- Congruence of `RoughPath.sewingMap` on ordered intervals when all dyadic germ sums coincide. -/
theorem sewingMap_congr_dyadic {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    {Ξ₁ Ξ₂ : ℝ × ℝ → E} {s₁ t₁ s₂ t₂ : ℝ} (hs₁ : s₁ ≤ t₁) (hs₂ : s₂ ≤ t₂)
    (h : ∀ n, dyadicGermSum n Ξ₁ (s₁, t₁) = dyadicGermSum n Ξ₂ (s₂, t₂)) :
    sewingMap Ξ₁ (s₁, t₁) = sewingMap Ξ₂ (s₂, t₂) := by
  classical
  have hfun : (fun n ↦ dyadicGermSum n Ξ₁ (s₁, t₁)) =
      fun n ↦ dyadicGermSum n Ξ₂ (s₂, t₂) := funext h
  simp only [sewingMap_def, hs₁, hs₂, ↓reduceIte, hfun]

/-- Congruence of `RoughPath.youngIntegral` over $(s, t)$ when the integrand operators and driving
paths agree on the unordered interval `uIcc s t`. -/
theorem youngIntegral_congr_uIcc {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Y₁ Y₂ : ℝ → V →L[ℝ] F} {X₁ X₂ : ℝ → V} {s t : ℝ}
    (hY : ∀ r ∈ uIcc s t, ∀ v, Y₁ r v = Y₂ r v) (hX : EqOn X₁ X₂ (uIcc s t)) :
    youngIntegral Y₁ X₁ (s, t) = youngIntegral Y₂ X₂ (s, t) := by
  have hsum : ∀ {u v : ℝ} (huv : u ≤ v),
      (∀ r ∈ Icc u v, ∀ w, Y₁ r w = Y₂ r w) → EqOn X₁ X₂ (Icc u v) →
      sewingMap (youngGerm Y₁ X₁) (u, v) = sewingMap (youngGerm Y₂ X₂) (u, v) :=
    fun {u v} huv hY' hX' ↦ sewingMap_congr_dyadic huv huv fun n ↦ by
      rw [dyadicGermSum_apply, dyadicGermSum_apply, partitionGermSum_def, partitionGermSum_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 := dyadicInterpNode_mem_Icc n huv i.castSucc
      have h2 := dyadicInterpNode_mem_Icc n huv i.succ
      simp only [youngGerm_apply, hX' h1, hX' h2]
      exact hY' _ h1 _
  rw [youngIntegral_apply, youngIntegral_apply]
  rcases le_or_gt s t with hst | hts
  · rw [uIcc_of_le hst] at hY hX
    exact hsum hst hY hX
  · rw [uIcc_of_ge hts.le] at hY hX
    rw [sewingMap_swap_of_lt _ hts, sewingMap_swap_of_lt _ hts, hsum hts.le hY hX]

/-- Continuous linear operators commute with `RoughPath.youngIntegral` for continuous paths of
finite $1$-variation on $[a, b]$. -/
theorem map_youngIntegral_clm {V F G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {Y : ℝ → V →L[ℝ] F} {X : ℝ → V} {a b s t : ℝ}
    (hcontY : ContinuousOn Y (Icc a b)) (hY : HasFinitePVariationOn 1 Y (Icc a b))
    (hcontX : ContinuousOn X (Icc a b)) (hX : HasFinitePVariationOn 1 X (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    L (youngIntegral Y X (s, t)) = youngIntegral (fun r ↦ L.comp (Y r)) X (s, t) := by
  have htwo : (1 : ℝ) < 1 / 1 + 1 / 1 := by norm_num
  have hsum : ∀ n (u v : ℝ),
      dyadicGermSum n (youngGerm (fun r ↦ L.comp (Y r)) X) (u, v) =
        L (dyadicGermSum n (youngGerm Y X) (u, v)) := fun n u v ↦ by
    rw [dyadicGermSum_apply, dyadicGermSum_apply, partitionGermSum_def, partitionGermSum_def,
      map_sum]
    rfl
  have hle : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
      L (youngIntegral Y X (u, v)) = youngIntegral (fun r ↦ L.comp (Y r)) X (u, v) :=
    fun u v hu hv huv ↦ by
      symm
      rw [youngIntegral_apply]
      refine sewingMap_of_tendsto_of_le huv ?_
      simp_rw [hsum]
      exact (L.continuous.tendsto _).comp
        (tendsto_dyadicGermSum_sewingMap (isControlOn_youngVarControl zero_lt_one zero_lt_one hY hX)
          (continuousOn_youngVarControl zero_lt_one zero_lt_one hcontY hY hcontX hX) htwo
          zero_le_one (norm_germCoboundary_youngGerm_le_pVar zero_lt_one zero_lt_one hY hX)
          hu hv huv)
  rcases le_or_gt s t with hst | hts
  · exact hle hs ht hst
  · rw [youngIntegral_swap_of_pVar zero_lt_one zero_lt_one htwo hcontY hY hcontX hX ht hs, map_neg,
      hle ht hs hts.le, youngIntegral_apply (Y := fun r ↦ L.comp (Y r)) (st := (t, s)),
      youngIntegral_apply (Y := fun r ↦ L.comp (Y r)) (st := (s, t)),
      sewingMap_swap_of_lt _ hts]

/-- Joint continuity and finite $1$-variation of the indefinite Young integral
$t \mapsto \int_s^t Y_r\,\mathrm{d}X_r$ on $[a, b]$ when $Y$ and $X$ are continuous of finite
$1$-variation on $[a, b]$ and $s \in [a, b]$. -/
theorem continuousOn_and_pVar_one_youngIntegral {V F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Y : ℝ → V →L[ℝ] F} {X : ℝ → V} {a b s : ℝ}
    (hcontY : ContinuousOn Y (Icc a b)) (hY : HasFinitePVariationOn 1 Y (Icc a b))
    (hcontX : ContinuousOn X (Icc a b)) (hX : HasFinitePVariationOn 1 X (Icc a b))
    (hs : s ∈ Icc a b) :
    ContinuousOn (fun t ↦ youngIntegral Y X (s, t)) (Icc a b) ∧
      HasFinitePVariationOn 1 (fun t ↦ youngIntegral Y X (s, t)) (Icc a b) := by
  have htwo : (1 : ℝ) < 1 / 1 + 1 / 1 := by norm_num
  have ha : a ∈ Icc a b := left_mem_Icc.mpr (hs.1.trans hs.2)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontY
  let M_Y : ℝ := max M 0
  have hMY : ∀ t ∈ Icc a b, ‖Y t‖ ≤ M_Y := fun t ht ↦ (hM t ht).trans (le_max_left M 0)
  have hchasles := isChaslesAdditiveOn_youngIntegral_of_pVar zero_lt_one zero_lt_one htwo
    hcontY hY hcontX hX
  have hfin_a := (hasFinitePVariationOn_youngIntegral zero_lt_one zero_lt_one htwo
    (le_max_right M 0) hMY hcontY hY hcontX hX).1
  have hfin_s : HasFinitePVariationOn 1 (fun t ↦ youngIntegral Y X (s, t)) (Icc a b) :=
    (hfin_a.sub_const (youngIntegral Y X (a, s))).congr fun t ht ↦
      (hchasles.eq_sub_of_basepoint ha hs ht).symm
  refine ⟨?_, hfin_s⟩
  let C : ℝ := M_Y + sewingConst (1 / 1 + 1 / 1) * pVariationSeminorm 1 Y (Icc a b)
  have hsew_nonneg : 0 ≤ sewingConst (1 / 1 + 1 / 1) := (sewingConst_pos htwo).le
  have hinc : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
      ‖youngIntegral Y X (u, v)‖ ≤ C * (pVariationControl 1 X (u, v) : ℝ) := fun u v hu hv huv ↦ by
    have hb := norm_youngIntegral_le_of_pVar zero_lt_one zero_lt_one htwo hcontY hY hcontX hX
      hu hv huv
    have hctrl : pVariationSeminorm 1 X (Icc u v) = (pVariationControl 1 X (u, v) : ℝ) := by
      rw [pVariationControl_of_le 1 X huv, Real.rpow_one]
    rw [hctrl] at hb
    refine hb.trans (mul_le_mul_of_nonneg_right (add_le_add (hMY u hu) ?_) (NNReal.coe_nonneg _))
    exact mul_le_mul_of_nonneg_left
      (pVariationSeminorm_mono zero_lt_one (Icc_subset_Icc hu.1 hv.2) hY) hsew_nonneg
  have hcont_ctrl : ContinuousOn (fun pq : ℝ × ℝ ↦ (pVariationControl 1 X pq : ℝ))
      (Icc a b ×ˢ Icc a b) :=
    NNReal.continuous_coe.comp_continuousOn (continuousOn_pVariationControl zero_lt_one hcontX hX)
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont_ctrl (t₀, t₀) ⟨ht₀, ht₀⟩)
    (ε / (|C| + 1)) (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
  rw [dist_eq_norm, ← hchasles.eq_sub_of_basepoint hs ht₀ ht]
  have hdiag : (pVariationControl 1 X (t₀, t₀) : ℝ) = 0 := by
    rw [(isControlOn_pVariationControl zero_lt_one hX).diag_eq_zero ht₀, NNReal.coe_zero]
  have hstep : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → u ≤ v → dist (u, v) (t₀, t₀) < δ →
      ‖youngIntegral Y X (u, v)‖ < ε := fun u v hu hv huv hd ↦ by
    have hlt := hball ⟨hu, hv⟩ hd
    rw [hdiag, Real.dist_0_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)] at hlt
    calc ‖youngIntegral Y X (u, v)‖
        ≤ C * (pVariationControl 1 X (u, v) : ℝ) := hinc hu hv huv
      _ ≤ (|C| + 1) * (pVariationControl 1 X (u, v) : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (NNReal.coe_nonneg _)
      _ < (|C| + 1) * (ε / (|C| + 1)) := mul_lt_mul_of_pos_left hlt (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  rcases le_or_gt t₀ t with htt₀ | htt₀
  · exact hstep ht₀ ht htt₀ (by simpa [Prod.dist_eq, dist_comm] using hdist)
  · rw [hchasles.swap_eq_neg ht ht₀, norm_neg]
    exact hstep ht ht₀ htt₀.le (by simpa [Prod.dist_eq] using hdist)

/-- Continuous linear word-coordinate functional $X \mapsto X^{(j)}_w$ on
`TruncatedTensor ℝ ι N`. -/
noncomputable def coeffCLM {ι : Type*} [Fintype ι] {N : ℕ}
    (j : Fin (N + 1)) (w : Fin j.val → ι) : TruncatedTensor ℝ ι N →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ X.coeff j w
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
    1 (fun X ↦ by simpa [Real.norm_eq_abs] using TruncatedTensor.abs_coeff_le_norm X j w)

/-- Explicit equational unfolding of `RoughPath.coeffCLM`. -/
theorem coeffCLM_def {ι : Type*} [Fintype ι] {N : ℕ}
    (j : Fin (N + 1)) (w : Fin j.val → ι) :
    (coeffCLM j w : TruncatedTensor ℝ ι N →L[ℝ] ℝ) =
      LinearMap.mkContinuous
        { toFun := fun X ↦ X.coeff j w
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
        1 (fun X ↦ by simpa [Real.norm_eq_abs] using TruncatedTensor.abs_coeff_le_norm X j w) := rfl

/-- Evaluation of `RoughPath.coeffCLM` at a truncated tensor $X$. -/
@[simp, grind =]
theorem coeffCLM_apply {ι : Type*} [Fintype ι] {N : ℕ}
    (j : Fin (N + 1)) (w : Fin j.val → ι) (X : TruncatedTensor ℝ ι N) :
    coeffCLM j w X = X.coeff j w := rfl

/-- Level-$0$ coordinate of `RoughPath.sigFieldCLM X v` vanishes identically. -/
theorem coeff_sigFieldCLM_zero {ι : Type*} [Fintype ι] {N : ℕ}
    (X : TruncatedTensor ℝ ι N) (v : EuclideanSpace ℝ ι)
    (w : Fin (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)).val → ι) :
    (sigFieldCLM X v).coeff ⟨0, Nat.zero_lt_succ N⟩ w = 0 := by
  have hw : w = Fin.elim0 := Subsingleton.elim w Fin.elim0
  subst hw
  change (sigFieldCLM X v).levelZero = 0
  simp

/-- Level-$(k+1)$ coordinate of `RoughPath.sigFieldCLM X v` factors as the level-$k$ prefix
coordinate of $X$ times the terminal Euclidean coordinate of $v$. -/
theorem coeff_sigFieldCLM_succ {ι : Type*} [Fintype ι] {N : ℕ}
    (X : TruncatedTensor ℝ ι N) (v : EuclideanSpace ℝ ι) (k : Fin N)
    (w : Fin k.succ.val → ι) :
    (sigFieldCLM X v).coeff k.succ w =
      X.coeff k.castSucc (Fin.init w) * v (w (Fin.last k.val)) := by
  rw [sigFieldCLM_apply, TruncatedTensor.coeff_mul]
  let a₀ : Fin (k.succ.val + 1) := ⟨k.val, by simp [Fin.val_succ]⟩
  rw [Fintype.sum_eq_single a₀]
  · have hsub : k.succ.val - a₀.val = 1 := by simp [a₀, Fin.val_succ]
    rw [TruncatedTensor.coeff_inclLinearMap, dite_eq_left hsub]
    exact congrArg₂ (· * ·) (X.coeff_congr (by simp [a₀]) fun _ _ _ ↦ rfl)
      (congrArg (⇑v) (congrArg w (Fin.ext (by simp [a₀]))))
  · intro b hb
    have hne : k.succ.val - b.val ≠ 1 := by
      have hb_ne : b.val ≠ k.val := fun hval ↦ hb (Fin.ext hval)
      have hb_le : b.val ≤ k.succ.val := Nat.le_of_lt_succ b.isLt
      simp only [Fin.val_succ] at hb_le ⊢
      omega
    rw [TruncatedTensor.coeff_inclLinearMap, dite_eq_right hne, mul_zero]

/-- Post-composition with `RoughPath.sigFieldCLM` preserves finite $1$-variation on $[a, b]$. -/
theorem hasFinitePVariationOn_sigFieldCLM_comp {ι : Type*} [Fintype ι] {N : ℕ}
    {f : ℝ → TruncatedTensor ℝ ι N} {a b : ℝ}
    (hf : HasFinitePVariationOn 1 f (Icc a b)) :
    HasFinitePVariationOn 1 (fun r ↦ sigFieldCLM (f r)) (Icc a b) := by
  let _ : SeminormedAddCommGroup (EuclideanSpace ℝ ι →L[ℝ] TruncatedTensor ℝ ι N) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  let _ : NormedSpace ℝ (EuclideanSpace ℝ ι →L[ℝ] TruncatedTensor ℝ ι N) :=
    ContinuousLinearMap.toNormedSpace
  exact ContinuousLinearMap.hasFinitePVariationOn_comp (sigFieldCLM (ι := ι) (N := N))
    (zero_le_one : (0 : ℝ) ≤ 1) hf

private lemma levelZero_youngIntegral_sigFieldCLM {ι : Type*} [Fintype ι] {N : ℕ}
    (Y : ℝ → TruncatedTensor ℝ ι N) (x : ℝ → EuclideanSpace ℝ ι) (st : ℝ × ℝ) :
    (youngIntegral (fun r ↦ sigFieldCLM (Y r)) x st).levelZero = 0 := by
  have hsum : ∀ n u v,
      (dyadicGermSum n (youngGerm (fun r ↦ sigFieldCLM (Y r)) x) (u, v)).levelZero = 0 := by
    intro n u v
    rw [dyadicGermSum_apply, partitionGermSum_def, TruncatedTensor.levelZero_def,
      TruncatedTensor.coeff_sum]
    exact Finset.sum_eq_zero fun _ _ ↦ coeff_sigFieldCLM_zero _ _ _
  have hle : ∀ u v : ℝ, u ≤ v →
      (youngIntegral (fun r ↦ sigFieldCLM (Y r)) x (u, v)).levelZero = 0 := fun u v huv ↦ by
    classical
    rw [youngIntegral_apply, sewingMap_def]
    simp only [huv, ↓reduceIte]
    split_ifs with hex
    · rcases hex with ⟨L, hL⟩
      rw [hL.limUnder_eq]
      have hlim := (TruncatedTensor.continuous_levelZero.tendsto L).comp hL
      have h0 : (fun n ↦ (dyadicGermSum n (youngGerm (fun r ↦ sigFieldCLM (Y r)) x)
          (u, v)).levelZero) = fun _ ↦ 0 := funext fun n ↦ hsum n u v
      rw [Function.comp_def, h0] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    · simp
  rcases st with ⟨s, t⟩
  rcases le_or_gt s t with hst | hts
  · exact hle s t hst
  · rw [youngIntegral_apply, sewingMap_swap_of_lt _ hts, ← youngIntegral_apply,
      TruncatedTensor.levelZero_neg, hle t s hts.le, neg_zero]

end Helpers

section StabilizationAndChen

variable {ι : Type*} [Fintype ι]

@[simp, grind =]
theorem sigPicard_self (N m : ℕ) (x : ℝ → EuclideanSpace ℝ ι) (s : ℝ) :
    sigPicard N m x s s = 1 := by
  cases m with
  | zero => rfl
  | succ m => rw [sigPicard_succ, youngIntegral_self_uncond, add_zero]

@[simp, grind =]
theorem truncatedSignature_self (N : ℕ) (x : ℝ → EuclideanSpace ℝ ι) (s : ℝ) :
    truncatedSignature N x s s = 1 :=
  sigPicard_self N N x s

@[simp, grind =]
theorem levelZero_sigPicard (N m : ℕ) (x : ℝ → EuclideanSpace ℝ ι) (s t : ℝ) :
    (sigPicard N m x s t).levelZero = 1 := by
  cases m with
  | zero => simp
  | succ m =>
    rw [sigPicard_succ, TruncatedTensor.levelZero_add, TruncatedTensor.levelZero_one,
      levelZero_youngIntegral_sigFieldCLM, add_zero]

@[simp, grind =]
theorem levelZero_truncatedSignature (N : ℕ) (x : ℝ → EuclideanSpace ℝ ι) (s t : ℝ) :
    (truncatedSignature N x s t).levelZero = 1 :=
  levelZero_sigPicard N N x s t

private lemma continuousOn_and_pVar_one_sigPicard {N : ℕ} (m : ℕ)
    {x : ℝ → EuclideanSpace ℝ ι} {a b s : ℝ}
    (hx_cont : ContinuousOn x (Icc a b)) (hx_bv : BoundedVariationOn x (Icc a b))
    (hs : s ∈ Icc a b) :
    ContinuousOn (sigPicard N m x s) (Icc a b) ∧
      HasFinitePVariationOn 1 (sigPicard N m x s) (Icc a b) := by
  have hx_var : HasFinitePVariationOn 1 x (Icc a b) :=
    (hasFinitePVariationOn_one_iff x (Icc a b)).mpr hx_bv
  induction m with
  | zero => exact ⟨continuousOn_const, hasFinitePVariationOn_const zero_lt_one _ _⟩
  | succ m ih =>
    have hY_cont : ContinuousOn (fun r ↦ sigFieldCLM (sigPicard N m x s r)) (Icc a b) :=
      sigFieldCLM.continuous.comp_continuousOn ih.1
    obtain ⟨hc, hv⟩ := continuousOn_and_pVar_one_youngIntegral hY_cont
      (hasFinitePVariationOn_sigFieldCLM_comp ih.2) hx_cont hx_var hs
    exact ⟨continuousOn_const.add hc, (hv.add_const 1).congr fun t _ ↦ by
      rw [sigPicard_succ, add_comm]⟩

/-- Continuity of $t \mapsto S_N^{(m)}(x)_{s, t}$ on $[a, b]$ for any continuous bounded-variation
path $x$ on $[a, b]$ and $s \in [a, b]$. -/
theorem continuousOn_sigPicard {N : ℕ} (m : ℕ) {x : ℝ → EuclideanSpace ℝ ι} {a b s : ℝ}
    (hx_cont : ContinuousOn x (Icc a b)) (hx_bv : BoundedVariationOn x (Icc a b))
    (hs : s ∈ Icc a b) :
    ContinuousOn (sigPicard N m x s) (Icc a b) :=
  (continuousOn_and_pVar_one_sigPicard m hx_cont hx_bv hs).1

/-- Finite $1$-variation of $t \mapsto S_N^{(m)}(x)_{s, t}$ on $[a, b]$ for any continuous
bounded-variation path $x$ on $[a, b]$ and $s \in [a, b]$. -/
theorem hasFinitePVariationOn_one_sigPicard {N : ℕ} (m : ℕ) {x : ℝ → EuclideanSpace ℝ ι}
    {a b s : ℝ} (hx_cont : ContinuousOn x (Icc a b)) (hx_bv : BoundedVariationOn x (Icc a b))
    (hs : s ∈ Icc a b) :
    HasFinitePVariationOn 1 (sigPicard N m x s) (Icc a b) :=
  (continuousOn_and_pVar_one_sigPicard m hx_cont hx_bv hs).2

/-- Bounded variation of $t \mapsto S_N^{(m)}(x)_{s, t}$ on $[a, b]$ for any continuous
bounded-variation path $x$ on $[a, b]$ and $s \in [a, b]$. -/
theorem boundedVariationOn_sigPicard {N : ℕ} (m : ℕ) {x : ℝ → EuclideanSpace ℝ ι} {a b s : ℝ}
    (hx_cont : ContinuousOn x (Icc a b)) (hx_bv : BoundedVariationOn x (Icc a b))
    (hs : s ∈ Icc a b) :
    BoundedVariationOn (sigPicard N m x s) (Icc a b) :=
  (hasFinitePVariationOn_one_iff _ _).mp (hasFinitePVariationOn_one_sigPicard m hx_cont hx_bv hs)

/-- Continuity of $t \mapsto S_N(x)_{s, t}$ on $[a, b]$ for any continuous bounded-variation path
$x$ on $[a, b]$ and $s \in [a, b]$. -/
theorem continuousOn_truncatedSignature {N : ℕ} {x : ℝ → EuclideanSpace ℝ ι} {a b s : ℝ}
    (hx_cont : ContinuousOn x (Icc a b)) (hx_bv : BoundedVariationOn x (Icc a b))
    (hs : s ∈ Icc a b) :
    ContinuousOn (truncatedSignature N x s) (Icc a b) :=
  continuousOn_sigPicard N hx_cont hx_bv hs

/-- Bounded variation of $t \mapsto S_N(x)_{s, t}$ on $[a, b]$ for any continuous
bounded-variation path $x$ on $[a, b]$ and $s \in [a, b]$. -/
theorem boundedVariationOn_truncatedSignature {N : ℕ} {x : ℝ → EuclideanSpace ℝ ι} {a b s : ℝ}
    (hx_cont : ContinuousOn x (Icc a b)) (hx_bv : BoundedVariationOn x (Icc a b))
    (hs : s ∈ Icc a b) :
    BoundedVariationOn (truncatedSignature N x s) (Icc a b) :=
  boundedVariationOn_sigPicard N hx_cont hx_bv hs

/-- Finite $1$-variation of $t \mapsto S_N(x)_{s, t}$ on $[a, b]$ for any continuous
bounded-variation path $x$ on $[a, b]$ and $s \in [a, b]$. -/
theorem hasFinitePVariationOn_one_truncatedSignature {N : ℕ} {x : ℝ → EuclideanSpace ℝ ι}
    {a b s : ℝ} (hx_cont : ContinuousOn x (Icc a b)) (hx_bv : BoundedVariationOn x (Icc a b))
    (hs : s ∈ Icc a b) :
    HasFinitePVariationOn 1 (truncatedSignature N x s) (Icc a b) :=
  hasFinitePVariationOn_one_sigPicard N hx_cont hx_bv hs

/-- **Exact stabilization of Picard iterates at level $j \le m$.** For a continuous
bounded-variation path $x$ on $[a, b]$ and $s, t \in [a, b]$, every level $j \in \{0, \dots, N\}$
with $j \le m$ satisfies $\pi_j(S_N^{(m)}(x)_{s, t}) = \pi_j(S_N^{(j)}(x)_{s, t})$. -/
theorem coeff_sigPicard_eq_of_le {N m : ℕ} {x : ℝ → EuclideanSpace ℝ ι} {a b s t : ℝ}
    (hx_cont : ContinuousOn x (Icc a b)) (hx_bv : BoundedVariationOn x (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (j : Fin (N + 1)) (hjm : j.val ≤ m) :
    (sigPicard N m x s t).coeff j = (sigPicard N j.val x s t).coeff j := by
  have hx_var : HasFinitePVariationOn 1 x (Icc a b) :=
    (hasFinitePVariationOn_one_iff x (Icc a b)).mpr hx_bv
  suffices h : ∀ (k : ℕ) (hk : k < N + 1) (m' : ℕ), k ≤ m' → ∀ r ∈ Icc a b,
      (sigPicard N m' x s r).coeff ⟨k, hk⟩ = (sigPicard N k x s r).coeff ⟨k, hk⟩ from
    h j.val j.isLt m hjm t ht
  intro k
  induction k with
  | zero =>
    intro hk m' _ r _
    ext w
    have hw : w = Fin.elim0 := Subsingleton.elim w Fin.elim0
    subst hw
    change (sigPicard N m' x s r).levelZero = (sigPicard N 0 x s r).levelZero
    simp
  | succ k ih =>
    intro hk1 m' hkm r hr
    obtain ⟨m₀, rfl⟩ : ∃ m₀, m' = m₀ + 1 := ⟨m' - 1, by omega⟩
    have hm₀ : k ≤ m₀ := by omega
    let kFin : Fin N := ⟨k, by omega⟩
    have hk_eq : (⟨k + 1, hk1⟩ : Fin (N + 1)) = kFin.succ := rfl
    rw [hk_eq]
    ext w
    have hY₁_cont : ContinuousOn (fun τ ↦ sigFieldCLM (sigPicard N m₀ x s τ)) (Icc a b) :=
      sigFieldCLM.continuous.comp_continuousOn (continuousOn_sigPicard m₀ hx_cont hx_bv hs)
    have hY₁_var := hasFinitePVariationOn_sigFieldCLM_comp
      (hasFinitePVariationOn_one_sigPicard (N := N) m₀ hx_cont hx_bv hs)
    have hY₂_cont : ContinuousOn (fun τ ↦ sigFieldCLM (sigPicard N k x s τ)) (Icc a b) :=
      sigFieldCLM.continuous.comp_continuousOn (continuousOn_sigPicard k hx_cont hx_bv hs)
    have hY₂_var := hasFinitePVariationOn_sigFieldCLM_comp
      (hasFinitePVariationOn_one_sigPicard (N := N) k hx_cont hx_bv hs)
    have h1_zero : (1 : TruncatedTensor ℝ ι N).coeff kFin.succ w = 0 := by
      simp [TruncatedTensor.coeff_one]
    change (sigPicard N (m₀ + 1) x s r).coeff kFin.succ w =
      (sigPicard N (k + 1) x s r).coeff kFin.succ w
    rw [sigPicard_succ, sigPicard_succ, TruncatedTensor.coeff_add, TruncatedTensor.coeff_add,
      h1_zero, zero_add, zero_add, ← coeffCLM_apply kFin.succ w, ← coeffCLM_apply kFin.succ w,
      map_youngIntegral_clm (coeffCLM kFin.succ w) hY₁_cont hY₁_var hx_cont hx_var hs hr,
      map_youngIntegral_clm (coeffCLM kFin.succ w) hY₂_cont hY₂_var hx_cont hx_var hs hr]
    refine youngIntegral_congr_uIcc (fun τ hτ v ↦ ?_) fun _ _ ↦ rfl
    have hτ_ab : τ ∈ Icc a b := uIcc_subset_Icc hs hr hτ
    change ((coeffCLM kFin.succ w) (sigFieldCLM (sigPicard N m₀ x s τ) v)) =
      ((coeffCLM kFin.succ w) (sigFieldCLM (sigPicard N k x s τ) v))
    rw [coeffCLM_apply, coeffCLM_apply, coeff_sigFieldCLM_succ, coeff_sigFieldCLM_succ]
    exact congrArg (· * v (w (Fin.last k))) (congrFun (ih (by omega) m₀ hm₀ τ hτ_ab) (Fin.init w))

/-- Stabilization of Picard iterates at step $m = N + 1$:
$S_N^{(N+1)}(x)_{s, t} = S_N^{(N)}(x)_{s, t}$ on $[a, b]$. -/
theorem sigPicard_succ_eq_self {N : ℕ} {x : ℝ → EuclideanSpace ℝ ι} {a b s t : ℝ}
    (hx_cont : ContinuousOn x (Icc a b)) (hx_bv : BoundedVariationOn x (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    sigPicard N (N + 1) x s t = sigPicard N N x s t := by
  ext j w
  rw [coeff_sigPicard_eq_of_le hx_cont hx_bv hs ht j (m := N + 1) (by omega),
    coeff_sigPicard_eq_of_le hx_cont hx_bv hs ht j (m := N) (Nat.le_of_lt_succ j.isLt)]

/-- **Linear Young integral equation for `truncatedSignature`.** For a continuous bounded-variation
path $x$ on $[a, b]$ and $s, t \in [a, b]$,
$S_N(x)_{s, t} = 1 + \int_s^t F_{\mathrm{sig}}(S_N(x)_{s, r})\,\mathrm{d}x_r$. -/
theorem truncatedSignature_eq_one_add_youngIntegral {N : ℕ} {x : ℝ → EuclideanSpace ℝ ι}
    {a b s t : ℝ} (hx_cont : ContinuousOn x (Icc a b)) (hx_bv : BoundedVariationOn x (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    truncatedSignature N x s t =
      1 + youngIntegral (fun r ↦ sigFieldCLM (truncatedSignature N x s r)) x (s, t) := by
  rw [truncatedSignature_def, ← sigPicard_succ_eq_self hx_cont hx_bv hs ht, sigPicard_succ]
  rfl

private lemma leftMul_youngIntegral_sigFieldCLM {N : ℕ} (ξ₀ : TruncatedTensor ℝ ι N)
    {Y : ℝ → TruncatedTensor ℝ ι N} {x : ℝ → EuclideanSpace ℝ ι} {a b s t : ℝ}
    (hY_cont : ContinuousOn Y (Icc a b)) (hY_var : HasFinitePVariationOn 1 Y (Icc a b))
    (hx_cont : ContinuousOn x (Icc a b)) (hx_var : HasFinitePVariationOn 1 x (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ξ₀ * youngIntegral (fun r ↦ sigFieldCLM (Y r)) x (s, t) =
      youngIntegral (fun r ↦ sigFieldCLM (ξ₀ * Y r)) x (s, t) := by
  have hm := map_youngIntegral_clm (TruncatedTensor.leftMulCLM ξ₀)
    (Y := fun r ↦ sigFieldCLM (Y r))
    (sigFieldCLM.continuous.comp_continuousOn hY_cont)
    (hasFinitePVariationOn_sigFieldCLM_comp hY_var) hx_cont hx_var hs ht
  change (TruncatedTensor.leftMulCLM ξ₀) (youngIntegral (fun r ↦ sigFieldCLM (Y r)) x (s, t)) = _
  exact hm.trans (youngIntegral_congr_uIcc (fun _ _ _ ↦ by simp [mul_assoc]) fun _ _ ↦ rfl)

/-- **Uniqueness for the affine linear signature Young integral equation.** If $\xi$ is continuous
and of bounded variation on $[a, b]$ and solves
$\xi(t) = \xi_0 + \int_s^t F_{\mathrm{sig}}(\xi(r))\,\mathrm{d}x_r$ for all $t \in [a, b]$
($s \in [a, b]$), then $\xi(t) = \xi_0 \otimes S_N(x)_{s, t}$ for all $t \in [a, b]$. -/
theorem eqOn_truncatedSignature_of_youngIntegral_eq {N : ℕ}
    {x : ℝ → EuclideanSpace ℝ ι} {ξ : ℝ → TruncatedTensor ℝ ι N}
    {ξ₀ : TruncatedTensor ℝ ι N} {a b s : ℝ}
    (hx_cont : ContinuousOn x (Icc a b)) (hx_bv : BoundedVariationOn x (Icc a b))
    (hs : s ∈ Icc a b)
    (hξ_cont : ContinuousOn ξ (Icc a b)) (hξ_bv : BoundedVariationOn ξ (Icc a b))
    (hξ_eq : ∀ t ∈ Icc a b, ξ t = ξ₀ + youngIntegral (fun r ↦ sigFieldCLM (ξ r)) x (s, t)) :
    EqOn ξ (fun t ↦ ξ₀ * truncatedSignature N x s t) (Icc a b) := by
  have hx_var : HasFinitePVariationOn 1 x (Icc a b) :=
    (hasFinitePVariationOn_one_iff x (Icc a b)).mpr hx_bv
  have hξ_var : HasFinitePVariationOn 1 ξ (Icc a b) :=
    (hasFinitePVariationOn_one_iff ξ (Icc a b)).mpr hξ_bv
  have htwo : (1 : ℝ) < 1 / 1 + 1 / 1 := by norm_num
  let η : ℝ → TruncatedTensor ℝ ι N := fun t ↦ ξ₀ * truncatedSignature N x s t
  have hS_cont := continuousOn_truncatedSignature (N := N) hx_cont hx_bv hs
  have hS_var := hasFinitePVariationOn_one_truncatedSignature (N := N) hx_cont hx_bv hs
  have hη_cont : ContinuousOn η (Icc a b) :=
    (TruncatedTensor.leftMulCLM ξ₀).continuous.comp_continuousOn hS_cont
  have hη_var : HasFinitePVariationOn 1 η (Icc a b) :=
    (TruncatedTensor.leftMulCLM ξ₀).hasFinitePVariationOn_comp (zero_le_one : (0 : ℝ) ≤ 1) hS_var
  let Δ : ℝ → TruncatedTensor ℝ ι N := ξ - η
  have hΔ_cont : ContinuousOn Δ (Icc a b) := hξ_cont.sub hη_cont
  have hΔ_var : HasFinitePVariationOn 1 Δ (Icc a b) := hξ_var.sub hη_var le_rfl
  have hΔ_eq : ∀ t ∈ Icc a b, Δ t = youngIntegral (fun r ↦ sigFieldCLM (Δ r)) x (s, t) := by
    intro t ht
    have hη_t : η t = ξ₀ + youngIntegral (fun r ↦ sigFieldCLM (η r)) x (s, t) := by
      dsimp only [η]
      rw [truncatedSignature_eq_one_add_youngIntegral hx_cont hx_bv hs ht, mul_add, mul_one,
        leftMul_youngIntegral_sigFieldCLM ξ₀ hS_cont hS_var hx_cont hx_var hs ht]
    have hsub : (fun r ↦ sigFieldCLM (Δ r)) =
        (fun r ↦ sigFieldCLM (ξ r)) - (fun r ↦ sigFieldCLM (η r)) := by
      ext r v; simp [Δ, map_sub]
    have hsub_yi := youngIntegral_sub_left_of_pVar (p := 1) (q := 1) zero_lt_one zero_lt_one htwo
      (Y₁ := fun r ↦ sigFieldCLM (ξ r)) (Y₂ := fun r ↦ sigFieldCLM (η r))
      (sigFieldCLM.continuous.comp_continuousOn hξ_cont)
      (hasFinitePVariationOn_sigFieldCLM_comp hξ_var)
      (sigFieldCLM.continuous.comp_continuousOn hη_cont)
      (hasFinitePVariationOn_sigFieldCLM_comp hη_var)
      hx_cont hx_var hs ht
    change ξ t - η t = _
    rw [hξ_eq t ht, hη_t, add_sub_add_left_eq_sub]
    exact hsub_yi.symm.trans (by rw [hsub])
  suffices hzero : ∀ (k : ℕ) (hk : k < N + 1), ∀ t ∈ Icc a b, (Δ t).coeff ⟨k, hk⟩ = 0 by
    intro t ht
    rw [← sub_eq_zero]
    ext j w
    exact congrFun (hzero j.val j.isLt t ht) w
  intro k
  induction k with
  | zero =>
    intro hk t ht
    ext w
    have hw : w = Fin.elim0 := Subsingleton.elim w Fin.elim0
    subst hw
    change (Δ t).levelZero = 0
    rw [hΔ_eq t ht, levelZero_youngIntegral_sigFieldCLM]
  | succ k ih =>
    intro hk1 t ht
    let kFin : Fin N := ⟨k, by omega⟩
    have hk_eq : (⟨k + 1, hk1⟩ : Fin (N + 1)) = kFin.succ := rfl
    rw [hk_eq]
    ext w
    change (Δ t).coeff kFin.succ w = 0
    have hmap := map_youngIntegral_clm (coeffCLM kFin.succ w) (Y := fun r ↦ sigFieldCLM (Δ r))
      (sigFieldCLM.continuous.comp_continuousOn hΔ_cont)
      (hasFinitePVariationOn_sigFieldCLM_comp hΔ_var) hx_cont hx_var hs ht
    change (coeffCLM kFin.succ w) (Δ t) = 0
    rw [hΔ_eq t ht]
    refine hmap.trans ?_
    have hcongr : youngIntegral (fun r ↦ (coeffCLM kFin.succ w).comp (sigFieldCLM (Δ r))) x (s, t) =
        youngIntegral (0 : ℝ → EuclideanSpace ℝ ι →L[ℝ] ℝ) x (s, t) := by
      refine youngIntegral_congr_uIcc (fun r hr v ↦ ?_) fun _ _ ↦ rfl
      have hr_ab : r ∈ Icc a b := uIcc_subset_Icc hs ht hr
      change ((coeffCLM kFin.succ w) (sigFieldCLM (Δ r) v)) = 0
      rw [coeffCLM_apply, coeff_sigFieldCLM_succ]
      have h0 : (Δ r).coeff kFin.castSucc (Fin.init w) = 0 :=
        congrFun (ih (by omega) r hr_ab) (Fin.init w)
      rw [h0, zero_mul]
    rw [hcongr, youngIntegral_zero_left]

/-- **Chen's multiplicative relation on subintervals.** For a continuous bounded-variation path
$x$ on $[a, b]$ and all $s, u, t \in [a, b]$,
$S_N(x)_{s, u} \otimes S_N(x)_{u, t} = S_N(x)_{s, t}$. -/
theorem truncatedSignature_mul_truncatedSignature {N : ℕ} {x : ℝ → EuclideanSpace ℝ ι}
    {a b s u t : ℝ} (hx_cont : ContinuousOn x (Icc a b)) (hx_bv : BoundedVariationOn x (Icc a b))
    (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) (ht : t ∈ Icc a b) :
    truncatedSignature N x s u * truncatedSignature N x u t = truncatedSignature N x s t := by
  have hx_var : HasFinitePVariationOn 1 x (Icc a b) :=
    (hasFinitePVariationOn_one_iff x (Icc a b)).mpr hx_bv
  have hS_cont := continuousOn_truncatedSignature (N := N) hx_cont hx_bv hs
  have hS_var := hasFinitePVariationOn_one_truncatedSignature (N := N) hx_cont hx_bv hs
  have hchasles := isChaslesAdditiveOn_youngIntegral_of_pVar zero_lt_one zero_lt_one
    (by norm_num : (1 : ℝ) < 1 / 1 + 1 / 1)
    (Y := fun τ ↦ sigFieldCLM (truncatedSignature N x s τ))
    (sigFieldCLM.continuous.comp_continuousOn hS_cont)
    (hasFinitePVariationOn_sigFieldCLM_comp hS_var) hx_cont hx_var
  have heq : ∀ r ∈ Icc a b, truncatedSignature N x s r =
      truncatedSignature N x s u +
        youngIntegral (fun τ ↦ sigFieldCLM (truncatedSignature N x s τ)) x (u, r) := fun r hr ↦ by
    rw [truncatedSignature_eq_one_add_youngIntegral hx_cont hx_bv hs hr,
      truncatedSignature_eq_one_add_youngIntegral hx_cont hx_bv hs hu]
    change 1 + youngIntegral (fun τ ↦ sigFieldCLM (truncatedSignature N x s τ)) x (s, r) =
      (1 + youngIntegral (fun τ ↦ sigFieldCLM (truncatedSignature N x s τ)) x (s, u)) +
        youngIntegral (fun τ ↦ sigFieldCLM (truncatedSignature N x s τ)) x (u, r)
    rw [hchasles hs hu hr, add_assoc]
  exact (eqOn_truncatedSignature_of_youngIntegral_eq hx_cont hx_bv hu hS_cont
    (boundedVariationOn_truncatedSignature hx_cont hx_bv hs) heq ht).symm

private lemma sigPicard_congr_uIcc {N : ℕ} (m : ℕ) {x₁ x₂ : ℝ → EuclideanSpace ℝ ι} {s t : ℝ}
    (hx : EqOn x₁ x₂ (uIcc s t)) :
    ∀ r ∈ uIcc s t, sigPicard N m x₁ s r = sigPicard N m x₂ s r := by
  induction m with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro r hr
    have hsub : uIcc s r ⊆ uIcc s t := uIcc_subset_uIcc left_mem_uIcc hr
    rw [sigPicard_succ, sigPicard_succ]
    congr 1
    exact youngIntegral_congr_uIcc (fun τ hτ _ ↦ by rw [ih τ (hsub hτ)]) (hx.mono hsub)

private lemma sigPicard_shift_add_const {N : ℕ} (m : ℕ) {z y : ℝ → EuclideanSpace ℝ ι}
    {T₁ T₂ : ℝ} (v₀ : EuclideanSpace ℝ ι)
    (hz : ∀ s ∈ Icc T₁ (T₁ + T₂), z s = y (s - T₁) + v₀) :
    ∀ r ∈ Icc 0 T₂, sigPicard N m z T₁ (T₁ + r) = sigPicard N m y 0 r := by
  induction m with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro r hr
    rw [sigPicard_succ, sigPicard_succ, youngIntegral_apply, youngIntegral_apply]
    congr 1
    have hT₁r : T₁ ≤ T₁ + r := by linarith [hr.1]
    refine sewingMap_congr_dyadic hT₁r hr.1 fun n ↦ ?_
    rw [dyadicGermSum_apply, dyadicGermSum_apply, partitionGermSum_def, partitionGermSum_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnode : ∀ k : Fin (2 ^ n + 1),
        dyadicInterpNode n T₁ (T₁ + r) k = T₁ + dyadicInterpNode n 0 r k := fun k ↦ by
      simp only [dyadicInterpNode_apply]; ring
    have h1_0r := dyadicInterpNode_mem_Icc n hr.1 i.castSucc
    have h2_0r := dyadicInterpNode_mem_Icc n hr.1 i.succ
    have h1_mem : T₁ + dyadicInterpNode n 0 r i.castSucc ∈ Icc T₁ (T₁ + T₂) :=
      ⟨by linarith [h1_0r.1], by linarith [h1_0r.2, hr.2]⟩
    have h2_mem : T₁ + dyadicInterpNode n 0 r i.succ ∈ Icc T₁ (T₁ + T₂) :=
      ⟨by linarith [h2_0r.1], by linarith [h2_0r.2, hr.2]⟩
    simp only [youngGerm_apply, hnode i.castSucc, hnode i.succ,
      ih _ ⟨h1_0r.1, h1_0r.2.trans hr.2⟩, hz _ h1_mem, hz _ h2_mem, add_sub_cancel_left]
    rw [add_sub_add_right_eq_sub]

/-- **Chen's concatenation relation.** If $T_1, T_2 \ge 0$ and $x, y$ are continuous of bounded
variation on $[0, T_1]$ and $[0, T_2]$ respectively, then
$S_N(x \sqcup_{T_1} y)_{0, T_1 + T_2} = S_N(x)_{0, T_1} \otimes S_N(y)_{0, T_2}$. -/
theorem truncatedSignature_pathConcat {N : ℕ} {x y : ℝ → EuclideanSpace ℝ ι} {T₁ T₂ : ℝ}
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (hx_cont : ContinuousOn x (Icc 0 T₁)) (hx_bv : BoundedVariationOn x (Icc 0 T₁))
    (hy_cont : ContinuousOn y (Icc 0 T₂)) (hy_bv : BoundedVariationOn y (Icc 0 T₂)) :
    truncatedSignature N (pathConcat x y T₁) 0 (T₁ + T₂) =
      truncatedSignature N x 0 T₁ * truncatedSignature N y 0 T₂ := by
  let z := pathConcat x y T₁
  have hz_cont := continuousOn_pathConcat hT₁ hT₂ hx_cont hy_cont
  have hz_bv := boundedVariationOn_pathConcat hT₁ hT₂ hx_bv hy_bv
  have h0_mem : (0 : ℝ) ∈ Icc 0 (T₁ + T₂) := ⟨le_rfl, by positivity⟩
  have hT₁_mem : T₁ ∈ Icc 0 (T₁ + T₂) := ⟨hT₁, by linarith⟩
  have hsum_mem : T₁ + T₂ ∈ Icc 0 (T₁ + T₂) := ⟨by positivity, le_rfl⟩
  rw [← truncatedSignature_mul_truncatedSignature hz_cont hz_bv h0_mem hT₁_mem hsum_mem]
  congr 1
  · rw [truncatedSignature_def, truncatedSignature_def]
    exact sigPicard_congr_uIcc N (fun s hs ↦ pathConcat_apply_of_le x y (uIcc_of_le hT₁ ▸ hs).2)
      T₁ right_mem_uIcc
  · rw [truncatedSignature_def, truncatedSignature_def]
    exact sigPicard_shift_add_const N (x T₁ - y 0)
      (fun s hs ↦ by rw [pathConcat_apply_of_ge x y hs.1]; abel) T₂ ⟨hT₂, le_rfl⟩

end StabilizationAndChen

end RoughPath
