module

public import PaperLib.Analysis.Normed.BanachFrame.Defs
public import PaperLib.Analysis.Normed.BanachFrame.Grunblum
public import PaperLib.Analysis.SchauderFrame.Basic

/-!
# Linear Atomic Decompositions, AK Equivalence with Banach Frames, and Direct Sums

This module develops linear atomic decompositions for normed and Banach spaces relative to a
BK-space `(M_d, ι)` following Casazza, Han, and Larson, their AK-space equivalence and
Banach–Steinhaus synthesis criterion with Gröchenig Banach frames
(`PaperLib.NormedSpace.IsBanachFrameWithBounds`), direct-sum product interlacing on `M_d × N_d`,
and concrete witnesses on `ℓ^p` and `c₀`.

## Main definitions

* `PaperLib.NormedSpace.IsAtomicDecomposition`, `PaperLib.NormedSpace.IsAtomicDecompositionOf`:
  linear atomic decompositions with explicit or existential bounds relative to a BK-space.
* `PaperLib.NormedSpace.IsAtomicDecomposition.analysisCLM`: bounded bi-Lipschitz analysis operator
  `X →L[𝕜] M_d` associated with an atomic decomposition.
* `PaperLib.NormedSpace.interlaceSeqLM`, `PaperLib.NormedSpace.interlaceProdDual`,
  `PaperLib.NormedSpace.interlaceProdVec`: even–odd coordinate interlacing on `M_d × N_d` and
  `X × Y`.

## Main results

* **Analysis operator, Schauder frame link, and transport**:
  `PaperLib.NormedSpace.IsAtomicDecomposition.isSchauderFrame`,
  `PaperLib.NormedSpace.IsAtomicDecomposition.opNorm_analysisCLM_le`,
  `PaperLib.NormedSpace.IsAtomicDecomposition.antilipschitzWith_analysisCLM`,
  `PaperLib.NormedSpace.IsAtomicDecomposition.isClosedEmbedding_analysisCLM`,
  `PaperLib.NormedSpace.IsAtomicDecomposition.map_equiv`.
* **AK-space / `SchauderBasis` equivalence and synthesis criterion**:
  `PaperLib.NormedSpace.isBanachFrameWithBounds_iff_isAtomicDecomposition_of_isAKSpace`,
  `PaperLib.NormedSpace.isBanachFrameWithBounds_iff_isAtomicDecomposition`,
  `PaperLib.NormedSpace.existsUnique_banachFrame_synthesis_iff`,
  `PaperLib.SchauderBasis.isAtomicDecomposition`,
  `PaperLib.SchauderBasis.isAtomicDecompositionOf`,
  `PaperLib.SchauderBasis.isAtomicDecomposition_coordToSeqLM`.
* **Direct-sum product interlacing**:
  `PaperLib.NormedSpace.isBKSpace_interlaceSeqLM`,
  `PaperLib.NormedSpace.isAKSpace_interlaceSeqLM`,
  `PaperLib.NormedSpace.sum_range_interlaceProd`,
  `PaperLib.NormedSpace.IsAtomicDecomposition.prod`,
  `PaperLib.NormedSpace.IsAtomicDecompositionOf.prod`.
* **Concrete `ℓ^p` and `c₀` witnesses and separating counterexamples**:
  `PaperLib.NormedSpace.isAtomicDecomposition_lp`,
  `PaperLib.NormedSpace.isAtomicDecomposition_lp_two_real`,
  `PaperLib.NormedSpace.isAtomicDecomposition_c0`,
  `PaperLib.NormedSpace.isAtomicDecomposition_lp_two_prod_lp_one`,
  `PaperLib.NormedSpace.not_isAtomicDecomposition_zero_dual`,
  `PaperLib.NormedSpace.exists_isAtomicDecomposition_lp_two_not_exists_synthesis`.

## References

* K. Gröchenig, *Describing functions: Atomic decompositions versus frames*, Monatsh. Math. 112
  (1991), 1–42, `doi:10.1007/bf01321715`.
* P. G. Casazza, D. Han, and D. R. Larson, *Frames for Banach spaces*, Contemp. Math. 247 (1999),
  149–182, `doi:10.1090/conm/247/03801`.
* O. Christensen, *Frames and Bases*, Birkhäuser, 2008, `doi:10.1007/978-0-8176-4678-3`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal ZeroAtInfty

namespace PaperLib.NormedSpace

open _root_.NormedSpace

/-! ### Section 1: Atomic decompositions and analysis operators -/

private lemma map_equiv_norm_bounds {𝕜 M_d X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup M_d] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (T : X ≃L[𝕜] Y) {y : Y} {c : M_d}
    (hlow : a * ‖T.symm y‖ ≤ ‖c‖) (hup : ‖c‖ ≤ b * ‖T.symm y‖) :
    (a / max ‖(T : X →L[𝕜] Y)‖ 1) * ‖y‖ ≤ ‖c‖ ∧
      ‖c‖ ≤ (b * max ‖(T.symm : Y →L[𝕜] X)‖ 1) * ‖y‖ := by
  have hM1 : 0 < max ‖(T : X →L[𝕜] Y)‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ hM1]
    calc a * ‖y‖
        = a * ‖T (T.symm y)‖ := by rw [T.apply_symm_apply]
      _ ≤ a * (‖(T : X →L[𝕜] Y)‖ * ‖T.symm y‖) :=
          mul_le_mul_of_nonneg_left ((T : X →L[𝕜] Y).le_opNorm _) ha.le
      _ ≤ a * (max ‖(T : X →L[𝕜] Y)‖ 1 * ‖T.symm y‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) ha.le
      _ = (a * ‖T.symm y‖) * max ‖(T : X →L[𝕜] Y)‖ 1 := by ring
      _ ≤ ‖c‖ * max ‖(T : X →L[𝕜] Y)‖ 1 := mul_le_mul_of_nonneg_right hlow hM1.le
  · calc ‖c‖
        ≤ b * ‖T.symm y‖ := hup
      _ ≤ b * (‖(T.symm : Y →L[𝕜] X)‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left ((T.symm : Y →L[𝕜] X).le_opNorm y) hb.le
      _ ≤ b * (max ‖(T.symm : Y →L[𝕜] X)‖ 1 * ‖y‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg y)) hb.le
      _ = b * max ‖(T.symm : Y →L[𝕜] X)‖ 1 * ‖y‖ := by ring

section FrameAndAtomic

variable {𝕜 M_d X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup M_d] [NormedSpace 𝕜 M_d]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

private noncomputable def mkAnalysisCLM {ι : M_d →ₗ[𝕜] (ℕ → 𝕜)} (hBK : SequenceSpace.IsBKSpace ι)
    (g : ℕ → StrongDual 𝕜 X) (b : ℝ) (hmem : ∀ x : X, (fun n ↦ g n x) ∈ Set.range ι)
    (hupper : ∀ (x : X) (c : M_d), ι c = (fun n ↦ g n x) → ‖c‖ ≤ b * ‖x‖) :
    X →L[𝕜] M_d := by
  let f : X → M_d := fun x ↦ (hmem x).choose
  have hf (x : X) : ι (f x) = fun n ↦ g n x := (hmem x).choose_spec
  let L : X →ₗ[𝕜] M_d :=
    { toFun := f
      map_add' x y := hBK.injective <| funext fun n ↦ by
        simp [congrFun (hf x) n, congrFun (hf y) n, congrFun (hf (x + y)) n]
      map_smul' r x := hBK.injective <| funext fun n ↦ by
        simp [congrFun (hf x) n, congrFun (hf (r • x)) n] }
  exact LinearMap.mkContinuous L b fun x ↦ hupper x (f x) (hf x)

private lemma mkAnalysisCLM_seq {ι : M_d →ₗ[𝕜] (ℕ → 𝕜)} (hBK : SequenceSpace.IsBKSpace ι)
    (g : ℕ → StrongDual 𝕜 X) (b : ℝ) (hmem : ∀ x : X, (fun n ↦ g n x) ∈ Set.range ι)
    (hupper : ∀ (x : X) (c : M_d), ι c = (fun n ↦ g n x) → ‖c‖ ≤ b * ‖x‖) (x : X) :
    ι (mkAnalysisCLM hBK g b hmem hupper x) = fun n ↦ g n x :=
  (hmem x).choose_spec

private lemma antilipschitzWith_of_lower_le_norm {θ : X →L[𝕜] M_d} {a : ℝ} (ha : 0 < a)
    (hlow : ∀ x : X, a * ‖x‖ ≤ ‖θ x‖) :
    AntilipschitzWith (Real.toNNReal a⁻¹) θ := by
  refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
  rw [Real.coe_toNNReal a⁻¹ (inv_nonneg.mpr ha.le), dist_eq_norm, dist_eq_norm,
    ← map_sub, le_inv_mul_iff₀ ha]
  exact hlow (x - y)

/-- A pair `(g, ω)` consisting of `g : ℕ → StrongDual 𝕜 X` and `ω : ℕ → X` is an **atomic
decomposition** for `X` with respect to `(M_d, ι)` with bounds `a` and `b` if `(M_d, ι)` is a
BK-space, `0 < a`, `0 < b`, every `(g n x)_n` lies in `Set.range ι` with `a * ‖x‖ ≤ ‖c‖ ≤ b * ‖x‖`,
and `∑ k ∈ Finset.range N, g k x • ω k → x` for every `x : X`. -/
def IsAtomicDecomposition (ι : M_d →ₗ[𝕜] (ℕ → 𝕜)) (g : ℕ → StrongDual 𝕜 X)
    (ω : ℕ → X) (a b : ℝ) : Prop :=
  SequenceSpace.IsBKSpace ι ∧ 0 < a ∧ 0 < b ∧
    (∀ x : X, (fun n ↦ g n x) ∈ Set.range ι) ∧
    (∀ (x : X) (c : M_d), ι c = (fun n ↦ g n x) → a * ‖x‖ ≤ ‖c‖ ∧ ‖c‖ ≤ b * ‖x‖) ∧
    ∀ x : X, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, g k x • ω k) atTop (𝓝 x)

/-- Existential-bounds wrapper for `IsAtomicDecomposition`. -/
def IsAtomicDecompositionOf (ι : M_d →ₗ[𝕜] (ℕ → 𝕜)) (g : ℕ → StrongDual 𝕜 X)
    (ω : ℕ → X) : Prop :=
  ∃ a b : ℝ, IsAtomicDecomposition ι g ω a b

lemma isAtomicDecomposition_def {ι : M_d →ₗ[𝕜] (ℕ → 𝕜)} {g : ℕ → StrongDual 𝕜 X}
    {ω : ℕ → X} {a b : ℝ} :
    IsAtomicDecomposition ι g ω a b ↔
      SequenceSpace.IsBKSpace ι ∧ 0 < a ∧ 0 < b ∧
        (∀ x : X, (fun n ↦ g n x) ∈ Set.range ι) ∧
        (∀ (x : X) (c : M_d), ι c = (fun n ↦ g n x) → a * ‖x‖ ≤ ‖c‖ ∧ ‖c‖ ≤ b * ‖x‖) ∧
        ∀ x : X, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, g k x • ω k) atTop (𝓝 x) :=
  Iff.rfl

@[grind =]
lemma isAtomicDecomposition_iff {ι : M_d →ₗ[𝕜] (ℕ → 𝕜)} {g : ℕ → StrongDual 𝕜 X}
    {ω : ℕ → X} {a b : ℝ} :
    IsAtomicDecomposition ι g ω a b ↔
      SequenceSpace.IsBKSpace ι ∧ 0 < a ∧ 0 < b ∧
        (∀ x : X, (fun n ↦ g n x) ∈ Set.range ι) ∧
        (∀ (x : X) (c : M_d), ι c = (fun n ↦ g n x) → a * ‖x‖ ≤ ‖c‖ ∧ ‖c‖ ≤ b * ‖x‖) ∧
        ∀ x : X, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, g k x • ω k) atTop (𝓝 x) :=
  Iff.rfl

lemma isAtomicDecompositionOf_def {ι : M_d →ₗ[𝕜] (ℕ → 𝕜)} {g : ℕ → StrongDual 𝕜 X}
    {ω : ℕ → X} :
    IsAtomicDecompositionOf ι g ω ↔ ∃ a b : ℝ, IsAtomicDecomposition ι g ω a b :=
  Iff.rfl

@[grind =]
lemma isAtomicDecompositionOf_iff {ι : M_d →ₗ[𝕜] (ℕ → 𝕜)} {g : ℕ → StrongDual 𝕜 X}
    {ω : ℕ → X} :
    IsAtomicDecompositionOf ι g ω ↔ ∃ a b : ℝ, IsAtomicDecomposition ι g ω a b :=
  Iff.rfl

namespace IsAtomicDecomposition

variable {ι : M_d →ₗ[𝕜] (ℕ → 𝕜)} {g : ℕ → StrongDual 𝕜 X} {ω : ℕ → X} {a b : ℝ}

lemma isBKSpace (h : IsAtomicDecomposition ι g ω a b) : SequenceSpace.IsBKSpace ι := h.1

lemma lower_pos (h : IsAtomicDecomposition ι g ω a b) : 0 < a := h.2.1

lemma upper_pos (h : IsAtomicDecomposition ι g ω a b) : 0 < b := h.2.2.1

lemma mem_range (h : IsAtomicDecomposition ι g ω a b) (x : X) :
    (fun n ↦ g n x) ∈ Set.range ι := h.2.2.2.1 x

lemma bounds (h : IsAtomicDecomposition ι g ω a b) {x : X} {c : M_d}
    (hc : ι c = fun n ↦ g n x) : a * ‖x‖ ≤ ‖c‖ ∧ ‖c‖ ≤ b * ‖x‖ :=
  h.2.2.2.2.1 x c hc

lemma tendsto_sum (h : IsAtomicDecomposition ι g ω a b) (x : X) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, g k x • ω k) atTop (𝓝 x) :=
  h.2.2.2.2.2 x

/-- Forget explicit bounds to obtain `IsAtomicDecompositionOf`. -/
theorem isAtomicDecompositionOf (h : IsAtomicDecomposition ι g ω a b) :
    IsAtomicDecompositionOf ι g ω := ⟨a, b, h⟩

/-- Every atomic decomposition `(g, ω)` induces a `NormedSpace.IsSchauderFrame 𝕜 ω g` on `X`. -/
theorem isSchauderFrame (h : IsAtomicDecomposition ι g ω a b) : IsSchauderFrame 𝕜 ω g :=
  isSchauderFrame_iff.mpr h.tendsto_sum

/-- The continuous linear analysis operator `θ_g : X →L[𝕜] M_d` of an atomic decomposition,
uniquely characterized by `ι (θ_g x) = fun n ↦ g n x`. -/
noncomputable def analysisCLM (h : IsAtomicDecomposition ι g ω a b) : X →L[𝕜] M_d :=
  mkAnalysisCLM h.isBKSpace g b h.mem_range fun x c hc ↦ (h.bounds (x := x) (c := c) hc).2

@[simp, grind =]
theorem analysisCLM_seq (h : IsAtomicDecomposition ι g ω a b) (x : X) :
    ι (h.analysisCLM x) = fun n ↦ g n x :=
  mkAnalysisCLM_seq h.isBKSpace g b h.mem_range
    (fun x c hc ↦ (h.bounds (x := x) (c := c) hc).2) x

/-- Any `c : M_d` with sequence `fun n ↦ g n x` equals `h.analysisCLM x`. -/
theorem eq_analysisCLM_of_seq_eq (h : IsAtomicDecomposition ι g ω a b) {x : X} {c : M_d}
    (hc : ι c = fun n ↦ g n x) : c = h.analysisCLM x :=
  h.isBKSpace.injective (hc.trans (h.analysisCLM_seq x).symm)

/-- Lower bound `a * ‖x‖ ≤ ‖h.analysisCLM x‖`. -/
theorem lower_le_norm_analysisCLM (h : IsAtomicDecomposition ι g ω a b) (x : X) :
    a * ‖x‖ ≤ ‖h.analysisCLM x‖ :=
  (h.bounds (h.analysisCLM_seq x)).1

/-- Upper bound `‖h.analysisCLM x‖ ≤ b * ‖x‖`. -/
theorem norm_analysisCLM_le (h : IsAtomicDecomposition ι g ω a b) (x : X) :
    ‖h.analysisCLM x‖ ≤ b * ‖x‖ :=
  (h.bounds (h.analysisCLM_seq x)).2

/-- Operator-norm bound `‖h.analysisCLM‖ ≤ b`. -/
theorem opNorm_analysisCLM_le (h : IsAtomicDecomposition ι g ω a b) : ‖h.analysisCLM‖ ≤ b :=
  h.analysisCLM.opNorm_le_bound h.upper_pos.le h.norm_analysisCLM_le

/-- `h.analysisCLM` is `a⁻¹`-anti-Lipschitz. -/
theorem antilipschitzWith_analysisCLM (h : IsAtomicDecomposition ι g ω a b) :
    AntilipschitzWith (Real.toNNReal a⁻¹) h.analysisCLM :=
  antilipschitzWith_of_lower_le_norm h.lower_pos h.lower_le_norm_analysisCLM

/-- `h.analysisCLM` is injective. -/
theorem analysisCLM_injective (h : IsAtomicDecomposition ι g ω a b) :
    Function.Injective h.analysisCLM :=
  h.antilipschitzWith_analysisCLM.injective

/-- When `X` is complete, `h.analysisCLM` is a closed embedding into `M_d`. -/
theorem isClosedEmbedding_analysisCLM [CompleteSpace X] (h : IsAtomicDecomposition ι g ω a b) :
    IsClosedEmbedding h.analysisCLM :=
  h.antilipschitzWith_analysisCLM.isClosedEmbedding h.analysisCLM.uniformContinuous

/-- On a nontrivial normed space `X`, the bounds satisfy `a ≤ b`. -/
theorem le_bound [Nontrivial X] (h : IsAtomicDecomposition ι g ω a b) : a ≤ b := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  exact le_of_mul_le_mul_right
    ((h.lower_le_norm_analysisCLM x).trans (h.norm_analysisCLM_le x)) (norm_pos_iff.mpr hx)

/-- Monotonicity of atomic decomposition bounds under decreasing `a > 0` and increasing `b`. -/
theorem mono_bounds (h : IsAtomicDecomposition ι g ω a b) {a' b' : ℝ}
    (ha' : 0 < a') (haa' : a' ≤ a) (hbb' : b ≤ b') :
    IsAtomicDecomposition ι g ω a' b' :=
  ⟨h.isBKSpace, ha', h.upper_pos.trans_le hbb', h.mem_range, fun x c hc ↦
    ⟨(mul_le_mul_of_nonneg_right haa' (norm_nonneg x)).trans (h.bounds (x := x) (c := c) hc).1,
      (h.bounds (x := x) (c := c) hc).2.trans (mul_le_mul_of_nonneg_right hbb' (norm_nonneg x))⟩,
    h.tendsto_sum⟩

/-- Transporting an atomic decomposition along a continuous linear equivalence `T : X ≃L[𝕜] Y`. -/
theorem map_equiv (h : IsAtomicDecomposition ι g ω a b) (T : X ≃L[𝕜] Y) :
    IsAtomicDecomposition ι (fun n ↦ (g n).comp T.symm.toContinuousLinearMap)
      (fun n ↦ T (ω n))
      (a / max ‖(T : X →L[𝕜] Y)‖ 1) (b * max ‖(T.symm : Y →L[𝕜] X)‖ 1) := by
  refine ⟨h.isBKSpace, div_pos h.lower_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)),
    mul_pos h.upper_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)),
    fun y ↦ h.mem_range (T.symm y), fun y c hc ↦ ?_,
    isSchauderFrame_iff.mp (h.isSchauderFrame.map_equiv T)⟩
  obtain ⟨hlow, hup⟩ := h.bounds (x := T.symm y) (c := c) hc
  exact map_equiv_norm_bounds h.lower_pos h.upper_pos T hlow hup

end IsAtomicDecomposition

end FrameAndAtomic

/-! ### Section 2: Equivalence on AK-spaces / `SchauderBasis` and Banach–Steinhaus synthesis -/

section AKEquivalence

variable {𝕜 M_d X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup M_d] [NormedSpace 𝕜 M_d]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- In an AK-space `(M_d, ι)` with unit coordinate vectors `e : ℕ → M_d` (`∀ k, ι (e k) =
unitSeq k`), `(g, S)` is a Banach frame with bounds `a ≤ b` if and only if `a ≤ b` and
`(g, fun n ↦ S (e n))` is an atomic decomposition with bounds `a, b`. -/
theorem isBanachFrameWithBounds_iff_isAtomicDecomposition_of_isAKSpace {ι : M_d →ₗ[𝕜] (ℕ → 𝕜)}
    (hAK : SequenceSpace.IsAKSpace ι) {e : ℕ → M_d} (he : ∀ k, ι (e k) = SequenceSpace.unitSeq k)
    {g : ℕ → StrongDual 𝕜 X} {S : M_d →L[𝕜] X} {a b : ℝ} :
    IsBanachFrameWithBounds 𝕜 ι g S a b ↔
      a ≤ b ∧ IsAtomicDecomposition ι g (fun n ↦ S (e n)) a b := by
  have hS_tendsto (c : M_d) :
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (ι c k) • S (e k)) atTop (𝓝 (S c)) :=
    ((S.continuous.tendsto c).comp (hAK.tendsto_section c e he)).congr fun N ↦ by
      simp [map_sum, map_smul]
  constructor
  · intro hBF
    refine ⟨hBF.bounds_le, hBF.isBKSpace, hBF.lower_pos, hBF.upper_pos,
      fun x ↦ ⟨hBF.analysisCLM x, funext fun k ↦ hBF.ι_analysisCLM_apply x k⟩,
      fun x c hc ↦ ?_, fun x ↦ ?_⟩
    · have hceq : c = hBF.analysisCLM x :=
        hBF.eq_analysisCLM_of_forall_apply_eq fun k ↦ congrFun hc k
      subst hceq
      exact ⟨hBF.lower_mul_norm_le x, hBF.norm_analysisCLM_le x⟩
    · have ht := hS_tendsto (hBF.analysisCLM x)
      rw [hBF.reconstruct x] at ht
      exact ht.congr fun N ↦ Finset.sum_congr rfl fun k _ ↦ by
        rw [hBF.ι_analysisCLM_apply x k]
  · rintro ⟨hab, hAD⟩
    refine isBanachFrameWithBounds_iff.mpr ⟨hAD.isBKSpace, hAD.lower_pos, hab, fun x ↦ ?_⟩
    obtain ⟨c, hc⟩ := hAD.mem_range x
    refine ⟨c, fun k ↦ congrFun hc k, (hAD.bounds hc).1, (hAD.bounds hc).2, ?_⟩
    have ht1 : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, g k x • S (e k)) atTop (𝓝 (S c)) :=
      (hS_tendsto c).congr fun N ↦ Finset.sum_congr rfl fun k _ ↦ by rw [congrFun hc k]
    exact tendsto_nhds_unique ht1 (hAD.tendsto_sum x)

/-- **Casazza–Han–Larson AK-space equivalence**: when the unit coordinate vectors `e :
SchauderBasis 𝕜 M_d` (`∀ k, ι (e k) = SequenceSpace.unitSeq k`) form a `SchauderBasis` of `M_d`,
`(g, S)` is a Banach frame with bounds `a ≤ b` if and only if `a ≤ b` and `(g, fun n ↦ S (e n))`
is an atomic decomposition with bounds `a, b`. -/
theorem isBanachFrameWithBounds_iff_isAtomicDecomposition {ι : M_d →ₗ[𝕜] (ℕ → 𝕜)}
    (e : SchauderBasis 𝕜 M_d) (he : ∀ k, ι (e k) = SequenceSpace.unitSeq k)
    {g : ℕ → StrongDual 𝕜 X} {S : M_d →L[𝕜] X} {a b : ℝ} :
    IsBanachFrameWithBounds 𝕜 ι g S a b ↔
      a ≤ b ∧ IsAtomicDecomposition ι g (fun n ↦ S (e n)) a b := by
  by_cases hBK : SequenceSpace.IsBKSpace ι
  · exact isBanachFrameWithBounds_iff_isAtomicDecomposition_of_isAKSpace
      (SequenceSpace.isAKSpace_of_schauderBasis hBK e he) he
  · exact ⟨fun h ↦ (hBK h.isBKSpace).elim, fun h ↦ (hBK h.2.isBKSpace).elim⟩

/-- **Banach–Steinhaus synthesis criterion**: over Banach spaces `M_d` and `X` where `(M_d, ι)` is
an AK-space with unit vectors `e`, an atomic decomposition `(g, ω)` with bounds `a ≤ b` admits a
(unique) continuous linear synthesis operator `S : M_d →L[𝕜] X` satisfying `∀ n, S (e n) = ω n`
and `IsBanachFrameWithBounds 𝕜 ι g S a b` if and only if `∑ k ∈ Finset.range N, (ι c k) • ω k`
converges in `X` for every `c : M_d`. -/
theorem existsUnique_banachFrame_synthesis_iff [CompleteSpace M_d]
    {ι : M_d →ₗ[𝕜] (ℕ → 𝕜)} (hAK : SequenceSpace.IsAKSpace ι)
    {e : ℕ → M_d} (he : ∀ k, ι (e k) = SequenceSpace.unitSeq k)
    {g : ℕ → StrongDual 𝕜 X} {ω : ℕ → X} {a b : ℝ} (hab : a ≤ b)
    (hAD : IsAtomicDecomposition ι g ω a b) :
    (∃! S : M_d →L[𝕜] X, (∀ n, S (e n) = ω n) ∧ IsBanachFrameWithBounds 𝕜 ι g S a b) ↔
      ∀ c : M_d, ∃ y : X, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (ι c k) • ω k) atTop (𝓝 y) := by
  have huniq : ∀ S₁ S₂ : M_d →L[𝕜] X,
      (∀ n, S₁ (e n) = ω n) → (∀ n, S₂ (e n) = ω n) → S₁ = S₂ := fun S₁ S₂ h₁ h₂ ↦ by
    ext c
    have ht (S : M_d →L[𝕜] X) (hS : ∀ n, S (e n) = ω n) :
        Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (ι c k) • ω k) atTop (𝓝 (S c)) :=
      ((S.continuous.tendsto c).comp (hAK.tendsto_section c e he)).congr fun N ↦ by
        simp [map_sum, map_smul, hS]
    exact tendsto_nhds_unique (ht S₁ h₁) (ht S₂ h₂)
  constructor
  · rintro ⟨S, ⟨hSe, -⟩, -⟩ c
    exact ⟨S c, ((S.continuous.tendsto c).comp (hAK.tendsto_section c e he)).congr fun N ↦ by
      simp [map_sum, map_smul, hSe]⟩
  · intro hconv
    let T : ℕ → M_d →L[𝕜] X := fun N ↦
      ∑ k ∈ Finset.range N, (hAK.isBKSpace.coordCLM k).smulRight (ω k)
    have hT_apply (N : ℕ) (c : M_d) : T N c = ∑ k ∈ Finset.range N, (ι c k) • ω k := by
      simp [T, _root_.sum_apply, ContinuousLinearMap.smulRight_apply]
    let f : M_d → X := fun c ↦ (hconv c).choose
    have hf (c : M_d) : Tendsto (fun N ↦ T N c) atTop (𝓝 (f c)) := by
      simpa only [hT_apply] using (hconv c).choose_spec
    have hbdd : ∀ c : M_d, ∃ C : ℝ, ∀ N, ‖T N c‖ ≤ C := fun c ↦ by
      obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
        (Metric.isBounded_range_of_tendsto _ (hf c))
      exact ⟨M, fun N ↦ hM (T N c) ⟨N, rfl⟩⟩
    obtain ⟨C, hC⟩ := banach_steinhaus hbdd
    let L : M_d →ₗ[𝕜] X :=
      { toFun := f
        map_add' c d := tendsto_nhds_unique (hf (c + d)) <|
          ((hf c).add (hf d)).congr fun N ↦ ((T N).map_add c d).symm
        map_smul' r c := by
          rw [RingHom.id_apply]
          exact tendsto_nhds_unique (hf (r • c)) <|
            ((hf c).const_smul r).congr fun N ↦ ((T N).map_smul r c).symm }
    let S : M_d →L[𝕜] X := LinearMap.mkContinuous L C fun c ↦
      le_of_tendsto (hf c).norm <| Eventually.of_forall fun N ↦
        ((T N).le_opNorm c).trans (mul_le_mul_of_nonneg_right (hC N) (norm_nonneg c))
    have hSe (n : ℕ) : S (e n) = ω n := by
      refine tendsto_nhds_unique (hf (e n)) (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_gt_atTop n] with N hN
      rw [hT_apply, Finset.sum_eq_single n]
      · simp [he]
      · intro k _ hkn; rw [he n, SequenceSpace.unitSeq_ne hkn, zero_smul]
      · intro hn; exact (hn (Finset.mem_range.mpr hN)).elim
    have hBF : IsBanachFrameWithBounds 𝕜 ι g S a b := by
      rw [isBanachFrameWithBounds_iff_isAtomicDecomposition_of_isAKSpace hAK he]
      exact ⟨hab, by simpa only [hSe] using hAD⟩
    exact ⟨S, ⟨hSe, hBF⟩, fun S' hS' ↦ huniq S' S hS'.1 hSe⟩

end AKEquivalence

end PaperLib.NormedSpace

/-! ### Section 3: Tight atomic decompositions from a `SchauderBasis` -/

namespace PaperLib.SchauderBasis

open _root_.SchauderBasis PaperLib.NormedSpace

section FromBasis

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Every `SchauderBasis 𝕜 X` induces a tight (`a = b = 1`) atomic decomposition with respect to
its genuine coordinate sequence space `(CoordSeqSpace B, coordSeqToSeqLM B)`. -/
theorem isAtomicDecomposition (B : SchauderBasis 𝕜 X) :
    IsAtomicDecomposition (coordSeqToSeqLM B) B.coord B 1 1 := by
  refine ⟨isBKSpace_coordSeqToSeqLM B, zero_lt_one, zero_lt_one,
    fun x ↦ ⟨coordSeqLinearIsometryEquiv B x, funext fun n ↦ by simp⟩, fun x c hc ↦ ?_,
    fun x ↦ by simpa only [_root_.SchauderBasis.proj_apply] using B.tendsto_proj x⟩
  have hceq : c = coordSeqLinearIsometryEquiv B x :=
    coordSeqToSeqLM_injective B (hc.trans (funext fun n ↦ by simp))
  subst hceq
  simp [(coordSeqLinearIsometryEquiv B).norm_map]

/-- Existential-bounds corollary of `PaperLib.SchauderBasis.isAtomicDecomposition`. -/
theorem isAtomicDecompositionOf (B : SchauderBasis 𝕜 X) :
    IsAtomicDecompositionOf (coordSeqToSeqLM B) B.coord B :=
  (isAtomicDecomposition B).isAtomicDecompositionOf

/-- Every `SchauderBasis 𝕜 X` induces a tight (`a = b = 1`) atomic decomposition with respect to
the direct coordinate embedding `(X, coordToSeqLM B)`. -/
theorem isAtomicDecomposition_coordToSeqLM (B : SchauderBasis 𝕜 X) :
    IsAtomicDecomposition (coordToSeqLM B) B.coord B 1 1 := by
  refine ⟨isBKSpace_coordToSeqLM B, zero_lt_one, zero_lt_one,
    fun x ↦ ⟨x, funext fun n ↦ by simp⟩, fun x c hc ↦ ?_,
    fun x ↦ by simpa only [_root_.SchauderBasis.proj_apply] using B.tendsto_proj x⟩
  have hceq : c = x := coordToSeqLM_injective B (hc.trans (funext fun n ↦ by simp))
  subst hceq
  simp

end FromBasis

end PaperLib.SchauderBasis

/-! ### Section 4: Direct-sum product interlacing on `M_d × N_d` and `X × Y` -/

namespace PaperLib.NormedSpace

open _root_.NormedSpace

section InterlaceLinear

variable {𝕜 M_d N_d : Type*} [Semiring 𝕜]
  [AddCommMonoid M_d] [Module 𝕜 M_d]
  [AddCommMonoid N_d] [Module 𝕜 N_d]

/-- Even–odd coordinate interlacing linear map `M_d × N_d →ₗ[𝕜] (ℕ → 𝕜)` sending `(c, d)` to
`n ↦ if Even n then ι₁ c (n / 2) else ι₂ d (n / 2)`. -/
def interlaceSeqLM (ι₁ : M_d →ₗ[𝕜] (ℕ → 𝕜)) (ι₂ : N_d →ₗ[𝕜] (ℕ → 𝕜)) :
    M_d × N_d →ₗ[𝕜] (ℕ → 𝕜) where
  toFun p n := if Even n then ι₁ p.1 (n / 2) else ι₂ p.2 (n / 2)
  map_add' p q := funext fun n ↦ by by_cases hn : Even n <;> simp [hn]
  map_smul' r p := funext fun n ↦ by by_cases hn : Even n <;> simp [hn]

lemma interlaceSeqLM_def (ι₁ : M_d →ₗ[𝕜] (ℕ → 𝕜)) (ι₂ : N_d →ₗ[𝕜] (ℕ → 𝕜)) :
    interlaceSeqLM ι₁ ι₂ =
      { toFun := fun p n ↦ if Even n then ι₁ p.1 (n / 2) else ι₂ p.2 (n / 2)
        map_add' := fun p q ↦ funext fun n ↦ by by_cases hn : Even n <;> simp [hn]
        map_smul' := fun r p ↦ funext fun n ↦ by by_cases hn : Even n <;> simp [hn] } :=
  (rfl)

lemma interlaceSeqLM_apply (ι₁ : M_d →ₗ[𝕜] (ℕ → 𝕜)) (ι₂ : N_d →ₗ[𝕜] (ℕ → 𝕜))
    (p : M_d × N_d) (n : ℕ) :
    interlaceSeqLM ι₁ ι₂ p n = if Even n then ι₁ p.1 (n / 2) else ι₂ p.2 (n / 2) :=
  (rfl)

@[simp, grind =]
lemma interlaceSeqLM_apply_two_mul (ι₁ : M_d →ₗ[𝕜] (ℕ → 𝕜)) (ι₂ : N_d →ₗ[𝕜] (ℕ → 𝕜))
    (p : M_d × N_d) (k : ℕ) :
    interlaceSeqLM ι₁ ι₂ p (2 * k) = ι₁ p.1 k := by
  simp [interlaceSeqLM_apply]

@[simp, grind =]
lemma interlaceSeqLM_apply_two_mul_add_one (ι₁ : M_d →ₗ[𝕜] (ℕ → 𝕜)) (ι₂ : N_d →ₗ[𝕜] (ℕ → 𝕜))
    (p : M_d × N_d) (k : ℕ) :
    interlaceSeqLM ι₁ ι₂ p (2 * k + 1) = ι₂ p.2 k := by
  have hodd : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [interlaceSeqLM_apply, hodd, hdiv]

/-- `interlaceSeqLM ι₁ ι₂` is injective whenever both `ι₁` and `ι₂` are injective. -/
theorem interlaceSeqLM_injective {ι₁ : M_d →ₗ[𝕜] (ℕ → 𝕜)} {ι₂ : N_d →ₗ[𝕜] (ℕ → 𝕜)}
    (h₁ : Function.Injective ι₁) (h₂ : Function.Injective ι₂) :
    Function.Injective (interlaceSeqLM ι₁ ι₂) := fun p q hpq ↦
  Prod.ext (h₁ (funext fun k ↦ by simpa using congrFun hpq (2 * k)))
    (h₂ (funext fun k ↦ by simpa using congrFun hpq (2 * k + 1)))

end InterlaceLinear

private lemma interlaceSeqLM_unitVec_even {𝕜 M_d N_d : Type*} [Semiring 𝕜] [TopologicalSpace 𝕜]
    [AddCommMonoid M_d] [Module 𝕜 M_d] [TopologicalSpace M_d]
    [AddCommMonoid N_d] [Module 𝕜 N_d]
    {ι₁ : M_d →ₗ[𝕜] (ℕ → 𝕜)} (ι₂ : N_d →ₗ[𝕜] (ℕ → 𝕜))
    (h₁ : SequenceSpace.IsAKSpace ι₁) (m : ℕ) :
    interlaceSeqLM ι₁ ι₂ (h₁.unitVec m, 0) = SequenceSpace.unitSeq (2 * m) := by
  ext j
  by_cases hj : Even j
  · obtain ⟨k, rfl⟩ := hj
    rw [← two_mul, interlaceSeqLM_apply_two_mul, h₁.apply_unitVec,
      SequenceSpace.unitSeq_apply, SequenceSpace.unitSeq_apply]
    by_cases hkm : k = m
    · subst hkm; simp
    · have hne : 2 * k ≠ 2 * m := by omega
      simp [hkm, hne]
  · obtain ⟨k, rfl⟩ : Odd j := Nat.not_even_iff_odd.mp hj
    have hne : 2 * k + 1 ≠ 2 * m := by omega
    rw [interlaceSeqLM_apply_two_mul_add_one, map_zero, Pi.zero_apply,
      SequenceSpace.unitSeq_ne hne]

private lemma interlaceSeqLM_unitVec_odd {𝕜 M_d N_d : Type*} [Semiring 𝕜] [TopologicalSpace 𝕜]
    [AddCommMonoid M_d] [Module 𝕜 M_d]
    [AddCommMonoid N_d] [Module 𝕜 N_d] [TopologicalSpace N_d]
    (ι₁ : M_d →ₗ[𝕜] (ℕ → 𝕜)) {ι₂ : N_d →ₗ[𝕜] (ℕ → 𝕜)}
    (h₂ : SequenceSpace.IsAKSpace ι₂) (m : ℕ) :
    interlaceSeqLM ι₁ ι₂ (0, h₂.unitVec m) = SequenceSpace.unitSeq (2 * m + 1) := by
  ext j
  by_cases hj : Even j
  · obtain ⟨k, rfl⟩ := hj
    rw [← two_mul]
    have hne : 2 * k ≠ 2 * m + 1 := by omega
    rw [interlaceSeqLM_apply_two_mul, map_zero, Pi.zero_apply, SequenceSpace.unitSeq_ne hne]
  · obtain ⟨k, rfl⟩ : Odd j := Nat.not_even_iff_odd.mp hj
    rw [interlaceSeqLM_apply_two_mul_add_one, h₂.apply_unitVec,
      SequenceSpace.unitSeq_apply, SequenceSpace.unitSeq_apply]
    by_cases hkm : k = m <;> simp [hkm]

section InterlaceBKAK

variable {𝕜 M_d N_d : Type*} [Semiring 𝕜] [TopologicalSpace 𝕜]
  [AddCommMonoid M_d] [Module 𝕜 M_d] [TopologicalSpace M_d]
  [AddCommMonoid N_d] [Module 𝕜 N_d] [TopologicalSpace N_d]

/-- Even–odd interlacing of two BK-spaces `(M_d, ι₁)` and `(N_d, ι₂)` is a BK-space on
`M_d × N_d`. -/
theorem isBKSpace_interlaceSeqLM {ι₁ : M_d →ₗ[𝕜] (ℕ → 𝕜)} {ι₂ : N_d →ₗ[𝕜] (ℕ → 𝕜)}
    (h₁ : SequenceSpace.IsBKSpace ι₁) (h₂ : SequenceSpace.IsBKSpace ι₂) :
    SequenceSpace.IsBKSpace (interlaceSeqLM ι₁ ι₂) where
  injective := interlaceSeqLM_injective h₁.injective h₂.injective
  continuous_coord n := by
    by_cases hn : Even n
    · have hfn : (fun p : M_d × N_d ↦ interlaceSeqLM ι₁ ι₂ p n) = fun p ↦ ι₁ p.1 (n / 2) :=
        funext fun p ↦ by simp [interlaceSeqLM_apply, hn]
      rw [hfn]; exact (h₁.continuous_coord (n / 2)).comp continuous_fst
    · have hfn : (fun p : M_d × N_d ↦ interlaceSeqLM ι₁ ι₂ p n) = fun p ↦ ι₂ p.2 (n / 2) :=
        funext fun p ↦ by simp [interlaceSeqLM_apply, hn]
      rw [hfn]; exact (h₂.continuous_coord (n / 2)).comp continuous_snd

private lemma sum_range_interlace_pair {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (u : ℕ → A) (v : ℕ → B) (N : ℕ) :
    (∑ n ∈ Finset.range N, (if Even n then (u (n / 2), (0 : B)) else ((0 : A), v (n / 2)))) =
      (∑ k ∈ Finset.range ((N + 1) / 2), u k, ∑ k ∈ Finset.range (N / 2), v k) := by
  induction N with
  | zero => ext <;> simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hN : Even N
    · rw [ite_eq_left hN]
      obtain ⟨m, rfl⟩ := hN
      have h1 : (m + m + 1) / 2 = m := by omega
      have h2 : (m + m) / 2 = m := by omega
      have h3 : (m + m + 1 + 1) / 2 = m + 1 := by omega
      rw [h1, h2, h3, Finset.sum_range_succ]; ext <;> simp
    · obtain ⟨m, rfl⟩ : Odd N := Nat.not_even_iff_odd.mp hN
      have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      have h2 : (2 * m + 1) / 2 = m := by omega
      have h3 : (2 * m + 1 + 1 + 1) / 2 = m + 1 := by omega
      rw [ite_eq_right hN, h1, h2, h3, Finset.sum_range_succ]
      ext <;> simp [Finset.sum_range_succ]

private lemma tendsto_div_two_atTop : Tendsto (fun N : ℕ ↦ N / 2) atTop atTop :=
  tendsto_atTop.mpr fun m ↦ eventually_atTop.mpr ⟨2 * m, fun N hN ↦ by omega⟩

private lemma tendsto_succ_div_two_atTop : Tendsto (fun N : ℕ ↦ (N + 1) / 2) atTop atTop :=
  tendsto_div_two_atTop.comp (tendsto_add_atTop_nat 1)

/-- Even–odd interlacing of two AK-spaces `(M_d, ι₁)` and `(N_d, ι₂)` is an AK-space on
`M_d × N_d`. -/
theorem isAKSpace_interlaceSeqLM
    {ι₁ : M_d →ₗ[𝕜] (ℕ → 𝕜)} {ι₂ : N_d →ₗ[𝕜] (ℕ → 𝕜)}
    (h₁ : SequenceSpace.IsAKSpace ι₁) (h₂ : SequenceSpace.IsAKSpace ι₂) :
    SequenceSpace.IsAKSpace (interlaceSeqLM ι₁ ι₂) where
  isBKSpace := isBKSpace_interlaceSeqLM h₁.isBKSpace h₂.isBKSpace
  unitSeq_mem_range n := by
    by_cases hn : Even n
    · obtain ⟨m, rfl⟩ := hn
      rw [← two_mul]
      exact ⟨(h₁.unitVec m, 0), interlaceSeqLM_unitVec_even ι₂ h₁ m⟩
    · obtain ⟨m, rfl⟩ : Odd n := Nat.not_even_iff_odd.mp hn
      exact ⟨(0, h₂.unitVec m), interlaceSeqLM_unitVec_odd ι₁ h₂ m⟩
  tendsto_section p e he := by
    have hinj := interlaceSeqLM_injective h₁.isBKSpace.injective h₂.isBKSpace.injective
    have he_even (k : ℕ) : e (2 * k) = (h₁.unitVec k, 0) :=
      hinj ((he (2 * k)).trans (interlaceSeqLM_unitVec_even ι₂ h₁ k).symm)
    have he_odd (k : ℕ) : e (2 * k + 1) = (0, h₂.unitVec k) :=
      hinj ((he (2 * k + 1)).trans (interlaceSeqLM_unitVec_odd ι₁ h₂ k).symm)
    have hterm (n : ℕ) : (interlaceSeqLM ι₁ ι₂ p n) • e n =
        if Even n then ((ι₁ p.1 (n / 2)) • h₁.unitVec (n / 2), (0 : N_d))
        else ((0 : M_d), (ι₂ p.2 (n / 2)) • h₂.unitVec (n / 2)) := by
      by_cases hn : Even n
      · obtain ⟨k, rfl⟩ := hn; rw [← two_mul]; simp [he_even]
      · obtain ⟨k, rfl⟩ : Odd n := Nat.not_even_iff_odd.mp hn
        have hdiv : (2 * k + 1) / 2 = k := by omega
        simp [hn, he_odd, hdiv]
    have hsum : (fun N ↦ ∑ n ∈ Finset.range N, (interlaceSeqLM ι₁ ι₂ p n) • e n) =
        fun N ↦ (∑ k ∈ Finset.range ((N + 1) / 2), (ι₁ p.1 k) • h₁.unitVec k,
          ∑ k ∈ Finset.range (N / 2), (ι₂ p.2 k) • h₂.unitVec k) := by
      ext N : 1; simp_rw [hterm]
      exact sum_range_interlace_pair (fun k ↦ (ι₁ p.1 k) • h₁.unitVec k)
        (fun k ↦ (ι₂ p.2 k) • h₂.unitVec k) N
    rw [hsum]
    exact ((h₁.tendsto_sum_unitVec p.1).comp tendsto_succ_div_two_atTop).prodMk_nhds
      ((h₂.tendsto_sum_unitVec p.2).comp tendsto_div_two_atTop)

end InterlaceBKAK

section InterlaceAtomicAndFrame

variable {𝕜 M_d N_d X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup M_d] [NormedSpace 𝕜 M_d]
  [NormedAddCommGroup N_d] [NormedSpace 𝕜 N_d]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Even–odd interlaced dual functionals on `X × Y`, evaluating `g₁ (n / 2)` on the first factor
when `Even n` and `g₂ (n / 2)` on the second factor when `¬ Even n`. -/
def interlaceProdDual (g₁ : ℕ → StrongDual 𝕜 X) (g₂ : ℕ → StrongDual 𝕜 Y) (n : ℕ) :
    StrongDual 𝕜 (X × Y) :=
  if Even n then (g₁ (n / 2)).comp (ContinuousLinearMap.fst 𝕜 X Y)
  else (g₂ (n / 2)).comp (ContinuousLinearMap.snd 𝕜 X Y)

lemma interlaceProdDual_def (g₁ : ℕ → StrongDual 𝕜 X) (g₂ : ℕ → StrongDual 𝕜 Y) (n : ℕ) :
    interlaceProdDual g₁ g₂ n =
      if Even n then (g₁ (n / 2)).comp (ContinuousLinearMap.fst 𝕜 X Y)
      else (g₂ (n / 2)).comp (ContinuousLinearMap.snd 𝕜 X Y) :=
  (rfl)

lemma interlaceProdDual_apply (g₁ : ℕ → StrongDual 𝕜 X) (g₂ : ℕ → StrongDual 𝕜 Y)
    (n : ℕ) (z : X × Y) :
    interlaceProdDual g₁ g₂ n z = if Even n then g₁ (n / 2) z.1 else g₂ (n / 2) z.2 := by
  by_cases hn : Even n <;> simp [interlaceProdDual_def, hn]

@[simp, grind =]
lemma interlaceProdDual_two_mul_apply (g₁ : ℕ → StrongDual 𝕜 X) (g₂ : ℕ → StrongDual 𝕜 Y)
    (k : ℕ) (z : X × Y) :
    interlaceProdDual g₁ g₂ (2 * k) z = g₁ k z.1 := by
  simp [interlaceProdDual_apply]

@[simp, grind =]
lemma interlaceProdDual_two_mul_add_one_apply (g₁ : ℕ → StrongDual 𝕜 X) (g₂ : ℕ → StrongDual 𝕜 Y)
    (k : ℕ) (z : X × Y) :
    interlaceProdDual g₁ g₂ (2 * k + 1) z = g₂ k z.2 := by
  have hodd : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [interlaceProdDual_apply, hodd, hdiv]

/-- Even–odd interlaced primal vectors in `X × Y`, placing `(ω₁ (n / 2), 0)` at even indices and
`(0, ω₂ (n / 2))` at odd indices. -/
def interlaceProdVec (ω₁ : ℕ → X) (ω₂ : ℕ → Y) (n : ℕ) : X × Y :=
  if Even n then (ω₁ (n / 2), 0) else (0, ω₂ (n / 2))

lemma interlaceProdVec_def (ω₁ : ℕ → X) (ω₂ : ℕ → Y) (n : ℕ) :
    interlaceProdVec ω₁ ω₂ n = if Even n then (ω₁ (n / 2), 0) else (0, ω₂ (n / 2)) :=
  (rfl)

@[simp, grind =]
lemma interlaceProdVec_two_mul (ω₁ : ℕ → X) (ω₂ : ℕ → Y) (k : ℕ) :
    interlaceProdVec ω₁ ω₂ (2 * k) = (ω₁ k, 0) := by
  simp [interlaceProdVec_def]

@[simp, grind =]
lemma interlaceProdVec_two_mul_add_one (ω₁ : ℕ → X) (ω₂ : ℕ → Y) (k : ℕ) :
    interlaceProdVec ω₁ ω₂ (2 * k + 1) = (0, ω₂ k) := by
  have hodd : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [interlaceProdVec_def, hodd, hdiv]

/-- Partial-sum splitting identity for interlaced pairs on `X × Y`. -/
theorem sum_range_interlaceProd (g₁ : ℕ → StrongDual 𝕜 X) (g₂ : ℕ → StrongDual 𝕜 Y)
    (ω₁ : ℕ → X) (ω₂ : ℕ → Y) (z : X × Y) (N : ℕ) :
    (∑ n ∈ Finset.range N, interlaceProdDual g₁ g₂ n z • interlaceProdVec ω₁ ω₂ n) =
      (∑ k ∈ Finset.range ((N + 1) / 2), g₁ k z.1 • ω₁ k,
        ∑ k ∈ Finset.range (N / 2), g₂ k z.2 • ω₂ k) := by
  have hterm (n : ℕ) : interlaceProdDual g₁ g₂ n z • interlaceProdVec ω₁ ω₂ n =
      if Even n then (g₁ (n / 2) z.1 • ω₁ (n / 2), (0 : Y))
      else ((0 : X), g₂ (n / 2) z.2 • ω₂ (n / 2)) := by
    by_cases hn : Even n <;> simp [interlaceProdDual_apply, interlaceProdVec_def, hn]
  simp_rw [hterm]
  exact sum_range_interlace_pair (fun k ↦ g₁ k z.1 • ω₁ k) (fun k ↦ g₂ k z.2 • ω₂ k) N

private lemma interlaceSeqLM_pair_eq_interlaceProdDual {ι₁ : M_d →ₗ[𝕜] (ℕ → 𝕜)}
    {ι₂ : N_d →ₗ[𝕜] (ℕ → 𝕜)} {g₁ : ℕ → StrongDual 𝕜 X} {g₂ : ℕ → StrongDual 𝕜 Y}
    {z : X × Y} {c : M_d} {d : N_d}
    (hc : ι₁ c = fun k ↦ g₁ k z.1) (hd : ι₂ d = fun k ↦ g₂ k z.2) :
    interlaceSeqLM ι₁ ι₂ (c, d) = fun n ↦ interlaceProdDual g₁ g₂ n z := by
  ext n
  by_cases hn : Even n
  · obtain ⟨k, rfl⟩ := hn; rw [← two_mul]; simp [congrFun hc k]
  · obtain ⟨k, rfl⟩ : Odd n := Nat.not_even_iff_odd.mp hn; simp [congrFun hd k]

private lemma prod_bounds_of_interlace {ι₁ : M_d →ₗ[𝕜] (ℕ → 𝕜)} {ι₂ : N_d →ₗ[𝕜] (ℕ → 𝕜)}
    {g₁ : ℕ → StrongDual 𝕜 X} {g₂ : ℕ → StrongDual 𝕜 Y}
    {a₁ b₁ a₂ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hbnd₁ : ∀ (x : X) (c : M_d), ι₁ c = (fun k ↦ g₁ k x) → a₁ * ‖x‖ ≤ ‖c‖ ∧ ‖c‖ ≤ b₁ * ‖x‖)
    (hbnd₂ : ∀ (y : Y) (d : N_d), ι₂ d = (fun k ↦ g₂ k y) → a₂ * ‖y‖ ≤ ‖d‖ ∧ ‖d‖ ≤ b₂ * ‖y‖)
    (z : X × Y) (p : M_d × N_d)
    (hp : interlaceSeqLM ι₁ ι₂ p = fun n ↦ interlaceProdDual g₁ g₂ n z) :
    (ι₁ p.1 = fun k ↦ g₁ k z.1) ∧ (ι₂ p.2 = fun k ↦ g₂ k z.2) ∧
      min a₁ a₂ * ‖z‖ ≤ ‖p‖ ∧ ‖p‖ ≤ max b₁ b₂ * ‖z‖ := by
  have hc : ι₁ p.1 = fun k ↦ g₁ k z.1 := funext fun k ↦ by simpa using congrFun hp (2 * k)
  have hd : ι₂ p.2 = fun k ↦ g₂ k z.2 := funext fun k ↦ by simpa using congrFun hp (2 * k + 1)
  obtain ⟨hc1, hc2⟩ := hbnd₁ z.1 p.1 hc
  obtain ⟨hd1, hd2⟩ := hbnd₂ z.2 p.2 hd
  refine ⟨hc, hd, ?_, ?_⟩
  · rw [Prod.norm_def, Prod.norm_def]
    rcases max_choice ‖z.1‖ ‖z.2‖ with hz | hz <;> rw [hz]
    · exact ((mul_le_mul_of_nonneg_right (min_le_left a₁ a₂) (norm_nonneg z.1)).trans hc1).trans
        (le_max_left ‖p.1‖ ‖p.2‖)
    · exact ((mul_le_mul_of_nonneg_right (min_le_right a₁ a₂) (norm_nonneg z.2)).trans hd1).trans
        (le_max_right ‖p.1‖ ‖p.2‖)
  · rw [Prod.norm_def, Prod.norm_def]
    refine max_le ?_ ?_
    · calc ‖p.1‖
          ≤ b₁ * ‖z.1‖ := hc2
        _ ≤ max b₁ b₂ * ‖z.1‖ := mul_le_mul_of_nonneg_right (le_max_left b₁ b₂) (norm_nonneg z.1)
        _ ≤ max b₁ b₂ * max ‖z.1‖ ‖z.2‖ :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (le_max_of_le_left hb₁.le)
    · calc ‖p.2‖
          ≤ b₂ * ‖z.2‖ := hd2
        _ ≤ max b₁ b₂ * ‖z.2‖ := mul_le_mul_of_nonneg_right (le_max_right b₁ b₂) (norm_nonneg z.2)
        _ ≤ max b₁ b₂ * max ‖z.1‖ ‖z.2‖ :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (le_max_of_le_right hb₂.le)

/-- **Direct-sum product of atomic decompositions**: even–odd interlacing of atomic decompositions
on `X` and `Y` produces an explicit atomic decomposition on `X × Y` with bounds `min a₁ a₂` and
`max b₁ b₂`. -/
theorem IsAtomicDecomposition.prod {ι₁ : M_d →ₗ[𝕜] (ℕ → 𝕜)} {ι₂ : N_d →ₗ[𝕜] (ℕ → 𝕜)}
    {g₁ : ℕ → StrongDual 𝕜 X} {g₂ : ℕ → StrongDual 𝕜 Y}
    {ω₁ : ℕ → X} {ω₂ : ℕ → Y} {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : IsAtomicDecomposition ι₁ g₁ ω₁ a₁ b₁)
    (h₂ : IsAtomicDecomposition ι₂ g₂ ω₂ a₂ b₂) :
    IsAtomicDecomposition (interlaceSeqLM ι₁ ι₂)
      (interlaceProdDual g₁ g₂) (interlaceProdVec ω₁ ω₂) (min a₁ a₂) (max b₁ b₂) := by
  refine ⟨isBKSpace_interlaceSeqLM h₁.isBKSpace h₂.isBKSpace,
    lt_min h₁.lower_pos h₂.lower_pos, lt_max_of_lt_left h₁.upper_pos,
    fun z ↦ ⟨(h₁.analysisCLM z.1, h₂.analysisCLM z.2),
      interlaceSeqLM_pair_eq_interlaceProdDual (h₁.analysisCLM_seq z.1) (h₂.analysisCLM_seq z.2)⟩,
    fun z p hp ↦ ?_, fun z ↦ ?_⟩
  · have hb := prod_bounds_of_interlace (a₁ := a₁) (a₂ := a₂) h₁.upper_pos h₂.upper_pos
      (fun x c hc ↦ h₁.bounds (x := x) (c := c) hc)
      (fun y d hd ↦ h₂.bounds (x := y) (c := d) hd) z p hp
    exact ⟨hb.2.2.1, hb.2.2.2⟩
  · simp_rw [sum_range_interlaceProd]
    exact ((h₁.tendsto_sum z.1).comp tendsto_succ_div_two_atTop).prodMk_nhds
      ((h₂.tendsto_sum z.2).comp tendsto_div_two_atTop)

/-- Existential-bounds version of `IsAtomicDecomposition.prod`. -/
theorem IsAtomicDecompositionOf.prod {ι₁ : M_d →ₗ[𝕜] (ℕ → 𝕜)} {ι₂ : N_d →ₗ[𝕜] (ℕ → 𝕜)}
    {g₁ : ℕ → StrongDual 𝕜 X} {g₂ : ℕ → StrongDual 𝕜 Y}
    {ω₁ : ℕ → X} {ω₂ : ℕ → Y}
    (h₁ : IsAtomicDecompositionOf ι₁ g₁ ω₁)
    (h₂ : IsAtomicDecompositionOf ι₂ g₂ ω₂) :
    IsAtomicDecompositionOf (interlaceSeqLM ι₁ ι₂)
      (interlaceProdDual g₁ g₂) (interlaceProdVec ω₁ ω₂) := by
  obtain ⟨a₁, b₁, h₁⟩ := h₁; obtain ⟨a₂, b₂, h₂⟩ := h₂
  exact (h₁.prod h₂).isAtomicDecompositionOf

end InterlaceAtomicAndFrame

/-! ### Section 5: Concrete `ℓ²` and `c₀` witnesses and separating counterexamples -/

section ConcreteWitnesses

/-- Canonical tight (`a = b = 1`) atomic decomposition on `lp (fun _ : ℕ ↦ 𝕜) p` (`1 ≤ p < ∞`). -/
theorem isAtomicDecomposition_lp (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    IsAtomicDecomposition (SequenceSpace.lpToSeqLM 𝕜 p)
      (fun n ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) p n)
      (fun n ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) p n (1 : 𝕜)) 1 1 := by
  have hBF : IsBanachFrameWithBounds 𝕜 (SequenceSpace.lpToSeqLM 𝕜 p)
      (fun n ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) p n)
      (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)) 1 1 := by
    refine isBanachFrameWithBounds_iff.mpr
      ⟨SequenceSpace.isBKSpace_lp 𝕜 p, zero_lt_one, le_rfl, fun x ↦ ⟨x, ?_, ?_, ?_, rfl⟩⟩
    · intro k; simp [SequenceSpace.lpToSeqLM_apply, lp.evalCLM_apply]
    · simp
    · simp
  have he : ∀ k, SequenceSpace.lpToSeqLM 𝕜 p ((lp.unconditionalBasis hp).toSchauderBasis k) =
      SequenceSpace.unitSeq k := fun k ↦ by
    ext n
    simp [SequenceSpace.lpToSeqLM_apply, lp.single_apply, Pi.single_apply,
      SequenceSpace.unitSeq_apply]
  have h := ((isBanachFrameWithBounds_iff_isAtomicDecomposition
    (lp.unconditionalBasis hp).toSchauderBasis he).mp hBF).2
  have hfn : (fun n ↦ (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p))
      ((lp.unconditionalBasis hp).toSchauderBasis n)) =
      fun n ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) p n (1 : 𝕜) := funext fun n ↦ by simp
  rwa [hfn] at h

/-- Concrete benchmark witness: canonical tight (`a = b = 1`) atomic decomposition on
`lp (fun _ : ℕ ↦ ℝ) 2` relative to `SequenceSpace.lpToSeqLM ℝ 2`. -/
theorem isAtomicDecomposition_lp_two_real :
    IsAtomicDecomposition (SequenceSpace.lpToSeqLM ℝ 2)
      (fun n ↦ lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 n)
      (fun n ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)) 1 1 :=
  isAtomicDecomposition_lp ℝ 2 (by norm_num)

/-- Canonical tight (`a = b = 1`) atomic decomposition on `C₀(ℕ, 𝕜)` relative to `c0ToSeqLM 𝕜`. -/
theorem isAtomicDecomposition_c0 (𝕜 : Type*) [RCLike 𝕜] :
    IsAtomicDecomposition (SequenceSpace.c0ToSeqLM 𝕜)
      (fun n ↦ ZeroAtInftyContinuousMap.evalCLM 𝕜 n)
      (SequenceSpace.c0SchauderBasis 𝕜) 1 1 := by
  have hBF : IsBanachFrameWithBounds 𝕜 (SequenceSpace.c0ToSeqLM 𝕜)
      (fun n ↦ ZeroAtInftyContinuousMap.evalCLM 𝕜 n)
      (ContinuousLinearMap.id 𝕜 C₀(ℕ, 𝕜)) 1 1 := by
    refine isBanachFrameWithBounds_iff.mpr
      ⟨SequenceSpace.isBKSpace_c0 𝕜, zero_lt_one, le_rfl, fun x ↦ ⟨x, ?_, ?_, ?_, rfl⟩⟩
    · intro k; simp [SequenceSpace.c0ToSeqLM_apply]
    · simp
    · simp
  have he : ∀ k, SequenceSpace.c0ToSeqLM 𝕜 (SequenceSpace.c0SchauderBasis 𝕜 k) =
      SequenceSpace.unitSeq k := fun k ↦ by
    ext n
    simp [SequenceSpace.c0SchauderBasis_apply, ZeroAtInftyContinuousMap.single_apply,
      SequenceSpace.unitSeq_apply]
  have h := ((isBanachFrameWithBounds_iff_isAtomicDecomposition
    (SequenceSpace.c0SchauderBasis 𝕜) he).mp hBF).2
  have hfn : (fun n ↦ (ContinuousLinearMap.id 𝕜 C₀(ℕ, 𝕜)) (SequenceSpace.c0SchauderBasis 𝕜 n)) =
      ⇑(SequenceSpace.c0SchauderBasis 𝕜) := funext fun _ ↦ rfl
  rwa [hfn] at h

/-- Interlaced tight (`a = b = 1`) atomic decomposition on
`lp (fun _ : ℕ ↦ 𝕜) 2 × lp (fun _ : ℕ ↦ 𝕜) 1`. -/
theorem isAtomicDecomposition_lp_two_prod_lp_one (𝕜 : Type*) [RCLike 𝕜] :
    IsAtomicDecomposition
      (interlaceSeqLM (SequenceSpace.lpToSeqLM 𝕜 2) (SequenceSpace.lpToSeqLM 𝕜 1))
      (interlaceProdDual (fun n ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 n)
        (fun n ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 n))
      (interlaceProdVec (fun n ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n (1 : 𝕜))
        (fun n ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n (1 : 𝕜)))
      1 1 :=
  ((isAtomicDecomposition_lp 𝕜 2 (by norm_num)).prod
    (isAtomicDecomposition_lp 𝕜 1 (by norm_num))).mono_bounds
    zero_lt_one (le_min le_rfl le_rfl) (max_le le_rfl le_rfl)

/-- Negative witness: on any nontrivial normed space `X`, the zero dual sequence cannot form an
atomic decomposition for any `ω` and `a, b : ℝ`. -/
theorem not_isAtomicDecomposition_zero_dual {𝕜 M_d X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup M_d] [NormedSpace 𝕜 M_d]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Nontrivial X]
    (ι : M_d →ₗ[𝕜] (ℕ → 𝕜)) (ω : ℕ → X) (a b : ℝ) :
    ¬ IsAtomicDecomposition ι (0 : ℕ → StrongDual 𝕜 X) ω a b := fun h ↦ by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hle := (h.bounds (c := 0) (x := x) (by ext n; simp)).1
  rw [norm_zero] at hle
  linarith [mul_pos h.lower_pos (norm_pos_iff.mpr hx)]

private lemma hasSum_odd_index_rpow_two {u v : ℕ → ℝ} {s : ℝ}
    (huv : HasSum (fun k ↦ ‖u k‖ ^ (2 : ℝ)) s)
    (heven : ∀ n, Even n → v n = 0)
    (hodd : ∀ k, v (2 * k + 1) = u k) :
    HasSum (fun n ↦ ‖v n‖ ^ (2 : ℝ)) s := by
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun i j h ↦ by dsimp at h; omega
  refine (hinj.hasSum_iff ?_).mp (huv.congr_fun fun k ↦ by simp [hodd k])
  intro n hn
  have hev : Even n := by
    by_contra hnot
    obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hnot
    exact hn ⟨k, rfl⟩
  simp [heven n hev]

/-- Separating witness on `lp (fun _ : ℕ ↦ ℝ) 2`: there exists a tight (`a = b = 1`) atomic
decomposition `(g, ω)` relative to `SequenceSpace.lpToSeqLM ℝ 2` for which no continuous linear
synthesis operator `S` on `lp (fun _ : ℕ ↦ ℝ) 2` can send the unit basis vectors `e n` to `ω n`. -/
theorem exists_isAtomicDecomposition_lp_two_not_exists_synthesis :
    ∃ (g : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      (ω : ℕ → lp (fun _ : ℕ ↦ ℝ) 2),
      IsAtomicDecomposition (SequenceSpace.lpToSeqLM ℝ 2) g ω 1 1 ∧
        ¬ ∃ S : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2,
          ∀ n, S (lp.single 2 n (1 : ℝ)) = ω n := by
  let g : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := fun n ↦
    if Even n then 0 else lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 (n / 2)
  let ω : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦
    if Even n then ((2 : ℝ) ^ (n / 2)) • lp.single 2 0 (1 : ℝ)
    else lp.single 2 (n / 2) (1 : ℝ)
  refine ⟨g, ω, ?_, ?_⟩
  · refine ⟨SequenceSpace.isBKSpace_lp ℝ 2, zero_lt_one, zero_lt_one, fun x ↦ ?_,
      fun x c hc ↦ ?_, fun x ↦ ?_⟩
    · have hhs_x : HasSum (fun k : ℕ ↦ ‖x k‖ ^ (2 : ℝ)) (‖x‖ ^ (2 : ℝ)) := by
        simpa [one_div] using lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
      have hhs_odd : HasSum (fun n : ℕ ↦ ‖if Even n then (0 : ℝ) else x (n / 2)‖ ^ (2 : ℝ))
          (‖x‖ ^ (2 : ℝ)) :=
        hasSum_odd_index_rpow_two hhs_x (fun _ hn ↦ ite_eq_left hn) fun k ↦ by
          have hodd : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
          have hdiv : (2 * k + 1) / 2 = k := by omega
          simp [hodd, hdiv]
      refine ⟨⟨fun n ↦ if Even n then 0 else x (n / 2), memℓp_gen ⟨‖x‖ ^ (2 : ℝ), hhs_odd⟩⟩, ?_⟩
      ext n; by_cases hn : Even n <;> simp [g, hn, SequenceSpace.lpToSeqLM_apply]
    · have hhs_x : HasSum (fun k : ℕ ↦ ‖x k‖ ^ (2 : ℝ)) (‖x‖ ^ (2 : ℝ)) := by
        simpa [one_div] using lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
      have hhs_c : HasSum (fun n : ℕ ↦ ‖c n‖ ^ (2 : ℝ)) (‖c‖ ^ (2 : ℝ)) := by
        simpa [one_div] using lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) c
      have hhs_c_eq : HasSum (fun n : ℕ ↦ ‖c n‖ ^ (2 : ℝ)) (‖x‖ ^ (2 : ℝ)) :=
        hasSum_odd_index_rpow_two hhs_x
          (fun n hn ↦ by simpa [g, hn, SequenceSpace.lpToSeqLM_apply] using congrFun hc n)
          fun k ↦ by
            have hodd : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
            have hdiv : (2 * k + 1) / 2 = k := by omega
            simpa [g, hodd, hdiv, SequenceSpace.lpToSeqLM_apply] using congrFun hc (2 * k + 1)
      have hnorm : ‖c‖ = ‖x‖ :=
        Real.rpow_left_inj (norm_nonneg c) (norm_nonneg x) (by norm_num : (2 : ℝ) ≠ 0) |>.mp
          (hhs_c.unique hhs_c_eq)
      simp [hnorm]
    · have hsum_eq (N : ℕ) :
          (∑ n ∈ Finset.range N, g n x • ω n) =
            ∑ k ∈ Finset.range (N / 2), x k • lp.single 2 k (1 : ℝ) := by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          by_cases hN : Even N
          · have hgN : g N x = 0 := by simp [g, hN]
            obtain ⟨m, rfl⟩ := hN
            have h1 : (m + m + 1) / 2 = m := by omega
            have h2 : (m + m) / 2 = m := by omega
            rw [hgN, zero_smul, add_zero, h1, h2]
          · obtain ⟨m, rfl⟩ : Odd N := Nat.not_even_iff_odd.mp hN
            have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
            have h2 : (2 * m + 1) / 2 = m := by omega
            rw [h1, Finset.sum_range_succ]
            simp [g, ω, hN, h2, lp.evalCLM_apply]
      simp_rw [hsum_eq]
      let hb : SchauderBasis ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
        (lp.unconditionalBasis (𝕜 := ℝ) (ι := ℕ) (p := 2)
          (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).toSchauderBasis
      have hproj : (fun k ↦ ∑ j ∈ Finset.range k, x j • lp.single 2 j (1 : ℝ)) =
          fun k ↦ hb.proj k x := by
        ext k : 1
        rw [_root_.SchauderBasis.proj_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [hb]
      simpa only [Function.comp_def, ← hproj] using (hb.tendsto_proj x).comp tendsto_div_two_atTop
  · rintro ⟨S, hS⟩
    have hnorm_e (k : ℕ) : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 (2 * k) (1 : ℝ)‖ = 1 := by
      rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
    have hnorm_ω (k : ℕ) : ‖ω (2 * k)‖ = (2 : ℝ) ^ k := by
      simp only [ω, even_two_mul, ↓reduceIte, Nat.mul_div_right _ zero_lt_two, norm_smul,
        lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, mul_one,
        Real.norm_of_nonneg (pow_nonneg zero_le_two k)]
    have hbound (k : ℕ) : (2 : ℝ) ^ k ≤ ‖S‖ := by
      have h := S.le_opNorm (lp.single 2 (2 * k) (1 : ℝ))
      rwa [hS (2 * k), hnorm_ω, hnorm_e, mul_one] at h
    obtain ⟨k, hk⟩ := exists_nat_gt ‖S‖
    have hpow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
    linarith [hbound k]

end ConcreteWitnesses

end PaperLib.NormedSpace
