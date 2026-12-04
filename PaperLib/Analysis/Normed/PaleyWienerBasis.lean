module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Normed.Module.Bases.Basic
public import TauCeti.Analysis.Normed.Module.Bases.Map

import PaperLib.Analysis.Normed.NeumannExpansion
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Paley–Wiener Stability of Schauder Bases

This module proves the Banach-space Paley–Wiener perturbation theorem for generalized, classical,
and unconditional Schauder bases over any nontrivially normed field `𝕜`.

Given a generalized Schauder basis `b : GeneralSchauderBasis β 𝕜 X L` of a Banach space `X` along
a nontrivial summation filter `L`, a family `g : β → X`, and a constant `0 ≤ lam < 1` satisfying
the finite-combination estimate
`∀ (s : Finset β) (c : β → 𝕜), ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖`,
the algebraic linear map sending `b i ↦ b i - g i` on `Submodule.span 𝕜 (Set.range b)` is bounded
with norm at most `lam`, extends by density to a continuous linear operator `T : X →L[𝕜] X` with
`‖T‖ ≤ lam < 1`, and yields a bounded linear equivalence `1 - T : X ≃L[𝕜] X` sending `b i ↦ g i`
with `‖id - (1 - T)‖ ≤ lam` and `‖(1 - T)⁻¹‖ ≤ (1 - lam)⁻¹`. Transporting `b` along this
equivalence produces a generalized Schauder basis with vectors `g` and the same summation filter
`L`, specializing directly to `SchauderBasis` and `UnconditionalSchauderBasis`.

## Main declarations

- `GeneralSchauderBasis.map_trans`, `GeneralSchauderBasis.map_symm`, `SchauderBasis.map`,
  `UnconditionalSchauderBasis.map`: transport of generalized, classical, and unconditional
  Schauder bases along continuous linear equivalences.
- `GeneralSchauderBasis.paleyWienerEquiv`, `GeneralSchauderBasis.paleyWienerEquiv_apply_basis`,
  `GeneralSchauderBasis.norm_id_sub_paleyWienerEquiv_le`,
  `GeneralSchauderBasis.norm_paleyWienerEquiv_le`,
  `GeneralSchauderBasis.norm_paleyWienerEquiv_symm_le`: the Paley–Wiener isomorphism `X ≃L[𝕜] X`
  mapping `b i ↦ g i` together with its quantitative operator-norm bounds.
- `GeneralSchauderBasis.paleyWiener`, `GeneralSchauderBasis.paleyWiener_apply`,
  `GeneralSchauderBasis.paleyWiener_coord_apply`,
  `GeneralSchauderBasis.norm_paleyWiener_coord_le`: the perturbed generalized Schauder basis and
  its coordinate functional bounds.
- `SchauderBasis.paleyWienerEquiv`, `SchauderBasis.paleyWiener`,
  `UnconditionalSchauderBasis.paleyWienerEquiv`, `UnconditionalSchauderBasis.paleyWiener`:
  specializations to classical `ℕ`-indexed and unconditional Schauder bases.
- `UnconditionalSchauderBasis.lpTwo_paleyWiener_witness`,
  `GeneralSchauderBasis.lpTwo_paleyWiener_sharpness_at_one`: concrete non-orthogonal perturbation
  witness at `lam = 1 / 2` on `ℓ²(ℕ, ℂ)` and sharpness counterexample at `lam = 1`.
-/

public section

noncomputable section

open Filter Set Topology

/-! ### 1. Transport Complements for Generalized, Classical, and Unconditional Bases -/

namespace GeneralSchauderBasis

variable {β 𝕜 X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
  {L : SummationFilter β}

/-- Transporting a generalized Schauder basis along a composite equivalence `e.trans f` agrees
with transporting successively along `e` and `f`. -/
theorem map_trans (b : GeneralSchauderBasis β 𝕜 X L) (e : X ≃L[𝕜] Y) (f : Y ≃L[𝕜] Z) :
    b.map (e.trans f) = (b.map e).map f :=
  (b.map_map e f).symm

/-- Transporting a generalized Schauder basis along `e` and then `e.symm` recovers `b`. -/
theorem map_symm (b : GeneralSchauderBasis β 𝕜 X L) (e : X ≃L[𝕜] Y) :
    (b.map e).map e.symm = b := by
  rw [map_map, ContinuousLinearEquiv.self_trans_symm, map_refl]

end GeneralSchauderBasis

namespace SchauderBasis

variable {𝕜 X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- Transport a classical `ℕ`-indexed Schauder basis along a continuous linear equivalence. -/
def map (b : SchauderBasis 𝕜 X) (e : X ≃L[𝕜] Y) : SchauderBasis 𝕜 Y :=
  GeneralSchauderBasis.map b e

/-- `SchauderBasis.map` agrees with `GeneralSchauderBasis.map`. -/
theorem map_eq_generalSchauderBasis_map (b : SchauderBasis 𝕜 X) (e : X ≃L[𝕜] Y) :
    b.map e = GeneralSchauderBasis.map b e := (rfl)

@[simp] theorem map_apply (b : SchauderBasis 𝕜 X) (e : X ≃L[𝕜] Y) (i : ℕ) :
    b.map e i = e (b i) := by
  rw [map_eq_generalSchauderBasis_map, GeneralSchauderBasis.map_apply]

@[simp] theorem map_coord_apply (b : SchauderBasis 𝕜 X) (e : X ≃L[𝕜] Y) (i : ℕ) (y : Y) :
    (b.map e).coord i y = b.coord i (e.symm y) := by
  rw [map_eq_generalSchauderBasis_map, GeneralSchauderBasis.map_coord_apply]

@[simp] theorem map_refl (b : SchauderBasis 𝕜 X) :
    b.map (ContinuousLinearEquiv.refl 𝕜 X) = b := GeneralSchauderBasis.map_refl b

@[simp] theorem map_map (b : SchauderBasis 𝕜 X) (e : X ≃L[𝕜] Y) (f : Y ≃L[𝕜] Z) :
    (b.map e).map f = b.map (e.trans f) := GeneralSchauderBasis.map_map b e f

/-- Transporting a classical Schauder basis along `e.trans f` factors into two transports. -/
theorem map_trans (b : SchauderBasis 𝕜 X) (e : X ≃L[𝕜] Y) (f : Y ≃L[𝕜] Z) :
    b.map (e.trans f) = (b.map e).map f := (b.map_map e f).symm

/-- Transporting a classical Schauder basis along `e` and then `e.symm` recovers `b`. -/
theorem map_symm (b : SchauderBasis 𝕜 X) (e : X ≃L[𝕜] Y) :
    (b.map e).map e.symm = b := GeneralSchauderBasis.map_symm b e

/-- Initial projections of a transported classical Schauder basis are conjugated by `e`. -/
theorem map_proj_apply (b : SchauderBasis 𝕜 X) (e : X ≃L[𝕜] Y) (n : ℕ) (y : Y) :
    (b.map e).proj n y = e (b.proj n (e.symm y)) :=
  GeneralSchauderBasis.map_proj_apply b e (Finset.range n) y

end SchauderBasis

namespace UnconditionalSchauderBasis

variable {β 𝕜 X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- Transport an unconditional Schauder basis along a continuous linear equivalence. -/
def map (b : UnconditionalSchauderBasis β 𝕜 X) (e : X ≃L[𝕜] Y) :
    UnconditionalSchauderBasis β 𝕜 Y := GeneralSchauderBasis.map b e

/-- `UnconditionalSchauderBasis.map` agrees with `GeneralSchauderBasis.map`. -/
theorem map_eq_generalSchauderBasis_map (b : UnconditionalSchauderBasis β 𝕜 X) (e : X ≃L[𝕜] Y) :
    b.map e = GeneralSchauderBasis.map b e := (rfl)

@[simp] theorem map_apply (b : UnconditionalSchauderBasis β 𝕜 X) (e : X ≃L[𝕜] Y) (i : β) :
    b.map e i = e (b i) := by
  rw [map_eq_generalSchauderBasis_map, GeneralSchauderBasis.map_apply]

@[simp] theorem map_coord_apply (b : UnconditionalSchauderBasis β 𝕜 X) (e : X ≃L[𝕜] Y) (i : β)
    (y : Y) : (b.map e).coord i y = b.coord i (e.symm y) := by
  rw [map_eq_generalSchauderBasis_map, GeneralSchauderBasis.map_coord_apply]

@[simp] theorem map_refl (b : UnconditionalSchauderBasis β 𝕜 X) :
    b.map (ContinuousLinearEquiv.refl 𝕜 X) = b := GeneralSchauderBasis.map_refl b

@[simp] theorem map_map (b : UnconditionalSchauderBasis β 𝕜 X) (e : X ≃L[𝕜] Y) (f : Y ≃L[𝕜] Z) :
    (b.map e).map f = b.map (e.trans f) := GeneralSchauderBasis.map_map b e f

/-- Transporting an unconditional Schauder basis along `e.trans f` factors into two transports. -/
theorem map_trans (b : UnconditionalSchauderBasis β 𝕜 X) (e : X ≃L[𝕜] Y) (f : Y ≃L[𝕜] Z) :
    b.map (e.trans f) = (b.map e).map f := (b.map_map e f).symm

/-- Transporting an unconditional Schauder basis along `e` and then `e.symm` recovers `b`. -/
theorem map_symm (b : UnconditionalSchauderBasis β 𝕜 X) (e : X ≃L[𝕜] Y) :
    (b.map e).map e.symm = b := GeneralSchauderBasis.map_symm b e

/-- Finite-set projections of a transported unconditional Schauder basis are conjugated by `e`. -/
theorem map_proj_apply (b : UnconditionalSchauderBasis β 𝕜 X) (e : X ≃L[𝕜] Y)
    (s : Finset β) (y : Y) : (b.map e).proj s y = e (b.proj s (e.symm y)) :=
  GeneralSchauderBasis.map_proj_apply b e s y

end UnconditionalSchauderBasis

/-! ### 2. Paley–Wiener Perturbation Theorem for Generalized Schauder Bases -/

namespace GeneralSchauderBasis

section SpanError

variable {β 𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {L : SummationFilter β} (b : GeneralSchauderBasis β 𝕜 X L)

private def spanBasis : Module.Basis β 𝕜 (Submodule.span 𝕜 (Set.range b)) :=
  Module.Basis.span b.linearIndependent

private lemma coe_spanBasis_apply (i : β) :
    ((b.spanBasis i : Submodule.span 𝕜 (Set.range b)) : X) = b i :=
  Module.Basis.coe_span_apply b.linearIndependent i

private def spanErrorLinearMap (g : β → X) : (Submodule.span 𝕜 (Set.range b)) →ₗ[𝕜] X :=
  b.spanBasis.constr 𝕜 (fun i ↦ b i - g i)

private lemma spanErrorLinearMap_apply_basis (g : β → X) (i : β) :
    b.spanErrorLinearMap g (b.spanBasis i) = b i - g i :=
  b.spanBasis.constr_basis 𝕜 (fun j ↦ b j - g j) i

private lemma norm_spanErrorLinearMap_le {g : β → X} {lam : ℝ}
    (hpert : ∀ (s : Finset β) (c : β → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖)
    (x : Submodule.span 𝕜 (Set.range b)) :
    ‖b.spanErrorLinearMap g x‖ ≤ lam * ‖x‖ := by
  let r := b.spanBasis.repr x
  have hx : x = ∑ i ∈ r.support, r i • b.spanBasis i := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using
      (b.spanBasis.linearCombination_repr x).symm
  have hTx : b.spanErrorLinearMap g x = ∑ i ∈ r.support, r i • (b i - g i) := by
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul, spanErrorLinearMap_apply_basis]
  have hcoe : (x : X) = ∑ i ∈ r.support, r i • b i := by
    have h := congrArg (Submodule.span 𝕜 (Set.range b)).subtype hx
    simpa only [map_sum, map_smul, Submodule.coe_subtype, coe_spanBasis_apply] using h
  rw [hTx, ← Submodule.norm_coe, hcoe]
  exact hpert r.support r

private def spanErrorCLM {g : β → X} {lam : ℝ}
    (hpert : ∀ (s : Finset β) (c : β → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖) :
    (Submodule.span 𝕜 (Set.range b)) →L[𝕜] X :=
  (b.spanErrorLinearMap g).mkContinuous lam (b.norm_spanErrorLinearMap_le hpert)

private lemma norm_spanErrorCLM_le {g : β → X} {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hpert : ∀ (s : Finset β) (c : β → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖) :
    ‖b.spanErrorCLM hpert‖ ≤ lam :=
  LinearMap.mkContinuous_norm_le _ hlam0 _

private lemma denseRange_span_subtypeL [L.NeBot] :
    DenseRange (Submodule.span 𝕜 (Set.range b)).subtypeL := by
  rw [DenseRange, Submodule.coe_subtypeL, Submodule.coe_subtype, Subtype.range_coe]
  exact b.dense_span

end SpanError

section PaleyWiener

variable {β 𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  {L : SummationFilter β} [L.NeBot]
  (b : GeneralSchauderBasis β 𝕜 X L)

private def errorCLM {g : β → X} {lam : ℝ}
    (hpert : ∀ (s : Finset β) (c : β → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖) : X →L[𝕜] X :=
  (b.spanErrorCLM hpert).extend (Submodule.span 𝕜 (Set.range b)).subtypeL

private lemma errorCLM_apply_basis {g : β → X} {lam : ℝ}
    (hpert : ∀ (s : Finset β) (c : β → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖) (i : β) :
    b.errorCLM hpert (b i) = b i - g i := by
  have hext := (b.spanErrorCLM hpert).extend_eq b.denseRange_span_subtypeL
    isUniformEmbedding_subtype_val.isUniformInducing (b.spanBasis i)
  change b.errorCLM hpert ((b.spanBasis i : Submodule.span 𝕜 (Set.range b)) : X) =
    b.spanErrorLinearMap g (b.spanBasis i) at hext
  rw [coe_spanBasis_apply, spanErrorLinearMap_apply_basis] at hext
  exact hext

private lemma norm_errorCLM_le {g : β → X} {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hpert : ∀ (s : Finset β) (c : β → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖) :
    ‖b.errorCLM hpert‖ ≤ lam := by
  have h1 : ‖b.errorCLM hpert‖ ≤ (1 : NNReal) * ‖b.spanErrorCLM hpert‖ :=
    (b.spanErrorCLM hpert).opNorm_extend_le b.denseRange_span_subtypeL fun x ↦ by
      simp [Submodule.subtypeL_apply]
  rw [NNReal.coe_one, one_mul] at h1
  exact h1.trans (b.norm_spanErrorCLM_le hlam0 hpert)

private lemma isUnit_one_add_neg_errorCLM {g : β → X} {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hpert : ∀ (s : Finset β) (c : β → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖) :
    IsUnit ((1 : X →L[𝕜] X) + (-b.errorCLM hpert)) := by
  apply NormedRing.isUnit_one_add_of_norm_lt_one
  rw [norm_neg]
  exact (b.norm_errorCLM_le hlam0 hpert).trans_lt hlam1

/-- **Paley–Wiener isomorphism.** Given a generalized Schauder basis `b` of a Banach space `X`
along a nontrivial summation filter `L` and a family `g : β → X` satisfying
`‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖` with `0 ≤ lam < 1`, the continuous
linear operator `1 - T` extending `b i ↦ g i` is a topological linear isomorphism `X ≃L[𝕜] X`. -/
def paleyWienerEquiv {g : β → X} {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hpert : ∀ (s : Finset β) (c : β → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖) : X ≃L[𝕜] X :=
  ContinuousLinearEquiv.ofUnit (b.isUnit_one_add_neg_errorCLM hlam0 hlam1 hpert).unit

private lemma coe_paleyWienerEquiv_eq_one_add_neg {g : β → X} {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hpert : ∀ (s : Finset β) (c : β → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖) :
    (b.paleyWienerEquiv hlam0 hlam1 hpert : X →L[𝕜] X) =
      (1 : X →L[𝕜] X) + (-b.errorCLM hpert) :=
  (rfl)

/-- The Paley–Wiener isomorphism sends each basis vector `b i` to `g i`. -/
@[simp]
theorem paleyWienerEquiv_apply_basis {g : β → X} {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hpert : ∀ (s : Finset β) (c : β → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖) (i : β) :
    b.paleyWienerEquiv hlam0 hlam1 hpert (b i) = g i := by
  change ((b.paleyWienerEquiv hlam0 hlam1 hpert : X →L[𝕜] X) (b i)) = g i
  rw [b.coe_paleyWienerEquiv_eq_one_add_neg hlam0 hlam1 hpert]
  simp only [add_apply, one_apply_eq_self, neg_apply, b.errorCLM_apply_basis hpert]
  abel

/-- The operator distance from the identity to `b.paleyWienerEquiv` is at most `lam`. -/
theorem norm_id_sub_paleyWienerEquiv_le {g : β → X} {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hpert : ∀ (s : Finset β) (c : β → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖) :
    ‖ContinuousLinearMap.id 𝕜 X - (b.paleyWienerEquiv hlam0 hlam1 hpert : X →L[𝕜] X)‖ ≤ lam := by
  have heq : ContinuousLinearMap.id 𝕜 X - (b.paleyWienerEquiv hlam0 hlam1 hpert : X →L[𝕜] X) =
      b.errorCLM hpert := by
    rw [b.coe_paleyWienerEquiv_eq_one_add_neg hlam0 hlam1 hpert]
    ext x
    simp
  rw [heq]
  exact b.norm_errorCLM_le hlam0 hpert

/-- Pointwise perturbation estimate `‖x - e x‖ ≤ lam * ‖x‖` for the Paley–Wiener isomorphism. -/
theorem norm_sub_paleyWienerEquiv_apply_le {g : β → X} {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hpert : ∀ (s : Finset β) (c : β → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖) (x : X) :
    ‖x - b.paleyWienerEquiv hlam0 hlam1 hpert x‖ ≤ lam * ‖x‖ := by
  have h1 : x - b.paleyWienerEquiv hlam0 hlam1 hpert x =
      (ContinuousLinearMap.id 𝕜 X - (b.paleyWienerEquiv hlam0 hlam1 hpert : X →L[𝕜] X)) x := rfl
  rw [h1]
  exact ((ContinuousLinearMap.id 𝕜 X -
    (b.paleyWienerEquiv hlam0 hlam1 hpert : X →L[𝕜] X)).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (b.norm_id_sub_paleyWienerEquiv_le hlam0 hlam1 hpert)
      (norm_nonneg x))

/-- Lower norm bound `(1 - lam) * ‖x‖ ≤ ‖e x‖` for the Paley–Wiener isomorphism. -/
theorem mul_norm_le_norm_paleyWienerEquiv_apply {g : β → X} {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hpert : ∀ (s : Finset β) (c : β → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖) (x : X) :
    (1 - lam) * ‖x‖ ≤ ‖b.paleyWienerEquiv hlam0 hlam1 hpert x‖ := by
  have htri := norm_le_norm_sub_add x (b.paleyWienerEquiv hlam0 hlam1 hpert x)
  have herr := b.norm_sub_paleyWienerEquiv_apply_le hlam0 hlam1 hpert x
  linarith

/-- Upper pointwise norm bound `‖e x‖ ≤ (1 + lam) * ‖x‖` for the Paley–Wiener isomorphism. -/
theorem norm_paleyWienerEquiv_apply_le {g : β → X} {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hpert : ∀ (s : Finset β) (c : β → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖) (x : X) :
    ‖b.paleyWienerEquiv hlam0 hlam1 hpert x‖ ≤ (1 + lam) * ‖x‖ := by
  have htri := norm_le_norm_sub_add (b.paleyWienerEquiv hlam0 hlam1 hpert x) x
  rw [norm_sub_rev] at htri
  have herr := b.norm_sub_paleyWienerEquiv_apply_le hlam0 hlam1 hpert x
  linarith

/-- The operator norm of `b.paleyWienerEquiv` is at most `1 + lam`. -/
theorem norm_paleyWienerEquiv_le {g : β → X} {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hpert : ∀ (s : Finset β) (c : β → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖) :
    ‖(b.paleyWienerEquiv hlam0 hlam1 hpert : X →L[𝕜] X)‖ ≤ 1 + lam :=
  ContinuousLinearMap.opNorm_le_bound _ (by linarith)
    (b.norm_paleyWienerEquiv_apply_le hlam0 hlam1 hpert)

/-- Quantitative inverse operator-norm bound `‖e.symm‖ ≤ (1 - lam)⁻¹` for `b.paleyWienerEquiv`. -/
theorem norm_paleyWienerEquiv_symm_le {g : β → X} {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hpert : ∀ (s : Finset β) (c : β → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖) :
    ‖((b.paleyWienerEquiv hlam0 hlam1 hpert).symm : X →L[𝕜] X)‖ ≤ (1 - lam)⁻¹ := by
  let e := b.paleyWienerEquiv hlam0 hlam1 hpert
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (sub_pos.mpr hlam1).le) fun y ↦ ?_
  have hlow := b.mul_norm_le_norm_paleyWienerEquiv_apply hlam0 hlam1 hpert (e.symm y)
  rw [e.apply_symm_apply] at hlow
  exact (le_inv_mul_iff₀ (sub_pos.mpr hlam1)).mpr hlow

/-- **Paley–Wiener stability of generalized Schauder bases.** Under the finite-sum perturbation
bound `‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖` with `0 ≤ lam < 1`, the family
`g` forms a generalized Schauder basis of `X` along the same summation filter `L`. -/
def paleyWiener {g : β → X} {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hpert : ∀ (s : Finset β) (c : β → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖) :
    GeneralSchauderBasis β 𝕜 X L :=
  b.map (b.paleyWienerEquiv hlam0 hlam1 hpert)

theorem paleyWiener_def {g : β → X} {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hpert : ∀ (s : Finset β) (c : β → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖) :
    b.paleyWiener hlam0 hlam1 hpert = b.map (b.paleyWienerEquiv hlam0 hlam1 hpert) := (rfl)

@[simp] theorem paleyWiener_apply {g : β → X} {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hpert : ∀ (s : Finset β) (c : β → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖) (i : β) :
    (b.paleyWiener hlam0 hlam1 hpert : β → X) i = g i := by
  rw [paleyWiener_def, map_apply, paleyWienerEquiv_apply_basis]

@[simp] theorem paleyWiener_coord_apply {g : β → X} {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hpert : ∀ (s : Finset β) (c : β → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖) (i : β) (x : X) :
    (b.paleyWiener hlam0 hlam1 hpert).coord i x =
      b.coord i ((b.paleyWienerEquiv hlam0 hlam1 hpert).symm x) := by
  rw [paleyWiener_def, map_coord_apply]

/-- Each coordinate functional of `b.paleyWiener` has norm bounded by
`(1 - lam)⁻¹ * ‖b.coord i‖`. -/
theorem norm_paleyWiener_coord_le {g : β → X} {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hpert : ∀ (s : Finset β) (c : β → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖) (i : β) :
    ‖(b.paleyWiener hlam0 hlam1 hpert).coord i‖ ≤ (1 - lam)⁻¹ * ‖b.coord i‖ := by
  have hpos : 0 ≤ (1 - lam)⁻¹ * ‖b.coord i‖ :=
    mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hlam1).le) (norm_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ hpos fun x ↦ ?_
  rw [paleyWiener_coord_apply]
  calc ‖b.coord i ((b.paleyWienerEquiv hlam0 hlam1 hpert).symm x)‖
      ≤ ‖b.coord i‖ * ‖(b.paleyWienerEquiv hlam0 hlam1 hpert).symm x‖ := (b.coord i).le_opNorm _
    _ ≤ ‖b.coord i‖ * (‖((b.paleyWienerEquiv hlam0 hlam1 hpert).symm : X →L[𝕜] X)‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left
          (((b.paleyWienerEquiv hlam0 hlam1 hpert).symm : X →L[𝕜] X).le_opNorm x) (norm_nonneg _)
    _ ≤ ‖b.coord i‖ * ((1 - lam)⁻¹ * ‖x‖) := by
        gcongr; exact b.norm_paleyWienerEquiv_symm_le hlam0 hlam1 hpert
    _ = (1 - lam)⁻¹ * ‖b.coord i‖ * ‖x‖ := by ring

end PaleyWiener

end GeneralSchauderBasis

/-! ### 3. Specializations to Classical and Unconditional Schauder Bases -/

namespace SchauderBasis

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] (b : SchauderBasis 𝕜 X)

/-- Paley–Wiener isomorphism for a classical `ℕ`-indexed Schauder basis. -/
def paleyWienerEquiv {g : ℕ → X} {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hpert : ∀ (s : Finset ℕ) (c : ℕ → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖) : X ≃L[𝕜] X :=
  GeneralSchauderBasis.paleyWienerEquiv b hlam0 hlam1 hpert

@[simp] theorem paleyWienerEquiv_apply_basis {g : ℕ → X} {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hpert : ∀ (s : Finset ℕ) (c : ℕ → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖) (i : ℕ) :
    b.paleyWienerEquiv hlam0 hlam1 hpert (b i) = g i :=
  GeneralSchauderBasis.paleyWienerEquiv_apply_basis b hlam0 hlam1 hpert i

/-- Operator-norm bound `‖id - b.paleyWienerEquiv‖ ≤ lam` for a classical Schauder basis. -/
theorem norm_id_sub_paleyWienerEquiv_le {g : ℕ → X} {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hpert : ∀ (s : Finset ℕ) (c : ℕ → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖) :
    ‖ContinuousLinearMap.id 𝕜 X - (b.paleyWienerEquiv hlam0 hlam1 hpert : X →L[𝕜] X)‖ ≤ lam :=
  GeneralSchauderBasis.norm_id_sub_paleyWienerEquiv_le b hlam0 hlam1 hpert

/-- Inverse operator-norm bound `‖(b.paleyWienerEquiv).symm‖ ≤ (1 - lam)⁻¹` for a classical
Schauder basis. -/
theorem norm_paleyWienerEquiv_symm_le {g : ℕ → X} {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hpert : ∀ (s : Finset ℕ) (c : ℕ → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖) :
    ‖((b.paleyWienerEquiv hlam0 hlam1 hpert).symm : X →L[𝕜] X)‖ ≤ (1 - lam)⁻¹ :=
  GeneralSchauderBasis.norm_paleyWienerEquiv_symm_le b hlam0 hlam1 hpert

/-- **Paley–Wiener stability of classical Schauder bases.** Any perturbation `g : ℕ → X` of a
classical Schauder basis `b` with finite-sum error constant `0 ≤ lam < 1` is again a classical
Schauder basis. -/
def paleyWiener {g : ℕ → X} {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hpert : ∀ (s : Finset ℕ) (c : ℕ → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖) : SchauderBasis 𝕜 X :=
  b.map (b.paleyWienerEquiv hlam0 hlam1 hpert)

theorem paleyWiener_def {g : ℕ → X} {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hpert : ∀ (s : Finset ℕ) (c : ℕ → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖) :
    b.paleyWiener hlam0 hlam1 hpert = b.map (b.paleyWienerEquiv hlam0 hlam1 hpert) := (rfl)

@[simp] theorem paleyWiener_apply {g : ℕ → X} {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hpert : ∀ (s : Finset ℕ) (c : ℕ → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖) (i : ℕ) :
    (b.paleyWiener hlam0 hlam1 hpert : ℕ → X) i = g i := by
  rw [paleyWiener_def, map_apply, paleyWienerEquiv_apply_basis]

@[simp] theorem paleyWiener_coord_apply {g : ℕ → X} {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hpert : ∀ (s : Finset ℕ) (c : ℕ → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖) (i : ℕ) (x : X) :
    (b.paleyWiener hlam0 hlam1 hpert).coord i x =
      b.coord i ((b.paleyWienerEquiv hlam0 hlam1 hpert).symm x) := by
  rw [paleyWiener_def, map_coord_apply]

end SchauderBasis

namespace UnconditionalSchauderBasis

variable {β 𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] (b : UnconditionalSchauderBasis β 𝕜 X)

/-- Paley–Wiener isomorphism for an unconditional Schauder basis. -/
def paleyWienerEquiv {g : β → X} {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hpert : ∀ (s : Finset β) (c : β → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖) : X ≃L[𝕜] X :=
  GeneralSchauderBasis.paleyWienerEquiv b hlam0 hlam1 hpert

@[simp] theorem paleyWienerEquiv_apply_basis {g : β → X} {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hpert : ∀ (s : Finset β) (c : β → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖) (i : β) :
    b.paleyWienerEquiv hlam0 hlam1 hpert (b i) = g i :=
  GeneralSchauderBasis.paleyWienerEquiv_apply_basis b hlam0 hlam1 hpert i

/-- Operator-norm bound `‖id - b.paleyWienerEquiv‖ ≤ lam` for an unconditional Schauder basis. -/
theorem norm_id_sub_paleyWienerEquiv_le {g : β → X} {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hpert : ∀ (s : Finset β) (c : β → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖) :
    ‖ContinuousLinearMap.id 𝕜 X - (b.paleyWienerEquiv hlam0 hlam1 hpert : X →L[𝕜] X)‖ ≤ lam :=
  GeneralSchauderBasis.norm_id_sub_paleyWienerEquiv_le b hlam0 hlam1 hpert

/-- Inverse operator-norm bound `‖(b.paleyWienerEquiv).symm‖ ≤ (1 - lam)⁻¹` for an unconditional
Schauder basis. -/
theorem norm_paleyWienerEquiv_symm_le {g : β → X} {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hpert : ∀ (s : Finset β) (c : β → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖) :
    ‖((b.paleyWienerEquiv hlam0 hlam1 hpert).symm : X →L[𝕜] X)‖ ≤ (1 - lam)⁻¹ :=
  GeneralSchauderBasis.norm_paleyWienerEquiv_symm_le b hlam0 hlam1 hpert

/-- **Paley–Wiener stability of unconditional Schauder bases.** Any perturbation `g : β → X` of
an unconditional Schauder basis `b` with finite-sum error constant `0 ≤ lam < 1` is again an
unconditional Schauder basis. -/
def paleyWiener {g : β → X} {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hpert : ∀ (s : Finset β) (c : β → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖) :
    UnconditionalSchauderBasis β 𝕜 X :=
  b.map (b.paleyWienerEquiv hlam0 hlam1 hpert)

theorem paleyWiener_def {g : β → X} {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hpert : ∀ (s : Finset β) (c : β → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖) :
    b.paleyWiener hlam0 hlam1 hpert = b.map (b.paleyWienerEquiv hlam0 hlam1 hpert) := (rfl)

@[simp] theorem paleyWiener_apply {g : β → X} {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hpert : ∀ (s : Finset β) (c : β → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖) (i : β) :
    (b.paleyWiener hlam0 hlam1 hpert : β → X) i = g i := by
  rw [paleyWiener_def, map_apply, paleyWienerEquiv_apply_basis]

@[simp] theorem paleyWiener_coord_apply {g : β → X} {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hpert : ∀ (s : Finset β) (c : β → 𝕜),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ lam * ‖∑ i ∈ s, c i • b i‖) (i : β) (x : X) :
    (b.paleyWiener hlam0 hlam1 hpert).coord i x =
      b.coord i ((b.paleyWienerEquiv hlam0 hlam1 hpert).symm x) := by
  rw [paleyWiener_def, map_coord_apply]

/-! ### 4. Concrete `ℓ²(ℕ, ℂ)` Witness and Sharpness at `lam = 1` -/

/-- Non-vacuity witness on `lp (fun _ : ℕ ↦ ℂ) 2`: perturbing the standard unconditional basis `b`
by `g 0 = b 0 + (1 / 2 : ℂ) • b 1` and `g (n + 1) = b (n + 1)` satisfies the Paley–Wiener bound
with `lam = 1 / 2`, breaks orthogonality (`⟪g 0, g 1⟫_ℂ ≠ 0`), and produces an unconditional
Schauder basis whose underlying family is `g`. -/
theorem lpTwo_paleyWiener_witness :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let b₀ : HilbertBasis ℕ ℂ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ H)
    let b : UnconditionalSchauderBasis ℕ ℂ H := b₀.toUnconditionalSchauderBasis
    let g : ℕ → H := fun n ↦ match n with | 0 => b 0 + (1 / 2 : ℂ) • b 1 | k + 1 => b (k + 1)
    (∀ (s : Finset ℕ) (c : ℕ → ℂ),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ (1 / 2 : ℝ) * ‖∑ i ∈ s, c i • b i‖) ∧
      inner ℂ (g 0) (g 1) ≠ 0 ∧ ∃ b' : UnconditionalSchauderBasis ℕ ℂ H, ⇑b' = g := by
  intro H b₀ b g
  have hb_norm : ∀ n : ℕ, ‖b n‖ = 1 := fun n ↦ b₀.orthonormal.1 n
  have hpert : ∀ (s : Finset ℕ) (c : ℕ → ℂ),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ (1 / 2 : ℝ) * ‖∑ i ∈ s, c i • b i‖ := fun s c ↦ by
    by_cases h0 : 0 ∈ s
    · have hsum_eq : ∑ i ∈ s, c i • (b i - g i) = -(c 0 • ((1 / 2 : ℂ) • b 1)) := by
        rw [← Finset.add_sum_erase _ _ h0]
        have herase : ∑ i ∈ s.erase 0, c i • (b i - g i) = 0 := Finset.sum_eq_zero fun i hi ↦ by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.ne_of_mem_erase hi); simp [g]
        rw [herase, add_zero]; dsimp only [g]; rw [sub_add_eq_sub_sub, sub_self, zero_sub, smul_neg]
      rw [hsum_eq, norm_neg, norm_smul, norm_smul, hb_norm 1, mul_one]
      have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
      rw [hhalf, mul_comm]; gcongr
      have hc0 : c 0 = inner ℂ (b 0) (∑ j ∈ s, c j • b j) := (b.coord_sum c h0).symm
      rw [hc0]
      exact (norm_inner_le_norm (b 0) (∑ j ∈ s, c j • b j)).trans_eq (by rw [hb_norm 0, one_mul])
    · have hsum_zero : ∑ i ∈ s, c i • (b i - g i) = 0 := Finset.sum_eq_zero fun i hi ↦ by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (fun h ↦ h0 (h ▸ hi)); simp [g]
      rw [hsum_zero, norm_zero]; positivity
  refine ⟨hpert, ?_, ⟨b.paleyWiener (by norm_num) (by norm_num) hpert,
    funext fun i ↦ b.paleyWiener_apply (by norm_num) (by norm_num) hpert i⟩⟩
  dsimp only [g]; rw [inner_add_left, inner_smul_left]
  have h01 : inner ℂ (b 0) (b 1) = 0 := b₀.orthonormal.2 (by decide)
  have h11 : inner ℂ (b 1) (b 1) = 1 := (orthonormal_iff_ite.mp b₀.orthonormal 1 1).trans (by simp)
  rw [h01, h11]; norm_num

end UnconditionalSchauderBasis

namespace GeneralSchauderBasis

/-- Sharpness of `lam < 1` in the Paley–Wiener theorem on `lp (fun _ : ℕ ↦ ℂ) 2`: setting
`g 0 = 0` and `g (n + 1) = b (n + 1)` for the standard orthonormal basis `b` satisfies the
finite-sum perturbation bound with `lam = 1`, yet `g` is not linearly independent and therefore
underlies no `GeneralSchauderBasis` for any summation filter `L`. -/
theorem lpTwo_paleyWiener_sharpness_at_one :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let b₀ : HilbertBasis ℕ ℂ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ H)
    let b : UnconditionalSchauderBasis ℕ ℂ H := b₀.toUnconditionalSchauderBasis
    let g : ℕ → H := fun n ↦ match n with | 0 => 0 | k + 1 => b (k + 1)
    (∀ (s : Finset ℕ) (c : ℕ → ℂ),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ (1 : ℝ) * ‖∑ i ∈ s, c i • b i‖) ∧
      ¬ LinearIndependent ℂ g ∧
      ∀ (L : SummationFilter ℕ), ¬ ∃ b' : GeneralSchauderBasis ℕ ℂ H L, ⇑b' = g := by
  intro H b₀ b g
  have hb_norm : ∀ n : ℕ, ‖b n‖ = 1 := fun n ↦ b₀.orthonormal.1 n
  have hpert : ∀ (s : Finset ℕ) (c : ℕ → ℂ),
      ‖∑ i ∈ s, c i • (b i - g i)‖ ≤ (1 : ℝ) * ‖∑ i ∈ s, c i • b i‖ := fun s c ↦ by
    rw [one_mul]
    by_cases h0 : 0 ∈ s
    · have hsum_eq : ∑ i ∈ s, c i • (b i - g i) = c 0 • b 0 := by
        rw [← Finset.add_sum_erase _ _ h0]
        have herase : ∑ i ∈ s.erase 0, c i • (b i - g i) = 0 := Finset.sum_eq_zero fun i hi ↦ by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.ne_of_mem_erase hi); simp [g]
        rw [herase, add_zero]; simp [g]
      rw [hsum_eq, norm_smul, hb_norm 0, mul_one]
      have hc0 : c 0 = inner ℂ (b 0) (∑ j ∈ s, c j • b j) := (b.coord_sum c h0).symm
      rw [hc0]
      exact (norm_inner_le_norm (b 0) (∑ j ∈ s, c j • b j)).trans_eq (by rw [hb_norm 0, one_mul])
    · have hsum_zero : ∑ i ∈ s, c i • (b i - g i) = 0 := Finset.sum_eq_zero fun i hi ↦ by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (fun h ↦ h0 (h ▸ hi)); simp [g]
      rw [hsum_zero, norm_zero]; exact norm_nonneg _
  have hnot_li : ¬ LinearIndependent ℂ g := fun hli ↦ hli.ne_zero 0 rfl
  exact ⟨hpert, hnot_li, fun L ⟨b', hb'⟩ ↦ hnot_li (hb' ▸ b'.linearIndependent)⟩

end GeneralSchauderBasis
