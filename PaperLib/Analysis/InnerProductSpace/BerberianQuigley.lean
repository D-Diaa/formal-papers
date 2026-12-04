module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Berberian–Quigley Ultrapower Representation of Bounded Hilbert-Space Operators

This module constructs the Berberian–Quigley ultrapower Hilbert space $\widetilde{H}$ of a complex
or real inner product space $H$ along a nonprincipal ultrafilter $\mathcal{U}$ on $\mathbb{N}$ and
the canonical unital isometric $*$-homomorphism $\pi : B(H) \to B(\widetilde{H})$ converting
approximate proper vectors into exact eigenvectors.

## Main declarations

- `InnerProductSpace.BerberianQuigleySpace`: the Hilbert-space completion of the separation
  quotient of $\ell^\infty(\mathbb{N}, H)$ equipped with the ultrafilter inner product
  $\langle [x_n], [y_n] \rangle = \lim_{n \to \mathcal{U}} \langle x_n, y_n \rangle$.
- `InnerProductSpace.BerberianQuigleySpace.embed`: canonical isometric linear embedding
  $H \hookrightarrow \widetilde{H}$ sending $v$ to the constant sequence $[v]$.
- `ContinuousLinearMap.berberianQuigleyMap`: canonical unital isometric $*$-homomorphism
  $\pi : (H \toL[\mathbb{K}] H) \to (\widetilde{H} \toL[\mathbb{K}] \widetilde{H})$ satisfying
  `‖π(A)‖ = ‖A‖`, `spectrum 𝕜 (π(A)) = spectrum 𝕜 A`, `resolvent (π(A)) z = π(resolvent A z)`,
  and `(π(T)).IsPositive ↔ T.IsPositive`.
- `ContinuousLinearMap.exists_unit_adjoint_mul_self_apply_eq`: existence of a unit vector
  $\widetilde{x} \in \widetilde{H}$ with $\pi(T)^* \pi(T) \widetilde{x} = \|T\|^2 \widetilde{x}$
  for every bounded operator $T \in B(H)$ on a nontrivial inner product space $H$.
-/

public section

open Filter Metric Set Topology UniformSpace
open scoped BoundedContinuousFunction InnerProductSpace

namespace InnerProductSpace

section PreAlgebra

universe u v

/-- Bounded sequence space $\ell^\infty(\mathbb{N}, H)$ carrying the ultrafilter pre-inner
product. -/
structure PreBerberianQuigley (_𝕜 : Type u) (H : Type v) [NormedAddCommGroup H] where
  /-- Underlying bounded sequence `ℕ →ᵇ H`. -/
  toBCF : BoundedContinuousFunction ℕ H

variable {𝕜 : Type u} {H : Type v} [NormedAddCommGroup H]

@[ext]
theorem PreBerberianQuigley.ext
    {x y : PreBerberianQuigley 𝕜 H} (h : x.toBCF = y.toBCF) : x = y := by
  cases x; cases y; congr

private def PreBerberianQuigley.ofBCF
    (x : BoundedContinuousFunction ℕ H) : PreBerberianQuigley 𝕜 H :=
  ⟨x⟩

@[instance_reducible]
noncomputable instance instAddCommGroupPreBQ :
    AddCommGroup (PreBerberianQuigley 𝕜 H) where
  add x y := ⟨x.toBCF + y.toBCF⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toBCF⟩
  sub x y := ⟨x.toBCF - y.toBCF⟩
  nsmul n x := ⟨n • x.toBCF⟩
  zsmul n x := ⟨n • x.toBCF⟩
  add_assoc x y z := PreBerberianQuigley.ext (add_assoc x.toBCF y.toBCF z.toBCF)
  zero_add x := PreBerberianQuigley.ext (zero_add x.toBCF)
  add_zero x := PreBerberianQuigley.ext (add_zero x.toBCF)
  nsmul_zero x := PreBerberianQuigley.ext (zero_smul ℕ x.toBCF)
  nsmul_succ n x := PreBerberianQuigley.ext (succ_nsmul x.toBCF n)
  sub_eq_add_neg x y := PreBerberianQuigley.ext (sub_eq_add_neg x.toBCF y.toBCF)
  zsmul_zero' x := PreBerberianQuigley.ext (zero_smul ℤ x.toBCF)
  zsmul_succ' n x := PreBerberianQuigley.ext (SubNegMonoid.zsmul_succ' n x.toBCF)
  zsmul_neg' n x := PreBerberianQuigley.ext (SubNegMonoid.zsmul_neg' n x.toBCF)
  neg_add_cancel x := PreBerberianQuigley.ext (neg_add_cancel x.toBCF)
  add_comm x y := PreBerberianQuigley.ext (add_comm x.toBCF y.toBCF)

@[simp]
private theorem PreBerberianQuigley.ofBCF_toBCF
    (x : BoundedContinuousFunction ℕ H) :
    (PreBerberianQuigley.ofBCF (𝕜 := 𝕜) x).toBCF = x := rfl

@[simp]
private theorem PreBerberianQuigley.add_toBCF (x y : PreBerberianQuigley 𝕜 H) :
    (x + y).toBCF = x.toBCF + y.toBCF := rfl

@[simp]
private theorem PreBerberianQuigley.sub_toBCF (x y : PreBerberianQuigley 𝕜 H) :
    (x - y).toBCF = x.toBCF - y.toBCF := rfl

end PreAlgebra

section Construction

universe u v
variable (𝕜 : Type u) [RCLike 𝕜]
variable (H : Type v) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Nonprincipal ultrafilter on $\mathbb{N}$ extending `Filter.atTop`. -/
private noncomputable def bqUltrafilter : Ultrafilter ℕ :=
  Ultrafilter.of Filter.atTop

@[instance_reducible]
noncomputable instance instModulePreBQ : Module 𝕜 (PreBerberianQuigley 𝕜 H) where
  smul c x := ⟨c • x.toBCF⟩
  one_smul x := PreBerberianQuigley.ext (one_smul 𝕜 x.toBCF)
  mul_smul c d x := PreBerberianQuigley.ext (mul_smul c d x.toBCF)
  smul_zero c := PreBerberianQuigley.ext (smul_zero c)
  smul_add c x y := PreBerberianQuigley.ext (smul_add c x.toBCF y.toBCF)
  add_smul c d x := PreBerberianQuigley.ext (add_smul c d x.toBCF)
  zero_smul x := PreBerberianQuigley.ext (zero_smul 𝕜 x.toBCF)

@[simp]
private theorem PreBerberianQuigley.smul_toBCF (c : 𝕜) (x : PreBerberianQuigley 𝕜 H) :
    (c • x).toBCF = c • x.toBCF := rfl

/-- Ultrafilter sesquilinear pre-inner product on $\ell^\infty(\mathbb{N}, H)$. -/
noncomputable def preBQInner (x y : PreBerberianQuigley 𝕜 H) : 𝕜 :=
  Filter.limUnder (bqUltrafilter : Filter ℕ) fun n ↦ ⟪x.toBCF n, y.toBCF n⟫_𝕜

/-- Every bounded sequence `x, y : BoundedContinuousFunction ℕ H` has convergent inner products
along `bqUltrafilter`. -/
private theorem tendsto_preBQInner (x y : PreBerberianQuigley 𝕜 H) :
    Filter.Tendsto (fun n ↦ ⟪x.toBCF n, y.toBCF n⟫_𝕜)
      (bqUltrafilter : Filter ℕ) (𝓝 (preBQInner 𝕜 H x y)) := by
  have hmem : ∀ n : ℕ, ⟪x.toBCF n, y.toBCF n⟫_𝕜 ∈
      Metric.closedBall (0 : 𝕜) (‖x.toBCF‖ * ‖y.toBCF‖) := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (x.toBCF.norm_coe_le_norm n) (y.toBCF.norm_coe_le_norm n)
        (norm_nonneg _) (norm_nonneg _))
  have hcomp : IsCompact (Metric.closedBall (0 : 𝕜) (‖x.toBCF‖ * ‖y.toBCF‖)) :=
    isCompact_closedBall (0 : 𝕜) (‖x.toBCF‖ * ‖y.toBCF‖)
  let U' : Ultrafilter 𝕜 := bqUltrafilter.map (fun n ↦ ⟪x.toBCF n, y.toBCF n⟫_𝕜)
  have hle : (U' : Filter 𝕜) ≤
      Filter.principal (Metric.closedBall (0 : 𝕜) (‖x.toBCF‖ * ‖y.toBCF‖)) := by
    rw [Filter.le_principal_iff]
    change (fun n ↦ ⟪x.toBCF n, y.toBCF n⟫_𝕜) ⁻¹'
      Metric.closedBall (0 : 𝕜) (‖x.toBCF‖ * ‖y.toBCF‖) ∈ bqUltrafilter
    exact Filter.Eventually.of_forall hmem
  obtain ⟨z, _, hz⟩ := hcomp.ultrafilter_le_nhds U' hle
  exact tendsto_nhds_limUnder ⟨z, hz⟩

/-- `PreInnerProductSpace.Core` structure on `PreBerberianQuigley 𝕜 H`. -/
@[instance_reducible]
noncomputable def preBQCore : PreInnerProductSpace.Core 𝕜 (PreBerberianQuigley 𝕜 H) where
  inner := preBQInner 𝕜 H
  conj_inner_symm x y := by
    have h1 := ((continuous_star (R := 𝕜)).tendsto (preBQInner 𝕜 H y x)).comp
      (tendsto_preBQInner 𝕜 H y x)
    have h2 : (star ∘ fun n ↦ ⟪y.toBCF n, x.toBCF n⟫_𝕜) =
        fun n ↦ ⟪x.toBCF n, y.toBCF n⟫_𝕜 := by
      ext n; exact inner_conj_symm _ _
    rw [h2] at h1
    exact tendsto_nhds_unique h1 (tendsto_preBQInner 𝕜 H x y)
  re_inner_nonneg x := by
    have h1 := ((RCLike.continuous_re (K := 𝕜)).tendsto (preBQInner 𝕜 H x x)).comp
      (tendsto_preBQInner 𝕜 H x x)
    exact ge_of_tendsto' h1 fun n ↦ inner_self_nonneg
  add_left x y z := by
    have h1 := (tendsto_preBQInner 𝕜 H x z).add (tendsto_preBQInner 𝕜 H y z)
    have h2 : (fun n ↦ ⟪x.toBCF n, z.toBCF n⟫_𝕜 + ⟪y.toBCF n, z.toBCF n⟫_𝕜) =
        fun n ↦ ⟪(x + y).toBCF n, z.toBCF n⟫_𝕜 := by
      ext n
      exact (inner_add_left (𝕜 := 𝕜) (x.toBCF n) (y.toBCF n) (z.toBCF n)).symm
    rw [h2] at h1
    exact tendsto_nhds_unique (tendsto_preBQInner 𝕜 H (x + y) z) h1
  smul_left x y r := by
    have h1 := (((continuous_const (y := starRingEnd 𝕜 r)).mul continuous_id).tendsto
      (preBQInner 𝕜 H x y)).comp (tendsto_preBQInner 𝕜 H x y)
    simp only [Function.comp_def, Pi.mul_apply, id_eq] at h1
    have h2 : (fun n ↦ starRingEnd 𝕜 r * ⟪x.toBCF n, y.toBCF n⟫_𝕜) =
        fun n ↦ ⟪(r • x).toBCF n, y.toBCF n⟫_𝕜 := by
      ext n
      rw [PreBerberianQuigley.smul_toBCF, FunLike.coe_smul, Pi.smul_apply]
      exact (inner_smul_left (𝕜 := 𝕜) (x.toBCF n) (y.toBCF n) r).symm
    rw [h2] at h1
    exact tendsto_nhds_unique (tendsto_preBQInner 𝕜 H (r • x) y) h1

noncomputable instance instSeminormedAddCommGroupPreBQ :
    SeminormedAddCommGroup (PreBerberianQuigley 𝕜 H) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := preBQCore 𝕜 H)

noncomputable instance instInnerProductSpacePreBQ :
    InnerProductSpace 𝕜 (PreBerberianQuigley 𝕜 H) :=
  InnerProductSpace.ofCore (preBQCore 𝕜 H)

/-- Berberian–Quigley ultrapower Hilbert space $\widetilde{H}$ obtained as the completion of the
separation quotient of $\ell^\infty(\mathbb{N}, H)$ under the ultrafilter inner product. -/
def BerberianQuigleySpace : Type v :=
  UniformSpace.Completion (SeparationQuotient (PreBerberianQuigley 𝕜 H))

noncomputable instance instNormedAddCommGroupBQ :
    NormedAddCommGroup (BerberianQuigleySpace 𝕜 H) :=
  inferInstanceAs (NormedAddCommGroup
    (UniformSpace.Completion (SeparationQuotient (PreBerberianQuigley 𝕜 H))))

noncomputable instance instInnerProductSpaceBQ :
    InnerProductSpace 𝕜 (BerberianQuigleySpace 𝕜 H) :=
  inferInstanceAs (InnerProductSpace 𝕜
    (UniformSpace.Completion (SeparationQuotient (PreBerberianQuigley 𝕜 H))))

instance instCompleteSpaceBQ : CompleteSpace (BerberianQuigleySpace 𝕜 H) :=
  inferInstanceAs (CompleteSpace
    (UniformSpace.Completion (SeparationQuotient (PreBerberianQuigley 𝕜 H))))

/-- Canonical map `PreBerberianQuigley 𝕜 H → BerberianQuigleySpace 𝕜 H`. -/
private noncomputable def mkBQ (x : PreBerberianQuigley 𝕜 H) : BerberianQuigleySpace 𝕜 H :=
  UniformSpace.Completion.coe' (SeparationQuotient.mk x)

private theorem inner_mkBQ (x y : PreBerberianQuigley 𝕜 H) :
    ⟪mkBQ 𝕜 H x, mkBQ 𝕜 H y⟫_𝕜 = preBQInner 𝕜 H x y := by
  change ⟪(UniformSpace.Completion.coe' (SeparationQuotient.mk x) :
      UniformSpace.Completion (SeparationQuotient (PreBerberianQuigley 𝕜 H))),
    UniformSpace.Completion.coe' (SeparationQuotient.mk y)⟫_𝕜 = preBQInner 𝕜 H x y
  exact (UniformSpace.Completion.inner_coe (𝕜 := 𝕜)
    (SeparationQuotient.mk x) (SeparationQuotient.mk y)).trans
    (SeparationQuotient.inner_mk_mk x y)

private theorem mkBQ_add (x y : PreBerberianQuigley 𝕜 H) :
    mkBQ 𝕜 H (x + y) = mkBQ 𝕜 H x + mkBQ 𝕜 H y := by
  change (UniformSpace.Completion.coe' (SeparationQuotient.mk (x + y)) :
      UniformSpace.Completion (SeparationQuotient (PreBerberianQuigley 𝕜 H))) =
    UniformSpace.Completion.coe' (SeparationQuotient.mk x) +
      UniformSpace.Completion.coe' (SeparationQuotient.mk y)
  exact UniformSpace.Completion.coe_add (SeparationQuotient.mk x) (SeparationQuotient.mk y)

private theorem mkBQ_smul (c : 𝕜) (x : PreBerberianQuigley 𝕜 H) :
    mkBQ 𝕜 H (c • x) = c • mkBQ 𝕜 H x := by
  change (UniformSpace.Completion.coe' (SeparationQuotient.mk (c • x)) :
      UniformSpace.Completion (SeparationQuotient (PreBerberianQuigley 𝕜 H))) =
    c • UniformSpace.Completion.coe' (SeparationQuotient.mk x)
  exact UniformSpace.Completion.coe_smul c (SeparationQuotient.mk x)

private theorem norm_mkBQ_eq (x : PreBerberianQuigley 𝕜 H) :
    ‖mkBQ 𝕜 H x‖ = ‖SeparationQuotient.mk x‖ := by
  change ‖(UniformSpace.Completion.coe' (SeparationQuotient.mk x) :
      UniformSpace.Completion (SeparationQuotient (PreBerberianQuigley 𝕜 H)))‖ =
    ‖SeparationQuotient.mk x‖
  exact UniformSpace.Completion.norm_coe (SeparationQuotient.mk x)

private theorem induction_on_mkBQ {P : BerberianQuigleySpace 𝕜 H → Prop}
    (hclosed : IsClosed {ξ : BerberianQuigleySpace 𝕜 H | P ξ})
    (hmk : ∀ x : PreBerberianQuigley 𝕜 H, P (mkBQ 𝕜 H x))
    (ξ : BerberianQuigleySpace 𝕜 H) : P ξ :=
  @UniformSpace.Completion.denseRange_coe (SeparationQuotient (PreBerberianQuigley 𝕜 H)) _
    |>.induction_on ξ hclosed fun q ↦ by rcases q with ⟨x⟩; exact hmk x

private theorem norm_mkBQ_sq (x : PreBerberianQuigley 𝕜 H) :
    ‖mkBQ 𝕜 H x‖ ^ 2 = RCLike.re (preBQInner 𝕜 H x x) := by
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), inner_mkBQ]

private theorem tendsto_norm_sq_preBQ (x : PreBerberianQuigley 𝕜 H) :
    Filter.Tendsto (fun n ↦ ‖x.toBCF n‖ ^ 2)
      (bqUltrafilter : Filter ℕ) (𝓝 (‖mkBQ 𝕜 H x‖ ^ 2)) := by
  have h1 := ((RCLike.continuous_re (K := 𝕜)).tendsto (preBQInner 𝕜 H x x)).comp
    (tendsto_preBQInner 𝕜 H x x)
  have h2 : ((RCLike.re (K := 𝕜)) ∘ fun n ↦ ⟪x.toBCF n, x.toBCF n⟫_𝕜) =
      fun n ↦ ‖x.toBCF n‖ ^ 2 := by
    ext n; exact inner_self_eq_norm_sq (𝕜 := 𝕜) _
  rw [h2, ← norm_mkBQ_sq 𝕜 H x] at h1
  exact h1

/-- Canonical linear isometric embedding $H \hookrightarrow \widetilde{H}$ sending $v \in H$ to
the constant sequence $[v]$. -/
noncomputable def BerberianQuigleySpace.embed : H →ₗᵢ[𝕜] BerberianQuigleySpace 𝕜 H where
  toFun v := mkBQ 𝕜 H (PreBerberianQuigley.ofBCF (BoundedContinuousFunction.const ℕ v))
  map_add' u v := by
    rw [← mkBQ_add]
    congr 1
  map_smul' c v := by
    dsimp only [RingHom.id_apply]
    rw [← mkBQ_smul]
    congr 1
  norm_map' v := by
    let cv : PreBerberianQuigley 𝕜 H :=
      PreBerberianQuigley.ofBCF (BoundedContinuousFunction.const ℕ v)
    have hlim : Filter.Tendsto (fun _ : ℕ ↦ ‖v‖ ^ 2)
        (bqUltrafilter : Filter ℕ) (𝓝 (‖v‖ ^ 2)) := tendsto_const_nhds
    have hsq : ‖mkBQ 𝕜 H cv‖ ^ 2 = ‖v‖ ^ 2 :=
      tendsto_nhds_unique (tendsto_norm_sq_preBQ 𝕜 H cv) hlim
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg v)).mp hsq

/-- Inner-product preservation for `BerberianQuigleySpace.embed`. -/
theorem BerberianQuigleySpace.inner_embed (u v : H) :
    ⟪BerberianQuigleySpace.embed 𝕜 H u, BerberianQuigleySpace.embed 𝕜 H v⟫_𝕜 = ⟪u, v⟫_𝕜 := by
  let cu : PreBerberianQuigley 𝕜 H :=
    PreBerberianQuigley.ofBCF (BoundedContinuousFunction.const ℕ u)
  let cv : PreBerberianQuigley 𝕜 H :=
    PreBerberianQuigley.ofBCF (BoundedContinuousFunction.const ℕ v)
  rw [BerberianQuigleySpace.embed, LinearIsometry.coe_mk]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [inner_mkBQ]
  exact tendsto_nhds_unique (tendsto_preBQInner 𝕜 H cu cv) tendsto_const_nhds

end Construction

end InnerProductSpace

namespace ContinuousLinearMap

open InnerProductSpace

section Representation

universe u v
variable {𝕜 : Type u} [RCLike 𝕜]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Sequence-wise application of a bounded operator `A : H →L[𝕜] H`. -/
private noncomputable def preBQApply (A : H →L[𝕜] H)
    (x : InnerProductSpace.PreBerberianQuigley 𝕜 H) :
    InnerProductSpace.PreBerberianQuigley 𝕜 H :=
  InnerProductSpace.PreBerberianQuigley.ofBCF <|
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun n ↦ A (x.toBCF n)) (‖A‖ * ‖x.toBCF‖) fun n ↦
      (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (x.toBCF.norm_coe_le_norm n) (norm_nonneg A))

@[simp]
private theorem preBQApply_toBCF_apply (A : H →L[𝕜] H)
    (x : InnerProductSpace.PreBerberianQuigley 𝕜 H) (n : ℕ) :
    (preBQApply A x).toBCF n = A (x.toBCF n) := by
  dsimp only [preBQApply, InnerProductSpace.PreBerberianQuigley.ofBCF_toBCF]
  exact congrFun (BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete _ _ _) n

private theorem norm_mkBQ_preBQApply_le (A : H →L[𝕜] H)
    (x : InnerProductSpace.PreBerberianQuigley 𝕜 H) :
    ‖InnerProductSpace.mkBQ 𝕜 H (preBQApply A x)‖ ≤
      ‖A‖ * ‖InnerProductSpace.mkBQ 𝕜 H x‖ := by
  have hsq : ‖InnerProductSpace.mkBQ 𝕜 H (preBQApply A x)‖ ^ 2 ≤
      (‖A‖ * ‖InnerProductSpace.mkBQ 𝕜 H x‖) ^ 2 := by
    have hlim_rhs : Filter.Tendsto (fun n ↦ ‖A‖ ^ 2 * ‖x.toBCF n‖ ^ 2)
        (InnerProductSpace.bqUltrafilter : Filter ℕ)
        (𝓝 (‖A‖ ^ 2 * ‖InnerProductSpace.mkBQ 𝕜 H x‖ ^ 2)) :=
      (InnerProductSpace.tendsto_norm_sq_preBQ 𝕜 H x).const_mul (‖A‖ ^ 2)
    have hle : ‖InnerProductSpace.mkBQ 𝕜 H (preBQApply A x)‖ ^ 2 ≤
        ‖A‖ ^ 2 * ‖InnerProductSpace.mkBQ 𝕜 H x‖ ^ 2 := by
      refine tendsto_le_of_eventuallyLE
        (InnerProductSpace.tendsto_norm_sq_preBQ 𝕜 H (preBQApply A x)) hlim_rhs
        (Filter.Eventually.of_forall fun n ↦ ?_)
      have hn : ‖(preBQApply A x).toBCF n‖ ≤ ‖A‖ * ‖x.toBCF n‖ := by
        rw [preBQApply_toBCF_apply]; exact A.le_opNorm _
      nlinarith [norm_nonneg ((preBQApply A x).toBCF n), norm_nonneg A, norm_nonneg (x.toBCF n)]
    linarith [show (‖A‖ * ‖InnerProductSpace.mkBQ 𝕜 H x‖) ^ 2 =
      ‖A‖ ^ 2 * ‖InnerProductSpace.mkBQ 𝕜 H x‖ ^ 2 by ring]
  exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hsq

/-- Bounded linear operator on the intermediate separation quotient. -/
private noncomputable def sepBQMap (A : H →L[𝕜] H) :
    SeparationQuotient (InnerProductSpace.PreBerberianQuigley 𝕜 H) →L[𝕜]
      SeparationQuotient (InnerProductSpace.PreBerberianQuigley 𝕜 H) :=
  LinearMap.mkContinuous
    { toFun := SeparationQuotient.lift
        (fun x ↦ SeparationQuotient.mk (preBQApply A x))
        fun x y hxy ↦ by
          rw [← SeparationQuotient.mk_eq_mk, ← dist_eq_zero, dist_eq_norm,
            ← SeparationQuotient.mk_sub] at hxy
          have hsub : preBQApply A x - preBQApply A y = preBQApply A (x - y) := by
            apply InnerProductSpace.PreBerberianQuigley.ext
            apply BoundedContinuousFunction.ext; intro n
            simp [map_sub]
          rw [← sub_eq_zero, ← SeparationQuotient.mk_sub, hsub, ← norm_le_zero_iff]
          have hle : ‖SeparationQuotient.mk (preBQApply A (x - y))‖ ≤
              ‖A‖ * ‖SeparationQuotient.mk (x - y)‖ := by
            simpa only [InnerProductSpace.norm_mkBQ_eq] using norm_mkBQ_preBQApply_le A (x - y)
          rw [hxy, mul_zero] at hle
          exact hle
      map_add' := fun ξ η ↦ Quotient.ind₂ (fun x y ↦ by
        change SeparationQuotient.mk (preBQApply A (x + y)) =
          SeparationQuotient.mk (preBQApply A x) + SeparationQuotient.mk (preBQApply A y)
        rw [← SeparationQuotient.mk_add]
        congr 1
        apply InnerProductSpace.PreBerberianQuigley.ext
        apply BoundedContinuousFunction.ext; intro n
        simp [map_add]) ξ η
      map_smul' := fun c ↦ Quotient.ind fun x ↦ by
        change SeparationQuotient.mk (preBQApply A (c • x)) =
          c • SeparationQuotient.mk (preBQApply A x)
        rw [← SeparationQuotient.mk_smul]
        congr 1
        apply InnerProductSpace.PreBerberianQuigley.ext
        apply BoundedContinuousFunction.ext; intro n
        simp [map_smul] }
    ‖A‖
    fun ξ ↦ by
      rcases ξ with ⟨x⟩
      exact (InnerProductSpace.norm_mkBQ_eq 𝕜 H _).symm.trans_le
        ((norm_mkBQ_preBQApply_le A x).trans
          (mul_le_mul_of_nonneg_left (InnerProductSpace.norm_mkBQ_eq 𝕜 H x).le (norm_nonneg A)))

/-- Canonical representation $\pi : (H \toL[\mathbb{K}] H) \to
(\widetilde{H} \toL[\mathbb{K}] \widetilde{H})$ lifting bounded operators componentwise to the
Berberian–Quigley ultrapower Hilbert space. -/
noncomputable def berberianQuigleyMap (A : H →L[𝕜] H) :
    BerberianQuigleySpace 𝕜 H →L[𝕜] BerberianQuigleySpace 𝕜 H :=
  (sepBQMap A).completion

private theorem berberianQuigleyMap_mkBQ (A : H →L[𝕜] H)
    (x : InnerProductSpace.PreBerberianQuigley 𝕜 H) :
    berberianQuigleyMap A (InnerProductSpace.mkBQ 𝕜 H x) =
      InnerProductSpace.mkBQ 𝕜 H (preBQApply A x) := by
  dsimp only [berberianQuigleyMap, InnerProductSpace.mkBQ]
  exact ContinuousLinearMap.completion_apply_coe (sepBQMap A) (SeparationQuotient.mk x)

/-- Action of `berberianQuigleyMap A` on embedded vectors `BerberianQuigleySpace.embed 𝕜 H v`. -/
@[simp]
theorem berberianQuigleyMap_embed (A : H →L[𝕜] H) (v : H) :
    berberianQuigleyMap A (BerberianQuigleySpace.embed 𝕜 H v) =
      BerberianQuigleySpace.embed 𝕜 H (A v) := by
  change berberianQuigleyMap A
    (InnerProductSpace.mkBQ 𝕜 H
      (InnerProductSpace.PreBerberianQuigley.ofBCF (BoundedContinuousFunction.const ℕ v))) =
    InnerProductSpace.mkBQ 𝕜 H
      (InnerProductSpace.PreBerberianQuigley.ofBCF (BoundedContinuousFunction.const ℕ (A v)))
  rw [berberianQuigleyMap_mkBQ]
  congr 1

/-- Exact operator-norm preservation `‖berberianQuigleyMap A‖ = ‖A‖`. -/
@[simp]
theorem norm_berberianQuigleyMap (A : H →L[𝕜] H) :
    ‖berberianQuigleyMap A‖ = ‖A‖ := by
  apply le_antisymm
  · refine opNorm_le_bound _ (norm_nonneg A) fun ξ ↦ ?_
    refine InnerProductSpace.induction_on_mkBQ 𝕜 H
      (isClosed_le (berberianQuigleyMap A).continuous.norm
        ((continuous_const (X := BerberianQuigleySpace 𝕜 H) (y := ‖A‖)).mul
          (continuous_norm (E := BerberianQuigleySpace 𝕜 H))))
      (fun x ↦ ?_) ξ
    rw [berberianQuigleyMap_mkBQ]
    exact norm_mkBQ_preBQApply_le A x
  · refine opNorm_le_bound _ (norm_nonneg (berberianQuigleyMap A)) fun v ↦ ?_
    calc ‖A v‖ = ‖BerberianQuigleySpace.embed 𝕜 H (A v)‖ :=
          ((BerberianQuigleySpace.embed 𝕜 H).norm_map (A v)).symm
      _ = ‖berberianQuigleyMap A (BerberianQuigleySpace.embed 𝕜 H v)‖ := by
          rw [berberianQuigleyMap_embed]
      _ ≤ ‖berberianQuigleyMap A‖ * ‖BerberianQuigleySpace.embed 𝕜 H v‖ :=
          (berberianQuigleyMap A).le_opNorm _
      _ = ‖berberianQuigleyMap A‖ * ‖v‖ := by
          rw [(BerberianQuigleySpace.embed 𝕜 H).norm_map]

/-- Dense-set extensionality helper on `BerberianQuigleySpace 𝕜 H`. -/
private theorem eq_of_eq_on_mkBQ {S T : BerberianQuigleySpace 𝕜 H →L[𝕜] BerberianQuigleySpace 𝕜 H}
    (h : ∀ x : InnerProductSpace.PreBerberianQuigley 𝕜 H,
      S (InnerProductSpace.mkBQ 𝕜 H x) = T (InnerProductSpace.mkBQ 𝕜 H x)) :
    S = T := by
  ext ξ
  exact InnerProductSpace.induction_on_mkBQ 𝕜 H
    (isClosed_eq S.continuous T.continuous) h ξ

/-- Identity preservation `berberianQuigleyMap 1 = 1`. -/
@[simp]
theorem berberianQuigleyMap_one :
    berberianQuigleyMap (1 : H →L[𝕜] H) = 1 := by
  refine eq_of_eq_on_mkBQ fun x ↦ ?_
  rw [berberianQuigleyMap_mkBQ, one_apply_eq_self]
  congr 1

/-- Multiplicativity `berberianQuigleyMap (A * B) = berberianQuigleyMap A * berberianQuigleyMap B`.
-/
@[simp]
theorem berberianQuigleyMap_mul (A B : H →L[𝕜] H) :
    berberianQuigleyMap (A * B) = berberianQuigleyMap A * berberianQuigleyMap B := by
  refine eq_of_eq_on_mkBQ fun x ↦ ?_
  change berberianQuigleyMap (A * B) (InnerProductSpace.mkBQ 𝕜 H x) =
    berberianQuigleyMap A (berberianQuigleyMap B (InnerProductSpace.mkBQ 𝕜 H x))
  rw [berberianQuigleyMap_mkBQ, berberianQuigleyMap_mkBQ, berberianQuigleyMap_mkBQ]
  congr 1

/-- Additivity `berberianQuigleyMap (A + B) = berberianQuigleyMap A + berberianQuigleyMap B`. -/
@[simp]
theorem berberianQuigleyMap_add (A B : H →L[𝕜] H) :
    berberianQuigleyMap (A + B) = berberianQuigleyMap A + berberianQuigleyMap B := by
  refine eq_of_eq_on_mkBQ fun x ↦ ?_
  rw [berberianQuigleyMap_mkBQ, add_apply,
    berberianQuigleyMap_mkBQ, berberianQuigleyMap_mkBQ, ← InnerProductSpace.mkBQ_add]
  congr 1

/-- Scalar-multiplication preservation `berberianQuigleyMap (c • A) = c • berberianQuigleyMap A`. -/
@[simp]
theorem berberianQuigleyMap_smul (c : 𝕜) (A : H →L[𝕜] H) :
    berberianQuigleyMap (c • A) = c • berberianQuigleyMap A := by
  refine eq_of_eq_on_mkBQ fun x ↦ ?_
  rw [berberianQuigleyMap_mkBQ, smul_apply, berberianQuigleyMap_mkBQ, ← InnerProductSpace.mkBQ_smul]
  congr 1

/-- Adjoint preservation `berberianQuigleyMap A.adjoint = (berberianQuigleyMap A).adjoint` on
complete inner product spaces. -/
@[simp]
theorem berberianQuigleyMap_adjoint [CompleteSpace H] (A : H →L[𝕜] H) :
    berberianQuigleyMap A.adjoint = (berberianQuigleyMap A).adjoint := by
  ext ξ
  refine InnerProductSpace.induction_on_mkBQ 𝕜 H
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun x ↦ ?_) ξ
  apply ext_inner_right 𝕜
  intro η
  refine InnerProductSpace.induction_on_mkBQ 𝕜 H
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun y ↦ ?_) η
  rw [berberianQuigleyMap_mkBQ, adjoint_inner_left, berberianQuigleyMap_mkBQ,
    InnerProductSpace.inner_mkBQ, InnerProductSpace.inner_mkBQ]
  have heq : (fun n ↦ ⟪(preBQApply A.adjoint x).toBCF n, y.toBCF n⟫_𝕜) =
      fun n ↦ ⟪x.toBCF n, (preBQApply A y).toBCF n⟫_𝕜 := by
    ext n; simp [adjoint_inner_left]
  have h1 := InnerProductSpace.tendsto_preBQInner 𝕜 H (preBQApply A.adjoint x) y
  rw [heq] at h1
  exact tendsto_nhds_unique h1 (InnerProductSpace.tendsto_preBQInner 𝕜 H x (preBQApply A y))

/-- Resolvent set inclusion `resolventSet 𝕜 A ⊆ resolventSet 𝕜 (berberianQuigleyMap A)` and
commutation `resolvent (berberianQuigleyMap A) z = berberianQuigleyMap (resolvent A z)`. -/
theorem resolvent_berberianQuigleyMap (A : H →L[𝕜] H) {z : 𝕜} (hz : z ∈ resolventSet 𝕜 A) :
    z ∈ resolventSet 𝕜 (berberianQuigleyMap A) ∧
      resolvent (berberianQuigleyMap A) z = berberianQuigleyMap (resolvent A z) := by
  let B := resolvent A z
  have h1 : (algebraMap 𝕜 (H →L[𝕜] H) z - A) * B = 1 :=
    Ring.mul_inverse_cancel _ (spectrum.mem_resolventSet_iff.mp hz)
  have h2 : B * (algebraMap 𝕜 (H →L[𝕜] H) z - A) = 1 :=
    Ring.inverse_mul_cancel _ (spectrum.mem_resolventSet_iff.mp hz)
  have hmap_sub : berberianQuigleyMap (algebraMap 𝕜 (H →L[𝕜] H) z - A) =
      algebraMap 𝕜 (BerberianQuigleySpace 𝕜 H →L[𝕜] BerberianQuigleySpace 𝕜 H) z -
        berberianQuigleyMap A := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, sub_eq_add_neg,
      berberianQuigleyMap_add, berberianQuigleyMap_smul, berberianQuigleyMap_one]
    have hneg : (-A).berberianQuigleyMap = -A.berberianQuigleyMap := by
      rw [show -A = (-1 : 𝕜) • A by simp, berberianQuigleyMap_smul, neg_one_smul]
    rw [hneg, ← sub_eq_add_neg]
  have hm1 : (algebraMap 𝕜 (BerberianQuigleySpace 𝕜 H →L[𝕜] BerberianQuigleySpace 𝕜 H) z -
      berberianQuigleyMap A) * berberianQuigleyMap B = 1 := by
    rw [← hmap_sub, ← berberianQuigleyMap_mul, h1, berberianQuigleyMap_one]
  have hm2 : berberianQuigleyMap B *
      (algebraMap 𝕜 (BerberianQuigleySpace 𝕜 H →L[𝕜] BerberianQuigleySpace 𝕜 H) z -
        berberianQuigleyMap A) = 1 := by
    rw [← hmap_sub, ← berberianQuigleyMap_mul, h2, berberianQuigleyMap_one]
  let uBQ : (BerberianQuigleySpace 𝕜 H →L[𝕜] BerberianQuigleySpace 𝕜 H)ˣ :=
    ⟨algebraMap 𝕜 _ z - berberianQuigleyMap A, berberianQuigleyMap B, hm1, hm2⟩
  have huBQ : IsUnit (algebraMap 𝕜 _ z - berberianQuigleyMap A) := ⟨uBQ, rfl⟩
  refine ⟨spectrum.mem_resolventSet_iff.mpr huBQ, ?_⟩
  rw [resolvent, show algebraMap 𝕜 _ z - berberianQuigleyMap A = (uBQ : _ →L[𝕜] _) from rfl,
    Ring.inverse_unit]
  rfl

/-- Exact spectrum preservation `spectrum 𝕜 (berberianQuigleyMap A) = spectrum 𝕜 A`. -/
@[simp]
theorem spectrum_berberianQuigleyMap [CompleteSpace H] (A : H →L[𝕜] H) :
    spectrum 𝕜 (berberianQuigleyMap A) = spectrum 𝕜 A := by
  ext z
  rw [← not_iff_not]
  have hiff : z ∈ resolventSet 𝕜 (berberianQuigleyMap A) ↔ z ∈ resolventSet 𝕜 A :=
    ⟨fun hz ↦ ?_, fun hz ↦ (resolvent_berberianQuigleyMap A hz).1⟩
  · exact (spectrum.notMem_iff.trans spectrum.mem_resolventSet_iff.symm).trans
      (hiff.trans (spectrum.mem_resolventSet_iff.trans spectrum.notMem_iff.symm))
  obtain ⟨u, hu⟩ := spectrum.mem_resolventSet_iff.mp hz
  let S : H →L[𝕜] H := algebraMap 𝕜 (H →L[𝕜] H) z - A
  have hmapS : berberianQuigleyMap S =
      (u : BerberianQuigleySpace 𝕜 H →L[𝕜] BerberianQuigleySpace 𝕜 H) := by
    rw [hu]
    dsimp only [S]
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, sub_eq_add_neg,
      berberianQuigleyMap_add, berberianQuigleyMap_smul, berberianQuigleyMap_one]
    have hneg : (-A).berberianQuigleyMap = -A.berberianQuigleyMap := by
      rw [show -A = (-1 : 𝕜) • A by simp, berberianQuigleyMap_smul, neg_one_smul]
    rw [hneg, ← sub_eq_add_neg]
  let uInv : BerberianQuigleySpace 𝕜 H →L[𝕜] BerberianQuigleySpace 𝕜 H := ↑(u⁻¹)
  let C : ℝ := max ‖uInv‖ 1
  have hlower : ∀ v : H, ‖v‖ ≤ C * ‖S v‖ := by
    intro v
    let ξ := BerberianQuigleySpace.embed 𝕜 H v
    have hξ : ξ = uInv ((u : BerberianQuigleySpace 𝕜 H →L[𝕜] BerberianQuigleySpace 𝕜 H) ξ) := by
      have h1 : uInv * (u : BerberianQuigleySpace 𝕜 H →L[𝕜] BerberianQuigleySpace 𝕜 H) = 1 :=
        Units.inv_mul u
      calc ξ = (1 : BerberianQuigleySpace 𝕜 H →L[𝕜] BerberianQuigleySpace 𝕜 H) ξ := rfl
        _ = (uInv * (u : BerberianQuigleySpace 𝕜 H →L[𝕜] BerberianQuigleySpace 𝕜 H)) ξ := by
            rw [h1]
        _ = uInv ((u : BerberianQuigleySpace 𝕜 H →L[𝕜] BerberianQuigleySpace 𝕜 H) ξ) := rfl
    calc ‖v‖ = ‖ξ‖ := ((BerberianQuigleySpace.embed 𝕜 H).norm_map v).symm
      _ = ‖uInv ((u : BerberianQuigleySpace 𝕜 H →L[𝕜] BerberianQuigleySpace 𝕜 H) ξ)‖ := by
          conv_lhs => rw [hξ]
      _ ≤ ‖uInv‖ * ‖(u : BerberianQuigleySpace 𝕜 H →L[𝕜] BerberianQuigleySpace 𝕜 H) ξ‖ :=
          uInv.le_opNorm _
      _ ≤ C * ‖berberianQuigleyMap S ξ‖ := by
          rw [hmapS]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ = C * ‖S v‖ := by
          rw [berberianQuigleyMap_embed, (BerberianQuigleySpace.embed 𝕜 H).norm_map]
  have hS_inj : Function.Injective S := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h0 := hlower v
    rw [hv, norm_zero, mul_zero] at h0
    exact norm_le_zero_iff.mp h0
  have hS_closed : IsClosed (Set.range S) :=
    (AntilipschitzWith.of_le_mul_dist (K := ⟨max C 0, le_max_right C 0⟩) fun v w ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact (hlower (v - w)).trans
        (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))).isClosed_range
      S.uniformContinuous
  have hadj_u : IsUnit (berberianQuigleyMap S.adjoint) := by
    rw [berberianQuigleyMap_adjoint, hmapS]
    exact u.isUnit.star
  obtain ⟨u', hu'⟩ := hadj_u
  let u'Inv : BerberianQuigleySpace 𝕜 H →L[𝕜] BerberianQuigleySpace 𝕜 H := ↑(u'⁻¹)
  let C' : ℝ := max ‖u'Inv‖ 1
  have hS_adj_lower : ∀ v : H, ‖v‖ ≤ C' * ‖S.adjoint v‖ := by
    intro v
    let ξ := BerberianQuigleySpace.embed 𝕜 H v
    have hξ : ξ = u'Inv ((u' : BerberianQuigleySpace 𝕜 H →L[𝕜] BerberianQuigleySpace 𝕜 H) ξ) := by
      have h1 : u'Inv * (u' : BerberianQuigleySpace 𝕜 H →L[𝕜] BerberianQuigleySpace 𝕜 H) = 1 :=
        Units.inv_mul u'
      calc ξ = (1 : BerberianQuigleySpace 𝕜 H →L[𝕜] BerberianQuigleySpace 𝕜 H) ξ := rfl
        _ = (u'Inv * (u' : BerberianQuigleySpace 𝕜 H →L[𝕜] BerberianQuigleySpace 𝕜 H)) ξ := by
            rw [h1]
        _ = u'Inv ((u' : BerberianQuigleySpace 𝕜 H →L[𝕜] BerberianQuigleySpace 𝕜 H) ξ) := rfl
    calc ‖v‖ = ‖ξ‖ := ((BerberianQuigleySpace.embed 𝕜 H).norm_map v).symm
      _ = ‖u'Inv ((u' : BerberianQuigleySpace 𝕜 H →L[𝕜] BerberianQuigleySpace 𝕜 H) ξ)‖ := by
          conv_lhs => rw [hξ]
      _ ≤ ‖u'Inv‖ * ‖(u' : BerberianQuigleySpace 𝕜 H →L[𝕜] BerberianQuigleySpace 𝕜 H) ξ‖ :=
          u'Inv.le_opNorm _
      _ ≤ C' * ‖berberianQuigleyMap S.adjoint ξ‖ := by
          rw [hu']; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ = C' * ‖S.adjoint v‖ := by
          rw [berberianQuigleyMap_embed, (BerberianQuigleySpace.embed 𝕜 H).norm_map]
  have hS_adj_inj : Function.Injective S.adjoint := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h0 := hS_adj_lower v
    rw [hv, norm_zero, mul_zero] at h0
    exact norm_le_zero_iff.mp h0
  have hS_dense : DenseRange S := by
    change Dense ((LinearMap.range S.toLinearMap : Submodule 𝕜 H) : Set H)
    have horth : (LinearMap.range S.toLinearMap).topologicalClosureᗮ = ⊥ := by
      refine eq_bot_iff.mpr fun v hv ↦ ?_
      rw [Submodule.mem_bot]
      apply hS_adj_inj
      rw [map_zero]
      apply ext_inner_left 𝕜
      intro w
      rw [adjoint_inner_right, inner_zero_right]
      exact hv (S w) (Submodule.le_topologicalClosure _ ⟨w, rfl⟩)
    have htop : (LinearMap.range S.toLinearMap).topologicalClosure = ⊤ :=
      Submodule.orthogonal_eq_bot_iff.mp horth
    exact Submodule.dense_iff_topologicalClosure_eq_top.mpr htop
  have hS_surj : Function.Surjective S := by
    rw [← Set.range_eq_univ, ← hS_closed.closure_eq, hS_dense.closure_range]
  let leq : H ≃ₗ[𝕜] H := LinearEquiv.ofBijective S.toLinearMap ⟨hS_inj, hS_surj⟩
  let e : H ≃L[𝕜] H :=
    leq.toContinuousLinearEquivOfBounds
      ‖S‖ C (fun v ↦ S.le_opNorm v) fun v ↦ by
        have h1 := hlower (leq.symm v)
        have h2 : S (leq.symm v) = v := leq.apply_symm_apply v
        rwa [h2] at h1
  exact spectrum.mem_resolventSet_iff.mpr ⟨⟨S, e.symm.toContinuousLinearMap,
    by ext v; exact e.apply_symm_apply v, by ext v; exact e.symm_apply_apply v⟩, rfl⟩

/-- Positivity equivalence `(berberianQuigleyMap T).IsPositive ↔ T.IsPositive` on complete inner
product spaces. -/
@[simp]
theorem isPositive_berberianQuigleyMap_iff [CompleteSpace H] (T : H →L[𝕜] H) :
    (berberianQuigleyMap T).IsPositive ↔ T.IsPositive := by
  rw [isPositive_def', isPositive_def']
  refine ⟨fun ⟨hsa, hquad⟩ ↦ ⟨?_, fun v ↦ ?_⟩, fun ⟨hsa, hquad⟩ ↦ ⟨?_, fun ξ ↦ ?_⟩⟩
  · rw [IsSelfAdjoint] at hsa ⊢
    ext u
    have hu := congrArg (fun S ↦ S (BerberianQuigleySpace.embed 𝕜 H u)) hsa
    simp only [ContinuousLinearMap.star_eq_adjoint, ← berberianQuigleyMap_adjoint,
      berberianQuigleyMap_embed] at hu
    exact (BerberianQuigleySpace.embed 𝕜 H).injective hu
  · have h := hquad (BerberianQuigleySpace.embed 𝕜 H v)
    simpa only [reApplyInnerSelf_apply, berberianQuigleyMap_embed,
      BerberianQuigleySpace.inner_embed] using h
  · rw [IsSelfAdjoint] at hsa ⊢
    simp only [ContinuousLinearMap.star_eq_adjoint, ← berberianQuigleyMap_adjoint] at hsa ⊢
    exact congrArg berberianQuigleyMap hsa
  · refine InnerProductSpace.induction_on_mkBQ 𝕜 H
      (isClosed_le continuous_const
        (RCLike.continuous_re.comp ((berberianQuigleyMap T).continuous.inner continuous_id)))
      (fun x ↦ ?_) ξ
    dsimp only [Function.comp_apply, id_eq, Set.mem_ofPred_eq]
    rw [berberianQuigleyMap_mkBQ, InnerProductSpace.inner_mkBQ]
    have ht := ((RCLike.continuous_re (K := 𝕜)).tendsto
      (InnerProductSpace.preBQInner 𝕜 H (preBQApply T x) x)).comp
      (InnerProductSpace.tendsto_preBQInner 𝕜 H (preBQApply T x) x)
    refine ge_of_tendsto' ht fun n ↦ ?_
    have hn : 0 ≤ RCLike.re (⟪T (x.toBCF n), x.toBCF n⟫_𝕜) := by
      simpa only [reApplyInnerSelf_apply] using hquad (x.toBCF n)
    simpa only [Function.comp_apply, preBQApply_toBCF_apply] using hn

/-- **Berberian–Quigley Norm-Attaining Eigenvalue Theorem**: for every bounded operator
$T : H \toL[\mathbb{K}] H$ on a nontrivial inner product space $H$, there exists a unit vector
$\widetilde{x} \in \widetilde{H}$ such that
$\pi(T)^* \pi(T) \widetilde{x} = \|T\|^2 \widetilde{x}$. -/
theorem exists_unit_adjoint_mul_self_apply_eq [Nontrivial H] (T : H →L[𝕜] H) :
    ∃ ξ : BerberianQuigleySpace 𝕜 H, ‖ξ‖ = 1 ∧
      ((berberianQuigleyMap T).adjoint * berberianQuigleyMap T) ξ =
        ((‖T‖ ^ 2 : ℝ) : 𝕜) • ξ := by
  let πT := berberianQuigleyMap T
  have hπT_norm : ‖πT‖ = ‖T‖ := norm_berberianQuigleyMap T
  have hπT_adj_norm : ‖πT.adjoint‖ = ‖T‖ := by
    rw [adjoint.norm_map, hπT_norm]
  rcases (norm_nonneg T).eq_or_lt with hT0 | hT_pos
  · obtain ⟨w, hw0⟩ := exists_ne (0 : H)
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let v : H := ((‖w‖⁻¹ : ℝ) : 𝕜) • w
    have hv : ‖v‖ = 1 := by
      dsimp only [v]
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hw_pos),
        inv_mul_cancel₀ hw_pos.ne']
    refine ⟨BerberianQuigleySpace.embed 𝕜 H v, ?_, ?_⟩
    · rw [(BerberianQuigleySpace.embed 𝕜 H).norm_map, hv]
    · have hT_zero : T = 0 := norm_le_zero_iff.mp hT0.symm.le
      have hπT_zero : πT = 0 := by
        dsimp only [πT]
        rw [hT_zero]
        ext ξ
        refine InnerProductSpace.induction_on_mkBQ 𝕜 H
          (isClosed_eq (berberianQuigleyMap (0 : H →L[𝕜] H)).continuous continuous_const)
          (fun x ↦ ?_) ξ
        rw [berberianQuigleyMap_mkBQ, zero_apply]
        have hsq : ‖InnerProductSpace.mkBQ 𝕜 H (preBQApply (0 : H →L[𝕜] H) x)‖ ^ 2 = 0 := by
          have ht := InnerProductSpace.tendsto_norm_sq_preBQ 𝕜 H (preBQApply (0 : H →L[𝕜] H) x)
          have h0 : (fun n : ℕ ↦ ‖(preBQApply (0 : H →L[𝕜] H) x).toBCF n‖ ^ 2) =
              fun _ ↦ (0 : ℝ) := by
            ext n; simp
          rw [h0] at ht
          exact tendsto_nhds_unique ht tendsto_const_nhds
        exact norm_le_zero_iff.mp (sq_eq_zero_iff.mp hsq).le
      change (πT.adjoint * πT) (BerberianQuigleySpace.embed 𝕜 H v) =
        ((‖T‖ ^ 2 : ℝ) : 𝕜) • BerberianQuigleySpace.embed 𝕜 H v
      rw [hπT_zero, ← hT0]
      simp
  · have hex : ∀ n : ℕ, ∃ x : H, ‖x‖ = 1 ∧
        ‖T‖ - ‖T‖ / ((n : ℝ) + 2) ≤ ‖T x‖ := by
      intro n
      have hlt : ‖T‖ - ‖T‖ / ((n : ℝ) + 2) < ‖T‖ := sub_lt_self _ (by positivity)
      obtain ⟨y, hy_lt1, hy_gt⟩ := T.exists_lt_apply_of_lt_opNorm hlt
      have hTy_pos : 0 < ‖T y‖ := by
        have h12 : ‖T‖ / ((n : ℝ) + 2) ≤ ‖T‖ / 2 :=
          div_le_div_of_nonneg_left hT_pos.le (by norm_num) (by linarith)
        linarith
      have hy_ne : y ≠ 0 := fun h0 ↦ by simp [h0] at hTy_pos
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
      let u : H := ((‖y‖⁻¹ : ℝ) : 𝕜) • y
      have hu1 : ‖u‖ = 1 := by
        dsimp only [u]
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hy_pos),
          inv_mul_cancel₀ hy_pos.ne']
      have hTu : ‖T‖ - ‖T‖ / ((n : ℝ) + 2) ≤ ‖T u‖ := by
        dsimp only [u]
        rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hy_pos)]
        have h1 : 1 ≤ ‖y‖⁻¹ := (one_le_inv₀ hy_pos).mpr hy_lt1.le
        nlinarith [hy_gt.le]
      exact ⟨u, hu1, hTu⟩
    choose seq hseq_norm hseq_T using hex
    let xSeq : InnerProductSpace.PreBerberianQuigley 𝕜 H :=
      InnerProductSpace.PreBerberianQuigley.ofBCF <|
        BoundedContinuousFunction.ofNormedAddCommGroupDiscrete seq 1 fun n ↦ (hseq_norm n).le
    let ξ : BerberianQuigleySpace 𝕜 H := InnerProductSpace.mkBQ 𝕜 H xSeq
    have hξ_norm : ‖ξ‖ = 1 := by
      have hlim : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ))
          (InnerProductSpace.bqUltrafilter : Filter ℕ) (𝓝 1) := tendsto_const_nhds
      have h1 : (fun n : ℕ ↦ ‖xSeq.toBCF n‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
        ext n
        dsimp only [xSeq, InnerProductSpace.PreBerberianQuigley.toBCF,
          InnerProductSpace.PreBerberianQuigley.ofBCF]
        rw [BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete, hseq_norm n, one_pow]
      have ht := InnerProductSpace.tendsto_norm_sq_preBQ 𝕜 H xSeq
      rw [h1] at ht
      have hsq : ‖ξ‖ ^ 2 = 1 ^ 2 := (tendsto_nhds_unique ht hlim).trans (one_pow 2).symm
      exact (sq_eq_sq₀ (norm_nonneg ξ) zero_le_one).mp hsq
    have hπTξ_norm : ‖πT ξ‖ = ‖T‖ := by
      have hlim_lo : Filter.Tendsto (fun n : ℕ ↦ (‖T‖ - ‖T‖ / ((n : ℝ) + 2)) ^ 2)
          Filter.atTop (𝓝 (‖T‖ ^ 2)) := by
        have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) := by
          have hc :=
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          have hfn : ((fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) ∘ fun a : ℕ ↦ a + 1) =
              fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2) := by
            ext n; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
          rwa [hfn] at hc
        have h0' : Filter.Tendsto (fun n : ℕ ↦ ‖T‖ / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) := by
          have hfn : (fun n : ℕ ↦ ‖T‖ * ((1 : ℝ) / ((n : ℝ) + 2))) =
              fun n : ℕ ↦ ‖T‖ / ((n : ℝ) + 2) := by
            ext n; ring
          rw [← hfn, ← mul_zero ‖T‖]
          exact Filter.Tendsto.const_mul ‖T‖ h0
        have hsub : Filter.Tendsto (fun n : ℕ ↦ ‖T‖ - ‖T‖ / ((n : ℝ) + 2))
            Filter.atTop (𝓝 ‖T‖) := by
          simpa using tendsto_const_nhds.sub h0'
        exact hsub.pow 2
      have hlim_lo_U : Filter.Tendsto (fun n : ℕ ↦ (‖T‖ - ‖T‖ / ((n : ℝ) + 2)) ^ 2)
          (InnerProductSpace.bqUltrafilter : Filter ℕ) (𝓝 (‖T‖ ^ 2)) :=
        hlim_lo.mono_left (Ultrafilter.of_le Filter.atTop)
      have hlim_hi_U : Filter.Tendsto (fun _ : ℕ ↦ ‖T‖ ^ 2)
          (InnerProductSpace.bqUltrafilter : Filter ℕ) (𝓝 (‖T‖ ^ 2)) := tendsto_const_nhds
      have ht := InnerProductSpace.tendsto_norm_sq_preBQ 𝕜 H (preBQApply T xSeq)
      have hge : ‖T‖ ^ 2 ≤ ‖πT ξ‖ ^ 2 := by
        have hπTξ_eq : πT ξ = InnerProductSpace.mkBQ 𝕜 H (preBQApply T xSeq) :=
          berberianQuigleyMap_mkBQ T xSeq
        rw [hπTξ_eq]
        refine tendsto_le_of_eventuallyLE hlim_lo_U ht (Filter.Eventually.of_forall fun n ↦ ?_)
        have hlo_nn : 0 ≤ ‖T‖ - ‖T‖ / ((n : ℝ) + 2) := by
          have : ‖T‖ / ((n : ℝ) + 2) ≤ ‖T‖ / 2 :=
            div_le_div_of_nonneg_left hT_pos.le (by norm_num) (by linarith)
          linarith
        have hTn : ‖T‖ - ‖T‖ / ((n : ℝ) + 2) ≤ ‖(preBQApply T xSeq).toBCF n‖ := by
          dsimp only [preBQApply, xSeq, InnerProductSpace.PreBerberianQuigley.toBCF,
            InnerProductSpace.PreBerberianQuigley.ofBCF]
          rw [BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
          exact hseq_T n
        nlinarith
      have hle : ‖πT ξ‖ ^ 2 ≤ ‖T‖ ^ 2 := by
        have hπTξ_eq : πT ξ = InnerProductSpace.mkBQ 𝕜 H (preBQApply T xSeq) :=
          berberianQuigleyMap_mkBQ T xSeq
        rw [hπTξ_eq]
        refine tendsto_le_of_eventuallyLE ht hlim_hi_U (Filter.Eventually.of_forall fun n ↦ ?_)
        have hTn : ‖(preBQApply T xSeq).toBCF n‖ ≤ ‖T‖ := by
          dsimp only [preBQApply, xSeq, InnerProductSpace.PreBerberianQuigley.toBCF,
            InnerProductSpace.PreBerberianQuigley.ofBCF]
          rw [BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
          calc ‖T (seq n)‖ ≤ ‖T‖ * ‖seq n‖ := T.le_opNorm _
            _ = ‖T‖ := by rw [hseq_norm n, mul_one]
        nlinarith [norm_nonneg ((preBQApply T xSeq).toBCF n)]
      have hsq : ‖πT ξ‖ ^ 2 = ‖T‖ ^ 2 := le_antisymm hle hge
      exact (sq_eq_sq₀ (norm_nonneg _) hT_pos.le).mp hsq
    refine ⟨ξ, hξ_norm, ?_⟩
    let v : BerberianQuigleySpace 𝕜 H :=
      (πT.adjoint * πT) ξ - ((‖T‖ ^ 2 : ℝ) : 𝕜) • ξ
    have hv_sq : ‖v‖ ^ 2 ≤ 0 := by
      dsimp only [v]
      rw [@norm_sub_sq 𝕜 _ _ _ _]
      have ht1 : ‖(πT.adjoint * πT) ξ‖ ^ 2 ≤ ‖T‖ ^ 4 := by
        have h1 : ‖(πT.adjoint * πT) ξ‖ ≤ ‖T‖ ^ 2 := by
          calc ‖(πT.adjoint * πT) ξ‖ = ‖πT.adjoint (πT ξ)‖ := rfl
            _ ≤ ‖πT.adjoint‖ * ‖πT ξ‖ := πT.adjoint.le_opNorm _
            _ = ‖T‖ ^ 2 := by rw [hπT_adj_norm, hπTξ_norm, sq]
        nlinarith [norm_nonneg ((πT.adjoint * πT) ξ)]
      have ht2 : RCLike.re ⟪(πT.adjoint * πT) ξ, ((‖T‖ ^ 2 : ℝ) : 𝕜) • ξ⟫_𝕜 = ‖T‖ ^ 4 := by
        have hcomp : (πT.adjoint * πT) ξ = πT.adjoint (πT ξ) := rfl
        rw [hcomp, inner_smul_right, adjoint_inner_left,
          inner_self_eq_norm_sq_to_K, hπTξ_norm]
        have hcast : ((‖T‖ ^ 2 : ℝ) : 𝕜) * (‖T‖ : 𝕜) ^ 2 = ((‖T‖ ^ 4 : ℝ) : 𝕜) := by
          push_cast; ring
        rw [hcast, RCLike.ofReal_re]
      have ht3 : ‖((‖T‖ ^ 2 : ℝ) : 𝕜) • ξ‖ ^ 2 = ‖T‖ ^ 4 := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (by positivity), hξ_norm, mul_one]
        ring
      linarith
    exact sub_eq_zero.mp (norm_le_zero_iff.mp
      (sq_eq_zero_iff.mp (le_antisymm hv_sq (sq_nonneg _))).le)

end Representation

end ContinuousLinearMap
