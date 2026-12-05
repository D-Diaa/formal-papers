/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Normed.AbsoluteSum.AbsoluteNorm
public import PaperLib.Analysis.Normed.AbsoluteSum.Defs
public import PaperLib.Analysis.Normed.AbsoluteSum.UnitBallGeometry

/-!
# Absolute Sums of Normed Spaces, Duality, and Numerical Radius Extensions

This module formalizes the absolute sum $W \oplus_a Z$ of two normed spaces $W$ and $Z$ with
respect to an absolute norm $|\cdot|_a$ on $\mathbb{R}^2$, its Banach space structure and
factorwise completeness characterization, canonical embeddings and projections, the canonical
isometric duality isomorphism $(W \oplus_a Z)^* \cong W^* \oplus_{a^*} Z^*$, coordinate alignment
for dual pairings on unit spheres, and norm and numerical radius preservation for zero-extensions
$\widetilde{T}(w, z) = (Tw, 0)$.

## Main declarations

* `PaperLib.BishopPhelpsBollobas.AbsoluteSum`: the direct sum $W \oplus_a Z$ equipped with the norm
  $\|(w, z)\|_a = |(\|w\|, \|z\|)|_a$, together with its `NormedAddCommGroup`, `NormedSpace`,
  `CompleteSpace` instance, and factor completeness characterizations (`completeSpace_left`,
  `completeSpace_right`, `completeSpace_iff`).
* `PaperLib.BishopPhelpsBollobas.AbsoluteSum.max_norm_le`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteSum.norm_le_add`:
  the fundamental norm bounds $\max\{\|w\|, \|z\|\} \le \|(w, z)\|_a \le \|w\| + \|z\|$.
* `PaperLib.BishopPhelpsBollobas.AbsoluteSum.inlₗᵢ`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteSum.inlL`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteSum.inrₗᵢ`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteSum.inrL`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteSum.fstL`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteSum.sndL`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteSum.congrLinearIsometryEquiv`: canonical isometric
  embeddings, norm-one projections, and functorial linear isometric equivalences.
* `PaperLib.BishopPhelpsBollobas.AbsoluteSum.dualEquiv`: the canonical linear isometric equivalence
  $W^* \oplus_{a^*} Z^* \simeq_{\mathrm{li}} (W \oplus_a Z)^*$.
* `PaperLib.BishopPhelpsBollobas.AbsoluteSum.fst_apply_eq_mul_norm_of_mem_sphere`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteSum.snd_apply_eq_mul_norm_of_mem_sphere`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteSum.fst_apply_eq_mul_norm_of_dual_apply_eq`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteSum.snd_apply_eq_mul_norm_of_dual_apply_eq`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteSum.norm_mul_add_norm_mul_eq_one_of_mem_sphere`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteSum.norm_fst_eq_one_of_mem_normingStates_mk_zero`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteSum.fst_mem_normingStates_of_mem_normingStates_mk_zero`,
  `AbsoluteSum.dual_apply_one_norm_snd_eq_one_of_mem_normingStates_mk_zero`:
  coordinate alignment for dual pairings on unit spheres and norming states of $(w_0, 0)$.
* `PaperLib.BishopPhelpsBollobas.AbsoluteSum.extL`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteSum.norm_extL`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteSum.numericalRadius_extL`: zero-extension
  $\widetilde{T}(w, z) = (Tw, 0)$ preserving both the operator norm and the numerical radius.
-/

public section

namespace PaperLib.BishopPhelpsBollobas

section AbsoluteSumBasic

/-- The absolute sum $W \oplus_a Z$ of two types $W$ and $Z$ with respect to an absolute norm
$|\cdot|_a$ on $\mathbb{R}^2$. When $W$ and $Z$ are normed spaces, `AbsoluteSum a W Z` carries
the norm $\|(w, z)\|_a = |(\|w\|, \|z\|)|_a$. -/
structure AbsoluteSum (a : AbsoluteNorm) (W Z : Type*) where
  /-- Construct an element of `AbsoluteSum a W Z` from a pair in `W × Z`. -/
  ofProd ::
  /-- The underlying pair in `W × Z`. -/
  ofSum : W × Z

namespace AbsoluteSum

variable {a : AbsoluteNorm} {W Z : Type*}

/-- Wrap a pair in `W × Z` into `AbsoluteSum a W Z`. -/
@[expose] def toSum (a : AbsoluteNorm) (p : W × Z) : AbsoluteSum a W Z := ⟨p⟩

/-- Construct an element `(w, z)` of `AbsoluteSum a W Z`. -/
@[expose] def mk (a : AbsoluteNorm) (w : W) (z : Z) : AbsoluteSum a W Z := ⟨(w, z)⟩

/-- First coordinate of an element of `AbsoluteSum a W Z`. -/
@[expose] def fst (p : AbsoluteSum a W Z) : W := p.ofSum.1

/-- Second coordinate of an element of `AbsoluteSum a W Z`. -/
@[expose] def snd (p : AbsoluteSum a W Z) : Z := p.ofSum.2

/-- Extensionality for `AbsoluteSum a W Z` in terms of its two coordinates. -/
@[ext]
lemma ext {p q : AbsoluteSum a W Z} (h₁ : p.fst = q.fst) (h₂ : p.snd = q.snd) : p = q := by
  rcases p with ⟨⟨w₁, z₁⟩⟩
  rcases q with ⟨⟨w₂, z₂⟩⟩
  change w₁ = w₂ at h₁
  change z₁ = z₂ at h₂
  subst h₁ h₂
  rfl

@[simp] lemma toSum_ofSum (p : AbsoluteSum a W Z) : toSum a p.ofSum = p := rfl

@[simp] lemma ofSum_toSum (p : W × Z) : (toSum a p).ofSum = p := rfl

@[simp] lemma mk_fst_snd (p : AbsoluteSum a W Z) : mk a p.fst p.snd = p := rfl

@[simp] lemma toSum_fst (p : W × Z) : (toSum a p).fst = p.1 := rfl

@[simp] lemma toSum_snd (p : W × Z) : (toSum a p).snd = p.2 := rfl

@[simp] lemma mk_fst (w : W) (z : Z) : (mk a w z).fst = w := rfl

@[simp] lemma mk_snd (w : W) (z : Z) : (mk a w z).snd = z := rfl

@[simp] lemma toSum_pair (w : W) (z : Z) : toSum a (w, z) = mk a w z := rfl

@[simp] lemma ofSum_mk (w : W) (z : Z) : (mk a w z).ofSum = (w, z) := rfl

/-- Canonical equivalence between `AbsoluteSum a W Z` and `W × Z`. -/
@[expose, simps]
def equivProd (a : AbsoluteNorm) (W Z : Type*) : AbsoluteSum a W Z ≃ W × Z where
  toFun := ofSum
  invFun := toSum a
  left_inv _ := rfl
  right_inv _ := rfl

end AbsoluteSum

end AbsoluteSumBasic

section AlgebraicInstances

namespace AbsoluteSum

variable {a : AbsoluteNorm} {W Z M R S : Type*}

/-- Coordinatewise scalar multiplication on `AbsoluteSum a W Z`. -/
instance instSMul [SMul M W] [SMul M Z] : SMul M (AbsoluteSum a W Z) :=
  (equivProd a W Z).smul M

@[simp] lemma smul_fst [SMul M W] [SMul M Z] (c : M) (p : AbsoluteSum a W Z) :
    (c • p).fst = c • p.fst := rfl

@[simp] lemma smul_snd [SMul M W] [SMul M Z] (c : M) (p : AbsoluteSum a W Z) :
    (c • p).snd = c • p.snd := rfl

@[simp] lemma smul_mk [SMul M W] [SMul M Z] (c : M) (w : W) (z : Z) :
    c • mk a w z = mk a (c • w) (c • z) := rfl

/-- Scalar tower instance on `AbsoluteSum a W Z`. -/
instance instIsScalarTower [SMul R S] [SMul R W] [SMul R Z] [SMul S W] [SMul S Z]
    [IsScalarTower R S W] [IsScalarTower R S Z] :
    IsScalarTower R S (AbsoluteSum a W Z) where
  smul_assoc r s p := by ext <;> exact smul_assoc r s _

/-- Commuting scalar actions on `AbsoluteSum a W Z`. -/
instance instSMulCommClass [SMul R W] [SMul R Z] [SMul S W] [SMul S Z]
    [SMulCommClass R S W] [SMulCommClass R S Z] :
    SMulCommClass R S (AbsoluteSum a W Z) where
  smul_comm r s p := by ext <;> exact smul_comm r s _

/-- `AbsoluteSum a W Z` is a subsingleton when both factors are subsingletons. -/
instance instSubsingleton [Subsingleton W] [Subsingleton Z] :
    Subsingleton (AbsoluteSum a W Z) :=
  (equivProd a W Z).subsingleton

/-- `AbsoluteSum a W Z` is nontrivial whenever the first factor `W` is nontrivial and `Z` has
a zero element. -/
instance instNontrivialLeft [Nontrivial W] [Zero Z] : Nontrivial (AbsoluteSum a W Z) := by
  obtain ⟨w₁, w₂, hw⟩ := exists_pair_ne W
  exact ⟨⟨mk a w₁ 0, mk a w₂ 0, fun h ↦ hw (congrArg fst h)⟩⟩

/-- `AbsoluteSum a W Z` is nontrivial whenever the second factor `Z` is nontrivial and `W` has
a zero element. -/
instance instNontrivialRight [Zero W] [Nontrivial Z] : Nontrivial (AbsoluteSum a W Z) := by
  obtain ⟨z₁, z₂, hz⟩ := exists_pair_ne Z
  exact ⟨⟨mk a 0 z₁, mk a 0 z₂, fun h ↦ hz (congrArg snd h)⟩⟩

variable [AddCommGroup W] [AddCommGroup Z]

/-- Coordinatewise additive commutative group structure on `AbsoluteSum a W Z`. -/
instance instAddCommGroup : AddCommGroup (AbsoluteSum a W Z) :=
  (equivProd a W Z).addCommGroup

@[simp] lemma zero_fst : (0 : AbsoluteSum a W Z).fst = 0 := rfl

@[simp] lemma zero_snd : (0 : AbsoluteSum a W Z).snd = 0 := rfl

@[simp] lemma add_fst (p q : AbsoluteSum a W Z) : (p + q).fst = p.fst + q.fst := rfl

@[simp] lemma add_snd (p q : AbsoluteSum a W Z) : (p + q).snd = p.snd + q.snd := rfl

@[simp] lemma neg_fst (p : AbsoluteSum a W Z) : (-p).fst = -p.fst := rfl

@[simp] lemma neg_snd (p : AbsoluteSum a W Z) : (-p).snd = -p.snd := rfl

@[simp] lemma sub_fst (p q : AbsoluteSum a W Z) : (p - q).fst = p.fst - q.fst := rfl

@[simp] lemma sub_snd (p q : AbsoluteSum a W Z) : (p - q).snd = p.snd - q.snd := rfl

@[simp] lemma mk_zero_zero : mk a (0 : W) (0 : Z) = 0 := rfl

@[simp] lemma mk_add_mk (w₁ w₂ : W) (z₁ z₂ : Z) :
    mk a w₁ z₁ + mk a w₂ z₂ = mk a (w₁ + w₂) (z₁ + z₂) := rfl

@[simp] lemma mk_neg (w : W) (z : Z) : -mk a w z = mk a (-w) (-z) := rfl

@[simp] lemma mk_sub_mk (w₁ w₂ : W) (z₁ z₂ : Z) :
    mk a w₁ z₁ - mk a w₂ z₂ = mk a (w₁ - w₂) (z₁ - z₂) := rfl

/-- Summing `(w, 0)` and `(0, z)` reconstructs `(w, z)` in `AbsoluteSum a W Z`. -/
lemma mk_zero_add_zero_mk (w : W) (z : Z) :
    mk a w (0 : Z) + mk a (0 : W) z = mk a w z := by
  ext <;> simp

/-- Decomposition of `mk a w z` as `mk a w 0 + mk a 0 z`. -/
lemma mk_eq_add (w : W) (z : Z) : mk a w z = mk a w 0 + mk a 0 z :=
  (mk_zero_add_zero_mk w z).symm

variable (a W Z) in
/-- Additive equivalence between `AbsoluteSum a W Z` and `W × Z`. -/
@[expose] def addEquivProd : AbsoluteSum a W Z ≃+ W × Z where
  toEquiv := equivProd a W Z
  map_add' _ _ := rfl

/-- Coordinatewise `R`-module structure on `AbsoluteSum a W Z`. -/
instance instModule [Semiring R] [Module R W] [Module R Z] : Module R (AbsoluteSum a W Z) where
  one_smul p := by ext <;> exact one_smul R _
  mul_smul r s p := by ext <;> exact mul_smul r s _
  smul_zero r := by ext <;> exact smul_zero r
  smul_add r p q := by ext <;> exact smul_add r _ _
  add_smul r s p := by ext <;> exact add_smul r s _
  zero_smul p := by ext <;> exact zero_smul R _

variable (a R W Z) in
/-- Linear equivalence between `AbsoluteSum a W Z` and `W × Z`. -/
@[expose] def linearEquivProd [Semiring R] [Module R W] [Module R Z] :
    AbsoluteSum a W Z ≃ₗ[R] W × Z where
  toAddEquiv := addEquivProd a W Z
  map_smul' _ _ := rfl

end AbsoluteSum

end AlgebraicInstances

section NormedStructure

namespace AbsoluteSum

variable {a : AbsoluteNorm} {W Z : Type*} [NormedAddCommGroup W] [NormedAddCommGroup Z]

/-- The norm on `AbsoluteSum a W Z`, defined by $\|(w, z)\|_a = |(\|w\|, \|z\|)|_a$. -/
noncomputable instance instNorm : Norm (AbsoluteSum a W Z) where
  norm p := a (‖p.fst‖, ‖p.snd‖)

/-- Explicit formula for the norm on `AbsoluteSum a W Z`. -/
lemma norm_def (p : AbsoluteSum a W Z) : ‖p‖ = a (‖p.fst‖, ‖p.snd‖) := rfl

@[simp] lemma norm_mk (w : W) (z : Z) : ‖mk a w z‖ = a (‖w‖, ‖z‖) := rfl

@[simp] lemma norm_toSum (p : W × Z) : ‖toSum a p‖ = a (‖p.1‖, ‖p.2‖) := rfl

/-- Norm of an element supported in the first summand: $\|(w, 0)\|_a = \|w\|$. -/
lemma norm_mk_zero (w : W) : ‖mk a w (0 : Z)‖ = ‖w‖ := by
  simp

/-- Norm of an element supported in the second summand: $\|(0, z)\|_a = \|z\|$. -/
lemma norm_zero_mk (z : Z) : ‖mk a (0 : W) z‖ = ‖z‖ := by
  simp

/-- `NormedAddCommGroup` structure on `AbsoluteSum a W Z` induced by
$\|(w, z)\|_a = |(\|w\|, \|z\|)|_a$. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (AbsoluteSum a W Z) :=
  { AddGroupNorm.toNormedAddCommGroup
      { toFun := norm
        map_zero' := by simp [norm_def]
        neg' := fun p ↦ by simp [norm_def]
        add_le' := fun p q ↦ by
          rw [norm_def, norm_def, norm_def, add_fst, add_snd]
          exact (a.mono_nonneg (norm_nonneg _) (norm_add_le p.fst q.fst)
            (norm_nonneg _) (norm_add_le p.snd q.snd)).trans
            (a.map_add_mk_le ‖p.fst‖ ‖p.snd‖ ‖q.fst‖ ‖q.snd‖)
        eq_zero_of_map_eq_zero' := fun p hp ↦ by
          rw [norm_def, a.map_eq_zero_iff, Prod.mk_eq_zero, norm_eq_zero, norm_eq_zero] at hp
          exact AbsoluteSum.ext hp.1 hp.2 } with
    toAddCommGroup := instAddCommGroup
    toNorm := instNorm }

/-- Distance formula on `AbsoluteSum a W Z` in terms of `a`. -/
lemma dist_eq (p q : AbsoluteSum a W Z) : dist p q = a (‖p.fst - q.fst‖, ‖p.snd - q.snd‖) :=
  dist_eq_norm p q

/-- The norm of the first coordinate is bounded above by the absolute sum norm:
$\|w\| \le \|(w, z)\|_a$. -/
lemma norm_fst_le (p : AbsoluteSum a W Z) : ‖p.fst‖ ≤ ‖p‖ := by
  rw [norm_def]
  simpa using a.abs_fst_le ‖p.fst‖ ‖p.snd‖

/-- The norm of the second coordinate is bounded above by the absolute sum norm:
$\|z\| \le \|(w, z)\|_a$. -/
lemma norm_snd_le (p : AbsoluteSum a W Z) : ‖p.snd‖ ≤ ‖p‖ := by
  rw [norm_def]
  simpa using a.abs_snd_le ‖p.fst‖ ‖p.snd‖

/-- Lower bound for any absolute sum norm: $\max\{\|w\|, \|z\|\} \le \|(w, z)\|_a$. -/
theorem max_norm_le (p : AbsoluteSum a W Z) : max ‖p.fst‖ ‖p.snd‖ ≤ ‖p‖ :=
  max_le (norm_fst_le p) (norm_snd_le p)

/-- Upper bound for any absolute sum norm: $\|(w, z)\|_a \le \|w\| + \|z\|$. -/
theorem norm_le_add (p : AbsoluteSum a W Z) : ‖p‖ ≤ ‖p.fst‖ + ‖p.snd‖ := by
  rw [norm_def]
  simpa using a.le_add ‖p.fst‖ ‖p.snd‖

private lemma dist_ofSum_le (p q : AbsoluteSum a W Z) : dist p.ofSum q.ofSum ≤ dist p q := by
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  exact max_norm_le (p - q)

private lemma dist_toSum_le (x y : W × Z) : dist (toSum a x) (toSum a y) ≤ 2 * dist x y := by
  rw [dist_eq_norm, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
  have h1 : ‖x.1 - y.1‖ ≤ max ‖x.1 - y.1‖ ‖x.2 - y.2‖ := le_max_left _ _
  have h2 : ‖x.2 - y.2‖ ≤ max ‖x.1 - y.1‖ ‖x.2 - y.2‖ := le_max_right _ _
  have h3 := norm_le_add (toSum a x - toSum a y)
  simp only [sub_fst, toSum_fst, sub_snd, toSum_snd] at h3
  linarith

variable (a W Z) in
/-- Uniform equivalence between `AbsoluteSum a W Z` and `W × Z`. -/
@[expose] def uniformEquivProd : AbsoluteSum a W Z ≃ᵤ W × Z where
  toEquiv := equivProd a W Z
  uniformContinuous_toFun := by
    rw [Metric.uniformContinuous_iff]
    exact fun ε hε ↦ ⟨ε, hε, fun {p q} hpq ↦ (dist_ofSum_le p q).trans_lt hpq⟩
  uniformContinuous_invFun := by
    rw [Metric.uniformContinuous_iff]
    exact fun ε hε ↦ ⟨ε / 2, half_pos hε, fun {x y} hxy ↦
      (dist_toSum_le x y).trans_lt (by linarith)⟩

/-- `AbsoluteSum a W Z` is complete whenever both factors `W` and `Z` are complete. -/
instance instCompleteSpace [CompleteSpace W] [CompleteSpace Z] :
    CompleteSpace (AbsoluteSum a W Z) :=
  (uniformEquivProd a W Z).completeSpace_iff.mpr inferInstance

/-- The first factor `W` is complete whenever `AbsoluteSum a W Z` is complete. -/
lemma completeSpace_left [CompleteSpace (AbsoluteSum a W Z)] : CompleteSpace W :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    have hcu : CauchySeq (fun n ↦ mk a (u n) (0 : Z)) := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hu ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm, mk_sub_mk, sub_self, norm_mk_zero, ← dist_eq_norm]
      exact hN m hm n hn
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcu
    refine ⟨l.fst, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hl ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle : dist (u n) l.fst ≤ dist (mk a (u n) (0 : Z)) l := by
      rw [dist_eq_norm, dist_eq_norm, ← mk_fst (W := W) (Z := Z) (a := a) (u n) 0, ← sub_fst]
      exact norm_fst_le (mk a (u n) 0 - l)
    exact hle.trans_lt (hN n hn)

/-- The second factor `Z` is complete whenever `AbsoluteSum a W Z` is complete. -/
lemma completeSpace_right [CompleteSpace (AbsoluteSum a W Z)] : CompleteSpace Z :=
  Metric.complete_of_cauchySeq_tendsto fun v hv ↦ by
    have hcv : CauchySeq (fun n ↦ mk a (0 : W) (v n)) := by
      rw [Metric.cauchySeq_iff] at hv ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hv ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm, mk_sub_mk, sub_self, norm_zero_mk, ← dist_eq_norm]
      exact hN m hm n hn
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcv
    refine ⟨l.snd, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hl ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle : dist (v n) l.snd ≤ dist (mk a (0 : W) (v n)) l := by
      rw [dist_eq_norm, dist_eq_norm, ← mk_snd (W := W) (Z := Z) (a := a) 0 (v n), ← sub_snd]
      exact norm_snd_le (mk a 0 (v n) - l)
    exact hle.trans_lt (hN n hn)

variable (a W Z) in
/-- `AbsoluteSum a W Z` is complete if and only if both `W` and `Z` are complete. -/
lemma completeSpace_iff :
    CompleteSpace (AbsoluteSum a W Z) ↔ CompleteSpace W ∧ CompleteSpace Z :=
  ⟨fun h ↦ ⟨@completeSpace_left a W Z _ _ h, @completeSpace_right a W Z _ _ h⟩,
    fun ⟨_, _⟩ ↦ instCompleteSpace⟩

/-- `NormedSpace 𝕜` structure on `AbsoluteSum a W Z` over any `NormedField 𝕜`. -/
instance instNormedSpace {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 W] [NormedSpace 𝕜 Z] :
    NormedSpace 𝕜 (AbsoluteSum a W Z) where
  toModule := instModule
  norm_smul_le c p := by
    rw [norm_def, norm_def, smul_fst, smul_snd, norm_smul, norm_smul,
      a.map_smul_mk, abs_of_nonneg (norm_nonneg c)]

end AbsoluteSum

end NormedStructure

section EmbeddingsAndProjections

namespace AbsoluteSum

variable (a : AbsoluteNorm) (𝕜 W Z : Type*) [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- Canonical linear isometric embedding $w \mapsto (w, 0)$ of $W$ into $W \oplus_a Z$. -/
@[expose] noncomputable def inlₗᵢ : W →ₗᵢ[𝕜] AbsoluteSum a W Z where
  toLinearMap :=
    { toFun := fun w ↦ mk a w 0
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  norm_map' := norm_mk_zero

/-- Canonical continuous linear embedding $w \mapsto (w, 0)$ of $W$ into $W \oplus_a Z$. -/
@[expose] noncomputable def inlL : W →L[𝕜] AbsoluteSum a W Z :=
  (inlₗᵢ a 𝕜 W Z).toContinuousLinearMap

/-- Canonical linear isometric embedding $z \mapsto (0, z)$ of $Z$ into $W \oplus_a Z$. -/
@[expose] noncomputable def inrₗᵢ : Z →ₗᵢ[𝕜] AbsoluteSum a W Z where
  toLinearMap :=
    { toFun := fun z ↦ mk a 0 z
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  norm_map' := norm_zero_mk

/-- Canonical continuous linear embedding $z \mapsto (0, z)$ of $Z$ into $W \oplus_a Z$. -/
@[expose] noncomputable def inrL : Z →L[𝕜] AbsoluteSum a W Z :=
  (inrₗᵢ a 𝕜 W Z).toContinuousLinearMap

/-- Canonical continuous linear projection $(w, z) \mapsto w$ from $W \oplus_a Z$ onto $W$. -/
@[expose] noncomputable def fstL : AbsoluteSum a W Z →L[𝕜] W :=
  LinearMap.mkContinuous
    { toFun := fst
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun p ↦ by rw [one_mul]; exact norm_fst_le p)

/-- Canonical continuous linear projection $(w, z) \mapsto z$ from $W \oplus_a Z$ onto $Z$. -/
@[expose] noncomputable def sndL : AbsoluteSum a W Z →L[𝕜] Z :=
  LinearMap.mkContinuous
    { toFun := snd
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun p ↦ by rw [one_mul]; exact norm_snd_le p)

variable {a 𝕜 W Z}

@[simp] lemma inlₗᵢ_apply (w : W) : inlₗᵢ a 𝕜 W Z w = mk a w 0 := rfl

@[simp] lemma inlL_apply (w : W) : inlL a 𝕜 W Z w = mk a w 0 := rfl

@[simp] lemma inrₗᵢ_apply (z : Z) : inrₗᵢ a 𝕜 W Z z = mk a 0 z := rfl

@[simp] lemma inrL_apply (z : Z) : inrL a 𝕜 W Z z = mk a 0 z := rfl

@[simp] lemma fstL_apply (p : AbsoluteSum a W Z) : fstL a 𝕜 W Z p = p.fst := rfl

@[simp] lemma sndL_apply (p : AbsoluteSum a W Z) : sndL a 𝕜 W Z p = p.snd := rfl

lemma norm_inlL_apply (w : W) : ‖inlL a 𝕜 W Z w‖ = ‖w‖ := norm_mk_zero w

lemma norm_inrL_apply (z : Z) : ‖inrL a 𝕜 W Z z‖ = ‖z‖ := norm_zero_mk z

@[simp] lemma fstL_comp_inlL :
    (fstL a 𝕜 W Z).comp (inlL a 𝕜 W Z) = ContinuousLinearMap.id 𝕜 W := by
  ext w; simp

@[simp] lemma fstL_comp_inrL : (fstL a 𝕜 W Z).comp (inrL a 𝕜 W Z) = 0 := by
  ext z; simp

@[simp] lemma sndL_comp_inlL : (sndL a 𝕜 W Z).comp (inlL a 𝕜 W Z) = 0 := by
  ext w; simp

@[simp] lemma sndL_comp_inrL :
    (sndL a 𝕜 W Z).comp (inrL a 𝕜 W Z) = ContinuousLinearMap.id 𝕜 Z := by
  ext z; simp

/-- Decomposition of the identity on `AbsoluteSum a W Z` via its coordinate projections. -/
lemma inlL_comp_fstL_add_inrL_comp_sndL :
    (inlL a 𝕜 W Z).comp (fstL a 𝕜 W Z) + (inrL a 𝕜 W Z).comp (sndL a 𝕜 W Z) =
      ContinuousLinearMap.id 𝕜 (AbsoluteSum a W Z) := by
  ext p <;> simp

/-- The operator norm of `fstL` is at most `1`. -/
lemma norm_fstL_le : ‖fstL a 𝕜 W Z‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The operator norm of `sndL` is at most `1`. -/
lemma norm_sndL_le : ‖sndL a 𝕜 W Z‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

@[simp]
lemma norm_comp_fstL {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T₀ : W →L[𝕜] Y) :
    ‖T₀.comp (fstL a 𝕜 W Z)‖ = ‖T₀‖ :=
  le_antisymm
    ((ContinuousLinearMap.opNorm_comp_le T₀ (fstL a 𝕜 W Z)).trans
      (mul_le_of_le_one_right (norm_nonneg T₀) norm_fstL_le))
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ by
      simpa using (T₀.comp (fstL a 𝕜 W Z)).le_opNorm (inlL a 𝕜 W Z w))

@[simp]
lemma norm_comp_sndL {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T₀ : Z →L[𝕜] Y) :
    ‖T₀.comp (sndL a 𝕜 W Z)‖ = ‖T₀‖ :=
  le_antisymm
    ((ContinuousLinearMap.opNorm_comp_le T₀ (sndL a 𝕜 W Z)).trans
      (mul_le_of_le_one_right (norm_nonneg T₀) norm_sndL_le))
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ by
      simpa using (T₀.comp (sndL a 𝕜 W Z)).le_opNorm (inrL a 𝕜 W Z z))

@[simp]
lemma norm_inlL_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] (T₀ : X →L[𝕜] W) :
    ‖(inlL a 𝕜 W Z).comp T₀‖ = ‖T₀‖ :=
  (inlₗᵢ a 𝕜 W Z).norm_toContinuousLinearMap_comp

@[simp]
lemma norm_inrL_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] (T₀ : X →L[𝕜] Z) :
    ‖(inrL a 𝕜 W Z).comp T₀‖ = ‖T₀‖ :=
  (inrₗᵢ a 𝕜 W Z).norm_toContinuousLinearMap_comp

/-- Precomposing a compact operator `T₀ : W →L[𝕜] Y` with `fstL` yields a compact operator. -/
lemma isCompactOperator_comp_fstL {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {T₀ : W →L[𝕜] Y} (hT₀ : IsCompactOperator T₀) :
    IsCompactOperator (T₀.comp (fstL a 𝕜 W Z)) :=
  hT₀.comp_clm (fstL a 𝕜 W Z)

/-- Precomposing a compact operator `T₀ : Z →L[𝕜] Y` with `sndL` yields a compact operator. -/
lemma isCompactOperator_comp_sndL {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {T₀ : Z →L[𝕜] Y} (hT₀ : IsCompactOperator T₀) :
    IsCompactOperator (T₀.comp (sndL a 𝕜 W Z)) :=
  hT₀.comp_clm (sndL a 𝕜 W Z)

/-- Postcomposing a compact operator `T₀ : X →L[𝕜] W` with `inlL` yields a compact operator. -/
lemma isCompactOperator_inlL_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {T₀ : X →L[𝕜] W} (hT₀ : IsCompactOperator T₀) :
    IsCompactOperator ((inlL a 𝕜 W Z).comp T₀) :=
  hT₀.clm_comp (inlL a 𝕜 W Z)

/-- Postcomposing a compact operator `T₀ : X →L[𝕜] Z` with `inrL` yields a compact operator. -/
lemma isCompactOperator_inrL_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {T₀ : X →L[𝕜] Z} (hT₀ : IsCompactOperator T₀) :
    IsCompactOperator ((inrL a 𝕜 W Z).comp T₀) :=
  hT₀.clm_comp (inrL a 𝕜 W Z)

/-- Linear isometric equivalences `eW : W ≃ₗᵢ[𝕜] W'` and `eZ : Z ≃ₗᵢ[𝕜] Z'` induce a canonical
coordinatewise linear isometric equivalence `AbsoluteSum a W Z ≃ₗᵢ[𝕜] AbsoluteSum a W' Z'`. -/
@[expose] noncomputable def congrLinearIsometryEquiv (a : AbsoluteNorm)
    {W' Z' : Type*} [NormedAddCommGroup W'] [NormedSpace 𝕜 W']
    [NormedAddCommGroup Z'] [NormedSpace 𝕜 Z']
    (eW : W ≃ₗᵢ[𝕜] W') (eZ : Z ≃ₗᵢ[𝕜] Z') :
    AbsoluteSum a W Z ≃ₗᵢ[𝕜] AbsoluteSum a W' Z' where
  toLinearEquiv :=
    { toFun := fun p ↦ mk a (eW p.fst) (eZ p.snd)
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp
      invFun := fun p ↦ mk a (eW.symm p.fst) (eZ.symm p.snd)
      left_inv := fun _ ↦ by ext <;> simp
      right_inv := fun _ ↦ by ext <;> simp }
  norm_map' _ := by simp [norm_def]

@[simp]
lemma congrLinearIsometryEquiv_apply {W' Z' : Type*}
    [NormedAddCommGroup W'] [NormedSpace 𝕜 W'] [NormedAddCommGroup Z'] [NormedSpace 𝕜 Z']
    (eW : W ≃ₗᵢ[𝕜] W') (eZ : Z ≃ₗᵢ[𝕜] Z') (p : AbsoluteSum a W Z) :
    congrLinearIsometryEquiv a eW eZ p = mk a (eW p.fst) (eZ p.snd) := rfl

@[simp]
lemma congrLinearIsometryEquiv_symm_apply {W' Z' : Type*}
    [NormedAddCommGroup W'] [NormedSpace 𝕜 W'] [NormedAddCommGroup Z'] [NormedSpace 𝕜 Z']
    (eW : W ≃ₗᵢ[𝕜] W') (eZ : Z ≃ₗᵢ[𝕜] Z') (p : AbsoluteSum a W' Z') :
    (congrLinearIsometryEquiv a eW eZ).symm p = mk a (eW.symm p.fst) (eZ.symm p.snd) := rfl

variable (a 𝕜 W Z) in
/-- Zero-extension $\widetilde{T}(w, z) = (Tw, 0)$ of an operator $T : W \to W$ to
$W \oplus_a Z$. -/
@[expose] noncomputable def extL (T : W →L[𝕜] W) :
    AbsoluteSum a W Z →L[𝕜] AbsoluteSum a W Z :=
  (inlL a 𝕜 W Z).comp (T.comp (fstL a 𝕜 W Z))

@[simp]
lemma extL_apply (T : W →L[𝕜] W) (p : AbsoluteSum a W Z) :
    extL a 𝕜 W Z T p = mk a (T p.fst) 0 := rfl

/-- The zero-extension $\widetilde{T}(w, z) = (Tw, 0)$ preserves the operator norm:
$\|\widetilde{T}\| = \|T\|$. -/
@[simp]
theorem norm_extL (T : W →L[𝕜] W) : ‖extL a 𝕜 W Z T‖ = ‖T‖ := by
  rw [extL, norm_inlL_comp, norm_comp_fstL]

/-- If `T : W →L[𝕜] W` is a compact operator, then `extL a 𝕜 W Z T` is also compact. -/
lemma isCompactOperator_extL {T : W →L[𝕜] W} (hT : IsCompactOperator T) :
    IsCompactOperator (extL a 𝕜 W Z T) :=
  (hT.comp_clm (fstL a 𝕜 W Z)).clm_comp (inlL a 𝕜 W Z)

end AbsoluteSum

end EmbeddingsAndProjections

section DualityAndStates

namespace AbsoluteSum

variable {a : AbsoluteNorm} {𝕜 W Z : Type*} [RCLike 𝕜]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

private lemma norm_dual_pair_apply_le (g : AbsoluteSum a.dual (StrongDual 𝕜 W) (StrongDual 𝕜 Z))
    (p : AbsoluteSum a W Z) :
    ‖g.fst p.fst + g.snd p.snd‖ ≤ ‖g‖ * ‖p‖ := by
  calc
    ‖g.fst p.fst + g.snd p.snd‖ ≤ ‖g.fst p.fst‖ + ‖g.snd p.snd‖ := norm_add_le _ _
    _ ≤ ‖g.fst‖ * ‖p.fst‖ + ‖g.snd‖ * ‖p.snd‖ :=
      add_le_add (g.fst.le_opNorm p.fst) (g.snd.le_opNorm p.snd)
    _ = ‖p.fst‖ * ‖g.fst‖ + ‖p.snd‖ * ‖g.snd‖ := by ring
    _ ≤ a (‖p.fst‖, ‖p.snd‖) * a.dual (‖g.fst‖, ‖g.snd‖) :=
      a.mul_add_mul_le_mul_dual (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    _ = ‖g‖ * ‖p‖ := by rw [norm_def, norm_def, mul_comm]

private lemma mul_norm_inlL_add_mul_norm_inrL_le (f : StrongDual 𝕜 (AbsoluteSum a W Z))
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (w : W) (z : Z) :
    s * ‖f (inlL a 𝕜 W Z w)‖ + t * ‖f (inrL a 𝕜 W Z z)‖ ≤ ‖f‖ * a (s * ‖w‖, t * ‖z‖) := by
  obtain ⟨u, hu₁, hu₂⟩ := RCLike.exists_norm_eq_mul_self (f (inlL a 𝕜 W Z w))
  obtain ⟨v, hv₁, hv₂⟩ := RCLike.exists_norm_eq_mul_self (f (inrL a 𝕜 W Z z))
  let p : AbsoluteSum a W Z := mk a ((s : 𝕜) • (u • w)) ((t : 𝕜) • (v • z))
  have hp_eq : p = (s : 𝕜) • (u • inlL a 𝕜 W Z w) + (t : 𝕜) • (v • inrL a 𝕜 W Z z) := by
    ext <;> simp [p]
  have hfp : f p = ((s * ‖f (inlL a 𝕜 W Z w)‖ + t * ‖f (inrL a 𝕜 W Z z)‖ : ℝ) : 𝕜) := by
    rw [hp_eq, map_add, map_smul, map_smul, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← hu₂, ← hv₂]
    push_cast
    ring
  have hnorm_fp : ‖f p‖ = s * ‖f (inlL a 𝕜 W Z w)‖ + t * ‖f (inrL a 𝕜 W Z z)‖ := by
    rw [hfp, RCLike.norm_of_nonneg (by positivity)]
  have hnorm_p : ‖p‖ = a (s * ‖w‖, t * ‖z‖) := by
    simp [p, norm_smul, hu₁, hv₁, RCLike.norm_of_nonneg hs, RCLike.norm_of_nonneg ht]
  have hle := f.le_opNorm p
  rwa [hnorm_fp, hnorm_p] at hle

private lemma mul_norm_comp_inlL_add_mul_norm_inrL_le (f : StrongDual 𝕜 (AbsoluteSum a W Z))
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (z : Z) :
    s * ‖f.comp (inlL a 𝕜 W Z)‖ + t * ‖f (inrL a 𝕜 W Z z)‖ ≤ ‖f‖ * a (s, t * ‖z‖) := by
  have h0 : t * ‖f (inrL a 𝕜 W Z z)‖ ≤ ‖f‖ * a (s, t * ‖z‖) := by
    have h := mul_norm_inlL_add_mul_norm_inrL_le f le_rfl ht 0 z
    simp only [zero_mul, map_zero, norm_zero, zero_add] at h
    exact h.trans (mul_le_mul_of_nonneg_left (a.mono_fst _ (by simp)) (norm_nonneg f))
  have hbound : ‖s • f.comp (inlL a 𝕜 W Z)‖ ≤ ‖f‖ * a (s, t * ‖z‖) - t * ‖f (inrL a 𝕜 W Z z)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (sub_nonneg.mpr h0) fun w ↦ ?_
    have hw := mul_norm_inlL_add_mul_norm_inrL_le f hs (mul_nonneg ht (norm_nonneg w)) w z
    have ha : a (s * ‖w‖, t * ‖w‖ * ‖z‖) = ‖w‖ * a (s, t * ‖z‖) := by
      have h1 : (s * ‖w‖, t * ‖w‖ * ‖z‖) = (‖w‖ * s, ‖w‖ * (t * ‖z‖)) := by ext <;> ring
      rw [h1, a.map_smul_mk, abs_of_nonneg (norm_nonneg w)]
    rw [ha] at hw
    rw [smul_apply, norm_smul, Real.norm_of_nonneg hs,
      ContinuousLinearMap.comp_apply]
    linarith
  rw [norm_smul, Real.norm_of_nonneg hs] at hbound
  linarith

private lemma norm_mk_comp_le (f : StrongDual 𝕜 (AbsoluteSum a W Z)) :
    ‖mk a.dual (f.comp (inlL a 𝕜 W Z)) (f.comp (inrL a 𝕜 W Z))‖ ≤ ‖f‖ := by
  rw [norm_mk, a.dual_le_iff _ _ (norm_nonneg f)]
  intro s t
  let f₁ := f.comp (inlL a 𝕜 W Z)
  let f₂ := f.comp (inrL a 𝕜 W Z)
  have hst : |s| * ‖f₁‖ + |t| * ‖f₂‖ ≤ ‖f‖ * a (|s|, |t|) := by
    have h0 : |s| * ‖f₁‖ ≤ ‖f‖ * a (|s|, |t|) := by
      have h := mul_norm_comp_inlL_add_mul_norm_inrL_le f (abs_nonneg s) (abs_nonneg t) 0
      simp only [map_zero, norm_zero, mul_zero, add_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_left (a.mono_snd _ (by simp)) (norm_nonneg f))
    have hbound : ‖|t| • f₂‖ ≤ ‖f‖ * a (|s|, |t|) - |s| * ‖f₁‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (sub_nonneg.mpr h0) fun z ↦ ?_
      have hz := mul_norm_comp_inlL_add_mul_norm_inrL_le f
        (mul_nonneg (abs_nonneg s) (norm_nonneg z)) (abs_nonneg t) z
      have ha : a (|s| * ‖z‖, |t| * ‖z‖) = ‖z‖ * a (|s|, |t|) := by
        have h1 : (|s| * ‖z‖, |t| * ‖z‖) = (‖z‖ * |s|, ‖z‖ * |t|) := by ext <;> ring
        rw [h1, a.map_smul_mk, abs_of_nonneg (norm_nonneg z)]
      rw [ha] at hz
      rw [smul_apply, norm_smul, Real.norm_of_nonneg (abs_nonneg t),
        ContinuousLinearMap.comp_apply]
      linarith
    rw [norm_smul, Real.norm_of_nonneg (abs_nonneg t)] at hbound
    linarith
  rw [a.map_abs] at hst
  calc
    |s * ‖f₁‖ + t * ‖f₂‖| ≤ |s * ‖f₁‖| + |t * ‖f₂‖| := abs_add_le _ _
    _ = |s| * ‖f₁‖ + |t| * ‖f₂‖ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg f₁), abs_of_nonneg (norm_nonneg f₂)]
    _ ≤ ‖f‖ * a (s, t) := hst

private lemma norm_dual_pair_eq (g : AbsoluteSum a.dual (StrongDual 𝕜 W) (StrongDual 𝕜 Z)) :
    ‖g.fst.comp (fstL a 𝕜 W Z) + g.snd.comp (sndL a 𝕜 W Z)‖ = ‖g‖ := by
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) (norm_dual_pair_apply_le g)) ?_
  have h := norm_mk_comp_le (g.fst.comp (fstL a 𝕜 W Z) + g.snd.comp (sndL a 𝕜 W Z))
  have heq :
      mk a.dual
        ((g.fst.comp (fstL a 𝕜 W Z) + g.snd.comp (sndL a 𝕜 W Z)).comp (inlL a 𝕜 W Z))
        ((g.fst.comp (fstL a 𝕜 W Z) + g.snd.comp (sndL a 𝕜 W Z)).comp (inrL a 𝕜 W Z)) = g := by
    ext x <;> simp
  rwa [heq] at h

variable (a 𝕜 W Z) in
/-- Canonical linear isometric equivalence $(W^* \oplus_{a^*} Z^*) \simeq_{\mathrm{li}}
(W \oplus_a Z)^*$ identifying $(w^*, z^*)$ with the functional
$(w, z) \mapsto w^*(w) + z^*(z)$. -/
@[expose] noncomputable def dualEquiv :
    AbsoluteSum a.dual (StrongDual 𝕜 W) (StrongDual 𝕜 Z) ≃ₗᵢ[𝕜]
      StrongDual 𝕜 (AbsoluteSum a W Z) where
  toLinearEquiv :=
    { toFun := fun g ↦ g.fst.comp (fstL a 𝕜 W Z) + g.snd.comp (sndL a 𝕜 W Z)
      map_add' := fun _ _ ↦ by ext p; simp [add_add_add_comm]
      map_smul' := fun _ _ ↦ by ext p; simp
      invFun := fun f ↦ mk a.dual (f.comp (inlL a 𝕜 W Z)) (f.comp (inrL a 𝕜 W Z))
      left_inv := fun _ ↦ by ext x <;> simp
      right_inv := fun f ↦ by
        ext p
        have hp : p = inlL a 𝕜 W Z p.fst + inrL a 𝕜 W Z p.snd := by ext <;> simp
        conv_rhs => rw [hp, map_add]
        rfl }
  norm_map' := fun g ↦ by exact norm_dual_pair_eq g

@[simp]
lemma dualEquiv_apply (g : AbsoluteSum a.dual (StrongDual 𝕜 W) (StrongDual 𝕜 Z))
    (p : AbsoluteSum a W Z) :
    dualEquiv a 𝕜 W Z g p = g.fst p.fst + g.snd p.snd := rfl

@[simp]
lemma dualEquiv_symm_fst (f : StrongDual 𝕜 (AbsoluteSum a W Z)) :
    ((dualEquiv a 𝕜 W Z).symm f).fst = f.comp (inlL a 𝕜 W Z) := rfl

@[simp]
lemma dualEquiv_symm_snd (f : StrongDual 𝕜 (AbsoluteSum a W Z)) :
    ((dualEquiv a 𝕜 W Z).symm f).snd = f.comp (inrL a 𝕜 W Z) := rfl

/-- Evaluation of the first coordinate of `(dualEquiv a 𝕜 W Z).symm f` at `w : W`. -/
lemma dualEquiv_symm_apply_inl (f : StrongDual 𝕜 (AbsoluteSum a W Z)) (w : W) :
    ((dualEquiv a 𝕜 W Z).symm f).fst w = f (mk a w 0) := rfl

/-- Evaluation of the second coordinate of `(dualEquiv a 𝕜 W Z).symm f` at `z : Z`. -/
lemma dualEquiv_symm_apply_inr (f : StrongDual 𝕜 (AbsoluteSum a W Z)) (z : Z) :
    ((dualEquiv a 𝕜 W Z).symm f).snd z = f (mk a 0 z) := rfl

private lemma apply_eq_mul_norm_of_dual_apply_eq {w : W} {z : Z}
    {wstar : StrongDual 𝕜 W} {zstar : StrongDual 𝕜 Z}
    (h : wstar w + zstar z = ((‖mk a w z‖ * ‖mk a.dual wstar zstar‖ : ℝ) : 𝕜)) :
    wstar w = ((‖wstar‖ * ‖w‖ : ℝ) : 𝕜) ∧ zstar z = ((‖zstar‖ * ‖z‖ : ℝ) : 𝕜) := by
  have hre : RCLike.re (wstar w) + RCLike.re (zstar z) =
      a (‖w‖, ‖z‖) * a.dual (‖wstar‖, ‖zstar‖) := by
    have h1 := congrArg RCLike.re h
    simpa [norm_mk] using h1
  have hw1 : RCLike.re (wstar w) ≤ ‖wstar w‖ := RCLike.re_le_norm (wstar w)
  have hw2 : ‖wstar w‖ ≤ ‖wstar‖ * ‖w‖ := wstar.le_opNorm w
  have hz1 : RCLike.re (zstar z) ≤ ‖zstar z‖ := RCLike.re_le_norm (zstar z)
  have hz2 : ‖zstar z‖ ≤ ‖zstar‖ * ‖z‖ := zstar.le_opNorm z
  have hholder : ‖wstar‖ * ‖w‖ + ‖zstar‖ * ‖z‖ ≤ a (‖w‖, ‖z‖) * a.dual (‖wstar‖, ‖zstar‖) := by
    have hle := a.mul_add_mul_le_mul_dual
      (s := ‖w‖) (t := ‖z‖) (u := ‖wstar‖) (v := ‖zstar‖)
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    linarith
  have hw_re : RCLike.re (wstar w) = ‖wstar‖ * ‖w‖ := by linarith
  have hw_norm : ‖wstar w‖ ≤ RCLike.re (wstar w) := by linarith
  have hz_re : RCLike.re (zstar z) = ‖zstar‖ * ‖z‖ := by linarith
  have hz_norm : ‖zstar z‖ ≤ RCLike.re (zstar z) := by linarith
  exact ⟨by rw [← RCLike.re_eq_self_of_le hw_norm, hw_re],
    by rw [← RCLike.re_eq_self_of_le hz_norm, hz_re]⟩

/-- If $w \in W$, $z \in Z$, $w^* \in W^*$, and $z^* \in Z^*$ satisfy
$w^*(w) + z^*(z) = \|(w, z)\|_a \|(w^*, z^*)\|_{a^*}$, then $w^*(w) = \|w^*\| \|w\|$. -/
theorem fst_apply_eq_mul_norm_of_dual_apply_eq {w : W} {z : Z}
    {wstar : StrongDual 𝕜 W} {zstar : StrongDual 𝕜 Z}
    (h : wstar w + zstar z = ((‖mk a w z‖ * ‖mk a.dual wstar zstar‖ : ℝ) : 𝕜)) :
    wstar w = ((‖wstar‖ * ‖w‖ : ℝ) : 𝕜) :=
  (apply_eq_mul_norm_of_dual_apply_eq h).1

/-- If $w \in W$, $z \in Z$, $w^* \in W^*$, and $z^* \in Z^*$ satisfy
$w^*(w) + z^*(z) = \|(w, z)\|_a \|(w^*, z^*)\|_{a^*}$, then $z^*(z) = \|z^*\| \|z\|$. -/
theorem snd_apply_eq_mul_norm_of_dual_apply_eq {w : W} {z : Z}
    {wstar : StrongDual 𝕜 W} {zstar : StrongDual 𝕜 Z}
    (h : wstar w + zstar z = ((‖mk a w z‖ * ‖mk a.dual wstar zstar‖ : ℝ) : 𝕜)) :
    zstar z = ((‖zstar‖ * ‖z‖ : ℝ) : 𝕜) :=
  (apply_eq_mul_norm_of_dual_apply_eq h).2

/-- If $(w, z) \in S_{W \oplus_a Z}$ and $(w^*, z^*) \in S_{W^* \oplus_{a^*} Z^*}$ satisfy
$\langle (w, z), (w^*, z^*) \rangle = 1$, then $w^*(w) = \|w^*\| \|w\|$. -/
theorem fst_apply_eq_mul_norm_of_mem_sphere {w : W} {z : Z}
    {wstar : StrongDual 𝕜 W} {zstar : StrongDual 𝕜 Z}
    (hp : mk a w z ∈ Metric.sphere (0 : AbsoluteSum a W Z) 1)
    (hg : mk a.dual wstar zstar ∈
      Metric.sphere (0 : AbsoluteSum a.dual (StrongDual 𝕜 W) (StrongDual 𝕜 Z)) 1)
    (h : dualEquiv a 𝕜 W Z (mk a.dual wstar zstar) (mk a w z) = 1) :
    wstar w = ((‖wstar‖ * ‖w‖ : ℝ) : 𝕜) := by
  rw [mem_sphere_zero_iff_norm] at hp hg
  apply fst_apply_eq_mul_norm_of_dual_apply_eq (z := z) (zstar := zstar)
  rw [hp, hg, mul_one, RCLike.ofReal_one]
  exact h

/-- If $(w, z) \in S_{W \oplus_a Z}$ and $(w^*, z^*) \in S_{W^* \oplus_{a^*} Z^*}$ satisfy
$\langle (w, z), (w^*, z^*) \rangle = 1$, then $z^*(z) = \|z^*\| \|z\|$. -/
theorem snd_apply_eq_mul_norm_of_mem_sphere {w : W} {z : Z}
    {wstar : StrongDual 𝕜 W} {zstar : StrongDual 𝕜 Z}
    (hp : mk a w z ∈ Metric.sphere (0 : AbsoluteSum a W Z) 1)
    (hg : mk a.dual wstar zstar ∈
      Metric.sphere (0 : AbsoluteSum a.dual (StrongDual 𝕜 W) (StrongDual 𝕜 Z)) 1)
    (h : dualEquiv a 𝕜 W Z (mk a.dual wstar zstar) (mk a w z) = 1) :
    zstar z = ((‖zstar‖ * ‖z‖ : ℝ) : 𝕜) := by
  rw [mem_sphere_zero_iff_norm] at hp hg
  apply snd_apply_eq_mul_norm_of_dual_apply_eq (w := w) (wstar := wstar)
  rw [hp, hg, mul_one, RCLike.ofReal_one]
  exact h

/-- If $(w, z) \in S_{W \oplus_a Z}$ and $(w^*, z^*) \in S_{W^* \oplus_{a^*} Z^*}$ satisfy
$\langle (w, z), (w^*, z^*) \rangle = 1$, then $\|w^*\| \|w\| + \|z^*\| \|z\| = 1$. -/
lemma norm_mul_add_norm_mul_eq_one_of_mem_sphere {w : W} {z : Z}
    {wstar : StrongDual 𝕜 W} {zstar : StrongDual 𝕜 Z}
    (hp : mk a w z ∈ Metric.sphere (0 : AbsoluteSum a W Z) 1)
    (hg : mk a.dual wstar zstar ∈
      Metric.sphere (0 : AbsoluteSum a.dual (StrongDual 𝕜 W) (StrongDual 𝕜 Z)) 1)
    (h : dualEquiv a 𝕜 W Z (mk a.dual wstar zstar) (mk a w z) = 1) :
    ‖wstar‖ * ‖w‖ + ‖zstar‖ * ‖z‖ = 1 := by
  have hw := fst_apply_eq_mul_norm_of_mem_sphere hp hg h
  have hz := snd_apply_eq_mul_norm_of_mem_sphere hp hg h
  have h1 : (((‖wstar‖ * ‖w‖ + ‖zstar‖ * ‖z‖ : ℝ) : 𝕜)) = (1 : 𝕜) := by
    rw [RCLike.ofReal_add, ← hw, ← hz]
    exact h
  exact_mod_cast h1

/-- If $\|w_0\| = 1$ and $(w^*, z^*) \in D(W \oplus_a Z, (w_0, 0))$, then $\|w^*\| = 1$. -/
lemma norm_fst_eq_one_of_mem_normingStates_mk_zero {w₀ : W} (hw₀ : ‖w₀‖ = 1)
    {wstar : StrongDual 𝕜 W} {zstar : StrongDual 𝕜 Z}
    (hf : dualEquiv a 𝕜 W Z (mk a.dual wstar zstar) ∈
      normingStates 𝕜 (AbsoluteSum a W Z) (mk a w₀ 0)) :
    ‖wstar‖ = 1 := by
  rw [mem_normingStates_iff] at hf
  rcases hf with ⟨hnorm, heval⟩
  rw [(dualEquiv a 𝕜 W Z).norm_map, norm_mk] at hnorm
  simp only [dualEquiv_apply, mk_fst, mk_snd, map_zero, add_zero, norm_mk_zero, hw₀,
    RCLike.ofReal_one] at heval
  have hwstar_ge : 1 ≤ ‖wstar‖ := by
    simpa [heval, hw₀] using wstar.le_opNorm w₀
  have hwstar_le : ‖wstar‖ ≤ 1 := by
    simpa [hnorm] using a.dual.abs_fst_le ‖wstar‖ ‖zstar‖
  exact le_antisymm hwstar_le hwstar_ge

/-- If $\|w_0\| = 1$ and $(w^*, z^*) \in D(W \oplus_a Z, (w_0, 0))$, then $w^* \in D(W, w_0)$. -/
lemma fst_mem_normingStates_of_mem_normingStates_mk_zero {w₀ : W} (hw₀ : ‖w₀‖ = 1)
    {wstar : StrongDual 𝕜 W} {zstar : StrongDual 𝕜 Z}
    (hf : dualEquiv a 𝕜 W Z (mk a.dual wstar zstar) ∈
      normingStates 𝕜 (AbsoluteSum a W Z) (mk a w₀ 0)) :
    wstar ∈ normingStates 𝕜 W w₀ := by
  have hwstar := norm_fst_eq_one_of_mem_normingStates_mk_zero hw₀ hf
  rw [mem_normingStates_iff] at hf ⊢
  rcases hf with ⟨_, heval⟩
  simp only [dualEquiv_apply, mk_fst, mk_snd, map_zero, add_zero, norm_mk_zero, hw₀,
    RCLike.ofReal_one] at heval
  simp [hwstar, hw₀, heval]

/-- If $\|w_0\| = 1$ and $(w^*, z^*) \in D(W \oplus_a Z, (w_0, 0))$, then
$|(1, \|z^*\|)|_{a^*} = 1$. -/
lemma dual_apply_one_norm_snd_eq_one_of_mem_normingStates_mk_zero {w₀ : W} (hw₀ : ‖w₀‖ = 1)
    {wstar : StrongDual 𝕜 W} {zstar : StrongDual 𝕜 Z}
    (hf : dualEquiv a 𝕜 W Z (mk a.dual wstar zstar) ∈
      normingStates 𝕜 (AbsoluteSum a W Z) (mk a w₀ 0)) :
    a.dual (1, ‖zstar‖) = 1 := by
  have hwstar := norm_fst_eq_one_of_mem_normingStates_mk_zero hw₀ hf
  rw [mem_normingStates_iff] at hf
  rcases hf with ⟨hnorm, _⟩
  rw [(dualEquiv a 𝕜 W Z).norm_map, norm_mk, hwstar] at hnorm
  exact hnorm

end AbsoluteSum

end DualityAndStates

section NumericalRadius

namespace AbsoluteSum

variable {a : AbsoluteNorm} {𝕜 W Z : Type*} [RCLike 𝕜]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- If $(w, w^*) \in \Pi(W)$, then $((w, 0), (w^*, 0)) \in \Pi(W \oplus_a Z)$. -/
lemma mk_zero_mem_spatialStates {w : W} {wstar : StrongDual 𝕜 W}
    (hw : (w, wstar) ∈ spatialStates 𝕜 W) :
    (mk a w (0 : Z), dualEquiv a 𝕜 W Z (mk a.dual wstar (0 : StrongDual 𝕜 Z))) ∈
      spatialStates 𝕜 (AbsoluteSum a W Z) := by
  rcases mk_mem_spatialStates_iff.mp hw with ⟨hw_norm, hwstar_norm, heval⟩
  rw [mk_mem_spatialStates_iff]
  simp [hw_norm, hwstar_norm, heval]

/-- If $(z, z^*) \in \Pi(Z)$, then $((0, z), (0, z^*)) \in \Pi(W \oplus_a Z)$. -/
lemma zero_mk_mem_spatialStates {z : Z} {zstar : StrongDual 𝕜 Z}
    (hz : (z, zstar) ∈ spatialStates 𝕜 Z) :
    (mk a (0 : W) z, dualEquiv a 𝕜 W Z (mk a.dual (0 : StrongDual 𝕜 W) zstar)) ∈
      spatialStates 𝕜 (AbsoluteSum a W Z) := by
  rcases mk_mem_spatialStates_iff.mp hz with ⟨hz_norm, hzstar_norm, heval⟩
  rw [mk_mem_spatialStates_iff]
  simp [hz_norm, hzstar_norm, heval]

/-- Normalized spatial state: if $w \neq 0$, $w^* \neq 0$, and $w^*(w) = \|w^*\| \|w\|$, then
$(\|w\|^{-1} w, \|w^*\|^{-1} w^*) \in \Pi(W)$. -/
lemma inv_norm_smul_mem_spatialStates {w : W} {wstar : StrongDual 𝕜 W}
    (hw : w ≠ 0) (hwstar : wstar ≠ 0) (heval : wstar w = ((‖wstar‖ * ‖w‖ : ℝ) : 𝕜)) :
    ((‖w‖⁻¹ : 𝕜) • w, (‖wstar‖⁻¹ : 𝕜) • wstar) ∈ spatialStates 𝕜 W := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hwstar_pos : 0 < ‖wstar‖ := norm_pos_iff.mpr hwstar
  rw [mk_mem_spatialStates_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hw_pos, inv_mul_cancel₀ hw_pos.ne']
  · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hwstar_pos,
      inv_mul_cancel₀ hwstar_pos.ne']
  · simp only [FunLike.coe_smul, Pi.smul_apply, map_smul, smul_eq_mul, heval, RCLike.ofReal_mul]
    have h1 : (‖w‖ : 𝕜) ≠ 0 := by exact_mod_cast hw_pos.ne'
    have h2 : (‖wstar‖ : 𝕜) ≠ 0 := by exact_mod_cast hwstar_pos.ne'
    field_simp [h1, h2]

/-- For every operator $T : W \to W$ and spatial state $(x, x^*) \in \Pi(W \oplus_a Z)$, the
evaluation of the zero-extension $\widetilde{T}(w, z) = (Tw, 0)$ satisfies
$\|x^*(\widetilde{T} x)\| \le v(T)$. -/
lemma norm_apply_extL_le_numericalRadius (T : W →L[𝕜] W)
    {p : AbsoluteSum a W Z × StrongDual 𝕜 (AbsoluteSum a W Z)}
    (hp : p ∈ spatialStates 𝕜 (AbsoluteSum a W Z)) :
    ‖p.2 (extL a 𝕜 W Z T p.1)‖ ≤ numericalRadius 𝕜 W T := by
  rcases mem_spatialStates_iff.mp hp with ⟨hp1, hp2, heval⟩
  let w := p.1.fst
  let z := p.1.snd
  let g := (dualEquiv a 𝕜 W Z).symm p.2
  have hfg : p.2 = dualEquiv a 𝕜 W Z (mk a.dual g.fst g.snd) := by
    rw [mk_fst_snd]
    exact ((dualEquiv a 𝕜 W Z).apply_symm_apply p.2).symm
  have hp1_sph : mk a w z ∈ Metric.sphere (0 : AbsoluteSum a W Z) 1 := by
    simpa [w, z] using hp1
  have hg_sph : mk a.dual g.fst g.snd ∈
      Metric.sphere (0 : AbsoluteSum a.dual (StrongDual 𝕜 W) (StrongDual 𝕜 Z)) 1 := by
    rw [mem_sphere_zero_iff_norm, mk_fst_snd]
    exact ((dualEquiv a 𝕜 W Z).symm.norm_map p.2).trans hp2
  have heval' : dualEquiv a 𝕜 W Z (mk a.dual g.fst g.snd) (mk a w z) = 1 := by
    rw [← hfg]
    simpa [w, z] using heval
  have hw_eq := fst_apply_eq_mul_norm_of_mem_sphere hp1_sph hg_sph heval'
  have happly : p.2 (extL a 𝕜 W Z T p.1) = g.fst (T w) := by
    conv_lhs => rw [hfg]
    simp [w]
  rw [happly]
  by_cases hw0 : w = 0
  · simp [hw0, numericalRadius_nonneg T]
  · by_cases hg0 : g.fst = 0
    · simp [hg0, numericalRadius_nonneg T]
    · have hle := norm_apply_le_numericalRadius T (inv_norm_smul_mem_spatialStates hw0 hg0 hw_eq)
      simp only [FunLike.coe_smul, Pi.smul_apply, map_smul, norm_smul, norm_inv,
        RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] at hle
      have hw_le : ‖w‖ ≤ 1 := (norm_fst_le p.1).trans hp1.le
      have hg_le : ‖g.fst‖ ≤ 1 :=
        (norm_fst_le g).trans (((dualEquiv a 𝕜 W Z).symm.norm_map p.2).trans hp2).le
      have hmul : ‖w‖ * (‖g.fst‖ * (‖w‖⁻¹ * (‖g.fst‖⁻¹ * ‖g.fst (T w)‖))) = ‖g.fst (T w)‖ := by
        have h1 : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
        have h2 : ‖g.fst‖ ≠ 0 := norm_ne_zero_iff.mpr hg0
        field_simp [h1, h2]
      have hprod : ‖w‖ * (‖g.fst‖ * (‖w‖⁻¹ * (‖g.fst‖⁻¹ * ‖g.fst (T w)‖))) ≤
          1 * (1 * numericalRadius 𝕜 W T) :=
        mul_le_mul hw_le (mul_le_mul hg_le hle (by positivity) zero_le_one)
          (by positivity) zero_le_one
      linarith

/-- For every continuous linear operator $T : W \to W$, the zero-extension
$\widetilde{T}(w, z) = (Tw, 0)$ on $W \oplus_a Z$ preserves the numerical radius:
$v(\widetilde{T}) = v(T)$. -/
@[simp]
theorem numericalRadius_extL (T : W →L[𝕜] W) :
    numericalRadius 𝕜 (AbsoluteSum a W Z) (extL a 𝕜 W Z T) = numericalRadius 𝕜 W T := by
  refine le_antisymm
    (numericalRadius_le_of_forall (numericalRadius_nonneg T) fun p hp ↦
      norm_apply_extL_le_numericalRadius T hp)
    (numericalRadius_le_of_forall (numericalRadius_nonneg _) fun q hq ↦ ?_)
  rcases q with ⟨w, wstar⟩
  have hmem := mk_zero_mem_spatialStates (a := a) (Z := Z) hq
  simpa using norm_apply_le_numericalRadius (extL a 𝕜 W Z T) hmem

end AbsoluteSum

end NumericalRadius

end PaperLib.BishopPhelpsBollobas
