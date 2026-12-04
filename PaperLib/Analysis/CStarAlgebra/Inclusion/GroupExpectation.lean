/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.KasparovAssembly.GroupCStar
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Subgroup Conditional Expectations on Reduced Group $C^*$-Algebras and Lamplighter Sharpness

This module constructs the canonical subgroup inclusion
$\iota_H : C^*_r(H) \hookrightarrow C^*_r(G)$ and faithful trace-preserving conditional expectation
$E_H : C^*_r(G) \to C^*_r(H)$ for any subgroup $H \le G$ of a discrete group $G$, together with the
lamplighter group counterexample $C^*_r(\mathbb{Z}) \subseteq C^*_r((\bigoplus_{\mathbb{Z}}
\mathbb{Z}/2\mathbb{Z}) \rtimes \mathbb{Z})$ showing that trivial relative commutant and
existence of a faithful conditional expectation do not force uniqueness of the conditional
expectation in the infinite-dimensional setting.

## Main definitions

* `PaperLib.CStarAlgebra.subgroupToReducedGroupCStar`: canonical injective isometric unital
  $*$-homomorphism $C^*_r(H) \to C^*_r(G)$ extending $\lambda^H_h \mapsto \lambda^G_h$.
* `PaperLib.CStarAlgebra.subgroupL2Inclusion`: isometric extension-by-zero map
  $\ell^2(H) \to \ell^2(G)$.
* `PaperLib.CStarAlgebra.subgroupConditionalExpectation`: canonical faithful trace-preserving
  $C^*$-conditional expectation $C^*_r(G) \to C^*_r(H)$ along `subgroupToReducedGroupCStar H`.
* `PaperLib.CStarAlgebra.LamplighterNormal`, `PaperLib.CStarAlgebra.lamplighterShiftAdd`,
  `PaperLib.CStarAlgebra.lamplighterShift`, `PaperLib.CStarAlgebra.LamplighterGroup`,
  `PaperLib.CStarAlgebra.lamplighterH`, `PaperLib.CStarAlgebra.lamplighterQuotient`:
  lamplighter group $(\bigoplus_{\mathbb{Z}} \mathbb{Z}/2\mathbb{Z}) \rtimes \mathbb{Z}$, its
  canonical copy of $\mathbb{Z}$, and the quotient group retraction onto $\mathbb{Z}$.
* `PaperLib.CStarAlgebra.lamplighterQuotientHom`,
  `PaperLib.CStarAlgebra.lamplighterQuotientExpectation`: quotient retraction $*$-homomorphism and
  induced non-faithful conditional expectation onto $C^*_r(\mathrm{lamplighterH})$.

## Main results

* `PaperLib.CStarAlgebra.subgroupToReducedGroupCStar_leftRegular`,
  `PaperLib.CStarAlgebra.norm_subgroupToReducedGroupCStar`,
  `PaperLib.CStarAlgebra.subgroupToReducedGroupCStar_injective`,
  `PaperLib.CStarAlgebra.continuous_subgroupToReducedGroupCStar`: generator action, isometry,
  injectivity, and continuity of the subgroup inclusion.
* `PaperLib.CStarAlgebra.canonicalGroupTrace_subgroupConditionalExpectation`,
  `PaperLib.CStarAlgebra.canonicalGroupTrace_subgroupToReducedGroupCStar`,
  `PaperLib.CStarAlgebra.isTracePreserving_subgroupConditionalExpectation`,
  `PaperLib.CStarAlgebra.subgroupConditionalExpectation_star_mul_self_eq_zero_iff`,
  `PaperLib.CStarAlgebra.subgroupConditionalExpectation_leftRegular_of_mem`,
  `PaperLib.CStarAlgebra.subgroupConditionalExpectation_leftRegular_of_notMem`: trace
  preservation, faithfulness, and generator formulas for `subgroupConditionalExpectation`.
* `PaperLib.CStarAlgebra.lamplighter_centralizer_le`: trivial relative commutant of
  `subgroupToReducedGroupCStar lamplighterH` inside $C^*_r(\mathrm{LamplighterGroup})$.
* `PaperLib.CStarAlgebra.lamplighterQuotientHom_leftRegular`,
  `PaperLib.CStarAlgebra.lamplighterQuotientHom_eq`,
  `PaperLib.CStarAlgebra.lamplighterQuotientHom_leftInverse`,
  `PaperLib.CStarAlgebra.lamplighterQuotientExpectation_apply`,
  `PaperLib.CStarAlgebra.lamplighterQuotientExpectation_ne`,
  `PaperLib.CStarAlgebra.not_faithful_lamplighterQuotientExpectation`: uniqueness, retraction,
  non-faithfulness, and separation of `lamplighterQuotientExpectation`.

## References

* B. Blackadar, *Operator Algebras*, Springer, 2006, DOI `10.1007/3-540-28517-2`.
* K. R. Davidson, *$C^*$-Algebras by Example*, American Mathematical Society, 1996,
  DOI `10.1090/fim/006`.
* A. Kumjian, *On $C^*$-diagonals*, Canad. J. Math. 38 (1986), 969–1008,
  DOI `10.4153/cjm-1986-048-0`.
* J. Renault, *Cartan subalgebras in $C^*$-algebras*, Irish Math. Soc. Bull. 61 (2008), 29–63,
  DOI `10.33232/bims.0061.29.63`.
* D. R. Pitts, *Structure for regular inclusions. I*, J. Operator Theory 78 (2017), 357–416,
  DOI `10.7900/jot.2016sep15.2128`.
-/

public section

open scoped InnerProductSpace ComplexOrder

namespace PaperLib

namespace CStarAlgebra

open TauCeti

/-! ### Right-Coset Decomposition and Subgroup Inclusion $C^*_r(H) \hookrightarrow C^*_r(G)$ -/

section SubgroupInclusion

private lemma lp_norm_sq_eq_tsum {ι : Type*} (f : lp (fun _ : ι ↦ ℂ) 2) :
    ‖f‖ ^ 2 = ∑' i : ι, ‖f i‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) f

private lemma summable_lp_norm_sq {ι : Type*} (f : lp (fun _ : ι ↦ ℂ) 2) :
    Summable (fun i : ι ↦ ‖f i‖ ^ 2) := by
  simpa using (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)

private noncomputable def rightCosetProdEquiv {G : Type*} [Group G] (H : Subgroup G) :
    Quotient (QuotientGroup.rightRel H) × H ≃ G where
  toFun p := p.2.1 * p.1.out
  invFun g :=
    let q := Quotient.mk (QuotientGroup.rightRel H) g
    (q, ⟨g * q.out⁻¹,
      (QuotientGroup.rightRel_apply (s := H)).mp (Quotient.eq.mp (Quotient.out_eq q))⟩)
  left_inv p := by
    rcases p with ⟨q, h⟩
    have hq : Quotient.mk (QuotientGroup.rightRel H) (h.1 * q.out) = q :=
      (Quotient.eq.mpr (by rw [QuotientGroup.rightRel_apply]; simp [H.inv_mem h.2])).trans
        (Quotient.out_eq q)
    refine Prod.ext hq (Subtype.ext ?_)
    change (h.1 * q.out) * (Quotient.mk (QuotientGroup.rightRel H) (h.1 * q.out)).out⁻¹ = h.1
    rw [hq, mul_inv_cancel_right]
  right_inv g := by simp [mul_assoc]

private lemma mul_rightCosetProdEquiv {G : Type*} [Group G] (H : Subgroup G)
    (k h : H) (q : Quotient (QuotientGroup.rightRel H)) :
    k.1 * rightCosetProdEquiv H (q, h) = rightCosetProdEquiv H (q, k * h) := by
  change k.1 * (h.1 * q.out) = (k.1 * h.1) * q.out; rw [mul_assoc]

private noncomputable def lpSlice {α β γ : Type*} (e : β × α ≃ γ)
    (f : lp (fun _ : γ ↦ ℂ) 2) (b : β) : lp (fun _ : α ↦ ℂ) 2 :=
  ⟨fun a ↦ f (e (b, a)), (memℓp_gen_iff (by norm_num)).mpr
    ((e.summable_iff.mpr ((lp.memℓp f).summable (by norm_num))).prod_factor b)⟩

private lemma lpSlice_apply {α β γ : Type*} (e : β × α ≃ γ)
    (f : lp (fun _ : γ ↦ ℂ) 2) (b : β) (a : α) : lpSlice e f b a = f (e (b, a)) := rfl

private lemma summable_norm_sq_lpSlice {α β γ : Type*} (e : β × α ≃ γ)
    (f : lp (fun _ : γ ↦ ℂ) 2) : Summable (fun b : β ↦ ‖lpSlice e f b‖ ^ 2) := by
  have hs : Summable (fun p : β × α ↦ ‖f (e p)‖ ^ 2) := e.summable_iff.mpr (summable_lp_norm_sq f)
  simpa only [lp_norm_sq_eq_tsum, lpSlice_apply] using hs.prod

private lemma tsum_norm_sq_lpSlice {α β γ : Type*} (e : β × α ≃ γ)
    (f : lp (fun _ : γ ↦ ℂ) 2) : ∑' b : β, ‖lpSlice e f b‖ ^ 2 = ‖f‖ ^ 2 := by
  have hs : Summable (fun p : β × α ↦ ‖f (e p)‖ ^ 2) := e.summable_iff.mpr (summable_lp_norm_sq f)
  calc
    ∑' b : β, ‖lpSlice e f b‖ ^ 2
        = ∑' b : β, ∑' a : α, ‖f (e (b, a))‖ ^ 2 := by simp_rw [lp_norm_sq_eq_tsum, lpSlice_apply]
    _ = ∑' p : β × α, ‖f (e p)‖ ^ 2 := hs.tsum_prod.symm
    _ = ‖f‖ ^ 2 := (e.tsum_eq (fun c ↦ ‖f c‖ ^ 2)).trans (lp_norm_sq_eq_tsum f).symm

private lemma inner_eq_tsum_lpSlice {α β γ : Type*} (e : β × α ≃ γ)
    (f₁ f₂ : lp (fun _ : γ ↦ ℂ) 2) :
    ⟪f₁, f₂⟫_ℂ = ∑' b : β, ⟪lpSlice e f₁ b, lpSlice e f₂ b⟫_ℂ := by
  have hs : Summable (fun p : β × α ↦ ⟪f₁ (e p), f₂ (e p)⟫_ℂ) :=
    e.summable_iff.mpr (lp.summable_inner f₁ f₂)
  calc
    ⟪f₁, f₂⟫_ℂ = ∑' p : β × α, ⟪f₁ (e p), f₂ (e p)⟫_ℂ :=
      (lp.inner_eq_tsum f₁ f₂).trans (e.tsum_eq _).symm
    _ = ∑' b : β, ∑' a : α, ⟪f₁ (e (b, a)), f₂ (e (b, a))⟫_ℂ := hs.tsum_prod
    _ = ∑' b : β, ⟪lpSlice e f₁ b, lpSlice e f₂ b⟫_ℂ := by simp_rw [lp.inner_eq_tsum, lpSlice_apply]

private lemma memℓp_lpBlockDiag {α β γ : Type*} (e : β × α ≃ γ)
    (T : lp (fun _ : α ↦ ℂ) 2 →L[ℂ] lp (fun _ : α ↦ ℂ) 2) (f : lp (fun _ : γ ↦ ℂ) 2) :
    Memℓp (fun c : γ ↦ T (lpSlice e f (e.symm c).1) (e.symm c).2) 2 := by
  refine (memℓp_gen_iff (by norm_num)).mpr ?_
  have hs : Summable (fun p : β × α ↦ ‖T (lpSlice e f p.1) p.2‖ ^ 2) := by
    rw [summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)]
    refine ⟨fun b ↦ summable_lp_norm_sq (T (lpSlice e f b)),
      Summable.of_nonneg_of_le (fun b ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
        (fun b ↦ by dsimp only; rw [← lp_norm_sq_eq_tsum, ← mul_pow]
                    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2)
        ((summable_norm_sq_lpSlice e f).mul_left (‖T‖ ^ 2))⟩
  have hs' : Summable (fun p : β × α ↦
      ‖T (lpSlice e f (e.symm (e p)).1) (e.symm (e p)).2‖ ^ (2 : ENNReal).toReal) := by
    simp only [Equiv.symm_apply_apply, ENNReal.toReal_ofNat]; exact_mod_cast hs
  exact e.summable_iff.mp hs'

private noncomputable def lpBlockDiagCLM {α β γ : Type*} (e : β × α ≃ γ)
    (T : lp (fun _ : α ↦ ℂ) 2 →L[ℂ] lp (fun _ : α ↦ ℂ) 2) :
    lp (fun _ : γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : γ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun c ↦ T (lpSlice e f (e.symm c).1) (e.symm c).2, memℓp_lpBlockDiag e T f⟩
      map_add' := fun f₁ f₂ ↦ Subtype.ext (funext fun c ↦ by
        change T (lpSlice e (f₁ + f₂) (e.symm c).1) (e.symm c).2 =
          T (lpSlice e f₁ (e.symm c).1) (e.symm c).2 +
            T (lpSlice e f₂ (e.symm c).1) (e.symm c).2
        have hadd : lpSlice e (f₁ + f₂) (e.symm c).1 =
            lpSlice e f₁ (e.symm c).1 + lpSlice e f₂ (e.symm c).1 := rfl
        rw [hadd, map_add, lp.coeFn_add, Pi.add_apply])
      map_smul' := fun k f ↦ Subtype.ext (funext fun c ↦ by
        change T (lpSlice e (k • f) (e.symm c).1) (e.symm c).2 =
          k • T (lpSlice e f (e.symm c).1) (e.symm c).2
        have hsmul : lpSlice e (k • f) (e.symm c).1 = k • lpSlice e f (e.symm c).1 := rfl
        rw [hsmul, map_smul, lp.coeFn_smul, Pi.smul_apply]) }
    ‖T‖
    fun f ↦ by
      let g : lp (fun _ : γ ↦ ℂ) 2 :=
        ⟨fun c ↦ T (lpSlice e f (e.symm c).1) (e.symm c).2, memℓp_lpBlockDiag e T f⟩
      have hs : Summable (fun p : β × α ↦ ‖T (lpSlice e f p.1) p.2‖ ^ 2) :=
        (e.summable_iff.mpr (summable_lp_norm_sq g)).congr fun p ↦ by
          change ‖T (lpSlice e f (e.symm (e p)).1) (e.symm (e p)).2‖ ^ 2 = _
          rw [Equiv.symm_apply_apply]
      have hle : ∀ b : β, ‖T (lpSlice e f b)‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖lpSlice e f b‖ ^ 2 := fun b ↦ by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
      refine le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0)
        (mul_nonneg (norm_nonneg T) (norm_nonneg f)) ?_
      calc
        ‖g‖ ^ 2 = ∑' p : β × α, ‖g (e p)‖ ^ 2 :=
          (lp_norm_sq_eq_tsum g).trans (e.tsum_eq (fun c ↦ ‖g c‖ ^ 2)).symm
        _ = ∑' p : β × α, ‖T (lpSlice e f p.1) p.2‖ ^ 2 := tsum_congr fun p ↦ by
              change ‖T (lpSlice e f (e.symm (e p)).1) (e.symm (e p)).2‖ ^ 2 = _
              rw [Equiv.symm_apply_apply]
        _ = ∑' b : β, ‖T (lpSlice e f b)‖ ^ 2 := by
              rw [hs.tsum_prod]; simp_rw [lp_norm_sq_eq_tsum]
        _ ≤ ∑' b : β, ‖T‖ ^ 2 * ‖lpSlice e f b‖ ^ 2 :=
              Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle
                ((summable_norm_sq_lpSlice e f).mul_left (‖T‖ ^ 2)))
                ((summable_norm_sq_lpSlice e f).mul_left (‖T‖ ^ 2))
        _ = (‖T‖ * ‖f‖) ^ 2 := by rw [tsum_mul_left, tsum_norm_sq_lpSlice e f, mul_pow]

private lemma lpBlockDiagCLM_apply {α β γ : Type*} (e : β × α ≃ γ)
    (T : lp (fun _ : α ↦ ℂ) 2 →L[ℂ] lp (fun _ : α ↦ ℂ) 2)
    (f : lp (fun _ : γ ↦ ℂ) 2) (b : β) (a : α) :
    lpBlockDiagCLM e T f (e (b, a)) = T (lpSlice e f b) a := by
  change T (lpSlice e f (e.symm (e (b, a))).1) (e.symm (e (b, a))).2 = T (lpSlice e f b) a
  rw [Equiv.symm_apply_apply]

private lemma lpSlice_lpBlockDiagCLM {α β γ : Type*} (e : β × α ≃ γ)
    (T : lp (fun _ : α ↦ ℂ) 2 →L[ℂ] lp (fun _ : α ↦ ℂ) 2)
    (f : lp (fun _ : γ ↦ ℂ) 2) (b : β) :
    lpSlice e (lpBlockDiagCLM e T f) b = T (lpSlice e f b) :=
  Subtype.ext (funext fun a ↦ lpBlockDiagCLM_apply e T f b a)

private noncomputable def lpBlockDiagStarAlgHom {α β γ : Type*} (e : β × α ≃ γ) :
    (lp (fun _ : α ↦ ℂ) 2 →L[ℂ] lp (fun _ : α ↦ ℂ) 2) →⋆ₐ[ℂ]
      (lp (fun _ : γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : γ ↦ ℂ) 2) where
  toFun := lpBlockDiagCLM e
  map_one' := by ext f c; obtain ⟨p, rfl⟩ := e.surjective c; rw [lpBlockDiagCLM_apply]; rfl
  map_mul' T₁ T₂ := by
    ext f c; obtain ⟨p, rfl⟩ := e.surjective c
    change lpBlockDiagCLM e (T₁ * T₂) f (e (p.1, p.2)) =
      lpBlockDiagCLM e T₁ (lpBlockDiagCLM e T₂ f) (e (p.1, p.2))
    rw [lpBlockDiagCLM_apply, lpBlockDiagCLM_apply, lpSlice_lpBlockDiagCLM]; rfl
  map_zero' := by ext f c; obtain ⟨p, rfl⟩ := e.surjective c; rw [lpBlockDiagCLM_apply]; rfl
  map_add' T₁ T₂ := by
    ext f c; obtain ⟨p, rfl⟩ := e.surjective c
    change lpBlockDiagCLM e (T₁ + T₂) f (e (p.1, p.2)) =
      lpBlockDiagCLM e T₁ f (e (p.1, p.2)) + lpBlockDiagCLM e T₂ f (e (p.1, p.2))
    rw [lpBlockDiagCLM_apply, lpBlockDiagCLM_apply, lpBlockDiagCLM_apply]; rfl
  commutes' k := by
    ext f c; obtain ⟨p, rfl⟩ := e.surjective c
    change lpBlockDiagCLM e (algebraMap ℂ
        (lp (fun _ : α ↦ ℂ) 2 →L[ℂ] lp (fun _ : α ↦ ℂ) 2) k) f (e (p.1, p.2)) =
      (algebraMap ℂ (lp (fun _ : γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : γ ↦ ℂ) 2) k) f (e (p.1, p.2))
    rw [lpBlockDiagCLM_apply, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]; rfl
  map_star' T := by
    refine ContinuousLinearMap.ext fun f₁ ↦ ext_inner_right ℂ fun f₂ ↦ ?_
    simp only [ContinuousLinearMap.star_eq_adjoint]
    rw [ContinuousLinearMap.adjoint_inner_left, inner_eq_tsum_lpSlice e, inner_eq_tsum_lpSlice e]
    refine tsum_congr fun b ↦ ?_
    rw [lpSlice_lpBlockDiagCLM, lpSlice_lpBlockDiagCLM, ContinuousLinearMap.adjoint_inner_left]

private lemma norm_lpBlockDiagStarAlgHom_le {α β γ : Type*} (e : β × α ≃ γ)
    (T : lp (fun _ : α ↦ ℂ) 2 →L[ℂ] lp (fun _ : α ↦ ℂ) 2) :
    ‖lpBlockDiagStarAlgHom e T‖ ≤ ‖T‖ := by
  change ‖lpBlockDiagCLM e T‖ ≤ ‖T‖; exact LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _

private lemma norm_lpBlockDiagStarAlgHom {α β γ : Type*} [Nonempty β] (e : β × α ≃ γ)
    (T : lp (fun _ : α ↦ ℂ) 2 →L[ℂ] lp (fun _ : α ↦ ℂ) 2) :
    ‖lpBlockDiagStarAlgHom e T‖ = ‖T‖ := by
  classical
  refine le_antisymm (norm_lpBlockDiagStarAlgHom_le e T)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun η ↦ ?_)
  let b₀ : β := Classical.arbitrary β
  have hmem : Memℓp (fun c : γ ↦ if (e.symm c).1 = b₀ then η (e.symm c).2 else 0) 2 := by
    refine (memℓp_gen_iff (by norm_num)).mpr ?_
    have hs : Summable (fun p : β × α ↦
        ‖if p.1 = b₀ then η p.2 else 0‖ ^ (2 : ENNReal).toReal) := by
      rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]
      refine ⟨fun b ↦ ?_, summable_of_ne_finset_zero (s := {b₀}) fun b hb ↦ by
        simp only [Finset.mem_singleton] at hb; simp [hb]⟩
      by_cases hb : b = b₀
      · subst hb; simpa using (lp.memℓp η).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
      · simp [hb, summable_zero]
    have hs' : Summable (fun p : β × α ↦
        ‖if (e.symm (e p)).1 = b₀ then η (e.symm (e p)).2 else 0‖ ^ (2 : ENNReal).toReal) :=
      hs.congr fun p ↦ by simp only [Equiv.symm_apply_apply]
    exact e.summable_iff.mp hs'
  let emb : lp (fun _ : γ ↦ ℂ) 2 := ⟨fun c ↦ if (e.symm c).1 = b₀ then η (e.symm c).2 else 0, hmem⟩
  have hemb_slice : ∀ b : β, lpSlice e emb b = if b = b₀ then η else 0 := fun b ↦ by
    ext a; by_cases hb : b = b₀ <;> simp [lpSlice_apply, emb, hb]
  have hemb_norm : ‖emb‖ = ‖η‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _)
    (by norm_num : (2 : ℕ) ≠ 0)).mp (by
      rw [← tsum_norm_sq_lpSlice e emb]; simp_rw [hemb_slice]
      rw [tsum_eq_single b₀ (fun b hb ↦ by simp [hb])]; simp)
  have hslice_le : ‖lpSlice e (lpBlockDiagStarAlgHom e T emb) b₀‖ ≤
      ‖lpBlockDiagStarAlgHom e T emb‖ :=
    le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (norm_nonneg _) (by
      rw [← tsum_norm_sq_lpSlice e _]
      exact (summable_norm_sq_lpSlice e _).le_tsum b₀ fun _ _ ↦ sq_nonneg _)
  have hTη : T η = lpSlice e (lpBlockDiagStarAlgHom e T emb) b₀ := by
    change T η = lpSlice e (lpBlockDiagCLM e T emb) b₀
    rw [lpSlice_lpBlockDiagCLM, hemb_slice, ite_eq_left rfl]
  calc
    ‖T η‖ = ‖lpSlice e (lpBlockDiagStarAlgHom e T emb) b₀‖ := by rw [hTη]
    _ ≤ ‖lpBlockDiagStarAlgHom e T emb‖ := hslice_le
    _ ≤ ‖lpBlockDiagStarAlgHom e T‖ * ‖emb‖ := (lpBlockDiagStarAlgHom e T).le_opNorm emb
    _ = ‖lpBlockDiagStarAlgHom e T‖ * ‖η‖ := by rw [hemb_norm]

private lemma lpBlockDiag_leftRegularCLM {G : Type*} [Group G] (H : Subgroup G) (h : H) :
    lpBlockDiagStarAlgHom (rightCosetProdEquiv H) (leftRegularCLM H h) = leftRegularCLM G h.1 := by
  ext f g; obtain ⟨⟨q, k⟩, rfl⟩ := (rightCosetProdEquiv H).surjective g
  change lpBlockDiagCLM (rightCosetProdEquiv H) (leftRegularCLM H h) f
      (rightCosetProdEquiv H (q, k)) = leftRegularCLM G h.1 f (rightCosetProdEquiv H (q, k))
  rw [lpBlockDiagCLM_apply, leftRegularCLM_apply, lpSlice_apply, leftRegularCLM_apply,
    ← mul_rightCosetProdEquiv H h⁻¹ k q]; simp

private lemma reducedGroupCStarSubalgebra_le_comap_lpBlockDiag {G : Type*} [Group G]
    (H : Subgroup G) :
    reducedGroupCStarSubalgebra H ≤
      (reducedGroupCStarSubalgebra G).comap (lpBlockDiagStarAlgHom (rightCosetProdEquiv H)) := by
  rw [reducedGroupCStarSubalgebra_def]
  refine (StarAlgebra.adjoin ℂ (Set.range (leftRegularCLM H))).topologicalClosure_minimal ?_ ?_
  · refine StarAlgebra.adjoin_le ?_; rintro _ ⟨h, rfl⟩
    change lpBlockDiagStarAlgHom (rightCosetProdEquiv H) (leftRegularCLM H h) ∈
      reducedGroupCStarSubalgebra G
    rw [lpBlockDiag_leftRegularCLM]; exact leftRegularCLM_mem_reducedGroupCStarSubalgebra h.1
  · exact (instIsClosedReducedGroupCStarSubalgebra G).preimage
      (AddMonoidHomClass.continuous_of_bound (lpBlockDiagStarAlgHom (rightCosetProdEquiv H)) 1
        fun T ↦ by simpa using norm_lpBlockDiagStarAlgHom_le (rightCosetProdEquiv H) T)

/-- Canonical injective isometric unital $*$-homomorphism $C^*_r(H) \to C^*_r(G)$ for a subgroup
$H \le G$ of a discrete group $G$, extending $\lambda^H_h \mapsto \lambda^G_h$. -/
noncomputable def subgroupToReducedGroupCStar {G : Type*} [Group G] (H : Subgroup G) :
    ReducedGroupCStar H →⋆ₐ[ℂ] ReducedGroupCStar G where
  toFun b := ⟨lpBlockDiagStarAlgHom (rightCosetProdEquiv H) b.1,
    reducedGroupCStarSubalgebra_le_comap_lpBlockDiag H b.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' b₁ b₂ := Subtype.ext (map_mul _ b₁.1 b₂.1)
  map_zero' := Subtype.ext (map_zero _)
  map_add' b₁ b₂ := Subtype.ext (map_add _ b₁.1 b₂.1)
  commutes' c := Subtype.ext ((lpBlockDiagStarAlgHom (rightCosetProdEquiv H)).commutes c)
  map_star' b := Subtype.ext (map_star _ b.1)

/-- Action of `subgroupToReducedGroupCStar H` on generators: $\iota_H(\lambda^H_h) = \lambda^G_h$.
-/
@[simp, grind =]
theorem subgroupToReducedGroupCStar_leftRegular {G : Type*} [Group G] (H : Subgroup G) (h : H) :
    subgroupToReducedGroupCStar H (leftRegular H h) = leftRegular G h.1 :=
  Subtype.ext (lpBlockDiag_leftRegularCLM H h)

/-- The canonical subgroup inclusion $C^*_r(H) \to C^*_r(G)$ is isometric. -/
theorem norm_subgroupToReducedGroupCStar {G : Type*} [Group G] (H : Subgroup G)
    (b : ReducedGroupCStar H) : ‖subgroupToReducedGroupCStar H b‖ = ‖b‖ := by
  have _ : Nonempty (Quotient (QuotientGroup.rightRel H)) :=
    ⟨Quotient.mk (QuotientGroup.rightRel H) 1⟩
  exact norm_lpBlockDiagStarAlgHom (rightCosetProdEquiv H) b.1

/-- The canonical subgroup inclusion $C^*_r(H) \to C^*_r(G)$ is injective. -/
theorem subgroupToReducedGroupCStar_injective {G : Type*} [Group G] (H : Subgroup G) :
    Function.Injective (subgroupToReducedGroupCStar H) := fun b₁ b₂ h ↦
  sub_eq_zero.mp (norm_eq_zero.mp (by
    rw [← norm_subgroupToReducedGroupCStar H (b₁ - b₂), map_sub, h, sub_self, norm_zero]))

/-- The canonical subgroup inclusion $C^*_r(H) \to C^*_r(G)$ is continuous. -/
theorem continuous_subgroupToReducedGroupCStar {G : Type*} [Group G] (H : Subgroup G) :
    Continuous (subgroupToReducedGroupCStar H) :=
  AddMonoidHomClass.continuous_of_bound (subgroupToReducedGroupCStar H) 1 fun b ↦ by
    rw [one_mul, norm_subgroupToReducedGroupCStar]

end SubgroupInclusion

/-! ### Canonical Subgroup Conditional Expectation $E_H : C^*_r(G) \to C^*_r(H)$ -/

section SubgroupConditionalExpectation

private lemma adjoin_leftRegularCLM_subset_span (G : Type*) [Group G] :
    (StarAlgebra.adjoin ℂ (Set.range (leftRegularCLM G)) :
      Set (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)) ⊆
      Submodule.span ℂ (Set.range (leftRegularCLM G)) := by
  let S : StarSubalgebra ℂ (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :=
    { carrier := Submodule.span ℂ (Set.range (leftRegularCLM G))
      add_mem' := Submodule.add_mem _
      one_mem' := Submodule.subset_span ⟨1, leftRegularCLM_one G⟩
      mul_mem' := fun {a b} ha hb ↦ by
        refine Submodule.span_induction (fun _ ⟨g, hg⟩ ↦ ?_) (by simp)
          (fun u v _ _ hu hv ↦ by rw [add_mul]; exact Submodule.add_mem _ hu hv)
          (fun c u _ hu ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu) ha
        subst hg
        refine Submodule.span_induction (fun _ ⟨k, hk⟩ ↦ ?_) (by simp)
          (fun u v _ _ hu hv ↦ by rw [mul_add]; exact Submodule.add_mem _ hu hv)
          (fun c u _ hu ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu) hb
        subst hk; exact leftRegularCLM_mul g k ▸ Submodule.subset_span ⟨g * k, rfl⟩
      algebraMap_mem' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨1, leftRegularCLM_one G⟩)
      star_mem' := fun {a} ha ↦ by
        refine Submodule.span_induction (fun _ ⟨g, hg⟩ ↦ ?_) (by simp)
          (fun u v _ _ hu hv ↦ by rw [star_add]; exact Submodule.add_mem _ hu hv)
          (fun c u _ hu ↦ by rw [star_smul]; exact Submodule.smul_mem _ (star c) hu) ha
        subst hg; rw [star_leftRegularCLM]; exact Submodule.subset_span ⟨g⁻¹, rfl⟩ }
  exact StarAlgebra.adjoin_le (S := S) (fun _ hx ↦ Submodule.subset_span hx)

private lemma denseRange_groupAlgebraToReducedGroupCStar (G : Type*) [Group G] :
    DenseRange (groupAlgebraToReducedGroupCStar G) := by
  rw [denseRange_iff_closure_range]
  refine Set.eq_univ_of_forall fun ⟨T₀, hT₀⟩ ↦ ?_
  change T₀ ∈ (reducedGroupCStarSubalgebra G :
    Set (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)) at hT₀
  rw [reducedGroupCStarSubalgebra_def, StarSubalgebra.topologicalClosure_coe] at hT₀
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨T, hT, hdist⟩ := Metric.mem_closure_iff.mp hT₀ ε hε
  obtain ⟨p, hp⟩ : ∃ p : MonoidAlgebra ℂ G, groupAlgebraToLeftRegular G p = T :=
    Submodule.span_induction (fun _ ⟨g, hg⟩ ↦ ⟨MonoidAlgebra.single g 1, by simp [hg]⟩)
      ⟨0, map_zero _⟩ (fun _ _ _ _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ ↦ ⟨p₁ + p₂, by rw [map_add, hp₁, hp₂]⟩)
      (fun c _ _ ⟨p, hp⟩ ↦ ⟨c • p, by rw [map_smul, hp]⟩)
      (adjoin_leftRegularCLM_subset_span G hT)
  refine ⟨groupAlgebraToReducedGroupCStar G p, ⟨p, rfl⟩, ?_⟩
  change dist T₀ (groupAlgebraToReducedGroupCStar G p).1 < ε
  rwa [coe_groupAlgebraToReducedGroupCStar, hp]

private lemma memℓp_extend_subgroup {G : Type*} [Group G] (H : Subgroup G)
    (η : lp (fun _ : H ↦ ℂ) 2) :
    Memℓp (Function.extend Subtype.val (fun h : H ↦ η h) (0 : G → ℂ)) 2 := by
  refine (memℓp_gen_iff (by norm_num)).mpr ?_
  have hfun : (fun g : G ↦ ‖Function.extend Subtype.val (fun h : H ↦ η h) (0 : G → ℂ) g‖ ^
      (2 : ENNReal).toReal) =
      Function.extend Subtype.val (fun h : H ↦ ‖η h‖ ^ (2 : ENNReal).toReal) (0 : G → ℝ) := by
    ext g
    by_cases hg : ∃ h : H, h.1 = g
    · obtain ⟨h, rfl⟩ := hg; simp only [Subtype.val_injective.extend_apply]
    · simp only [Function.extend_apply' _ _ _ hg, Pi.zero_apply, norm_zero,
        ENNReal.toReal_ofNat]; simp
  rw [hfun]
  exact (summable_extend_zero Subtype.val_injective).mpr ((lp.memℓp η).summable (by norm_num))

/-- Isometric extension-by-zero linear map $\ell^2(H) \to \ell^2(G)$ for a subgroup $H \le G$. -/
noncomputable def subgroupL2Inclusion {G : Type*} [Group G] (H : Subgroup G) :
    lp (fun _ : H ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : G ↦ ℂ) 2 where
  toFun η := ⟨Function.extend Subtype.val (fun h : H ↦ η h) (0 : G → ℂ), memℓp_extend_subgroup H η⟩
  map_add' η₁ η₂ := Subtype.ext (funext fun g ↦ by
    by_cases hg : ∃ h : H, h.1 = g
    · obtain ⟨h, rfl⟩ := hg
      change Function.extend Subtype.val (fun h : H ↦ (η₁ + η₂) h) (0 : G → ℂ) h.1 =
        Function.extend Subtype.val (fun h : H ↦ η₁ h) (0 : G → ℂ) h.1 +
          Function.extend Subtype.val (fun h : H ↦ η₂ h) (0 : G → ℂ) h.1
      simp only [Subtype.val_injective.extend_apply, lp.coeFn_add, Pi.add_apply]
    · change Function.extend Subtype.val (fun h : H ↦ (η₁ + η₂) h) (0 : G → ℂ) g =
        Function.extend Subtype.val (fun h : H ↦ η₁ h) (0 : G → ℂ) g +
          Function.extend Subtype.val (fun h : H ↦ η₂ h) (0 : G → ℂ) g
      simp only [Function.extend_apply' _ _ _ hg, Pi.zero_apply, add_zero])
  map_smul' c η := Subtype.ext (funext fun g ↦ by
    by_cases hg : ∃ h : H, h.1 = g
    · obtain ⟨h, rfl⟩ := hg
      change Function.extend Subtype.val (fun h : H ↦ (c • η) h) (0 : G → ℂ) h.1 =
        c • Function.extend Subtype.val (fun h : H ↦ η h) (0 : G → ℂ) h.1
      simp only [Subtype.val_injective.extend_apply, lp.coeFn_smul, Pi.smul_apply]
    · change Function.extend Subtype.val (fun h : H ↦ (c • η) h) (0 : G → ℂ) g =
        c • Function.extend Subtype.val (fun h : H ↦ η h) (0 : G → ℂ) g
      simp only [Function.extend_apply' _ _ _ hg, Pi.zero_apply, smul_zero])
  norm_map' η := by
    let v : lp (fun _ : G ↦ ℂ) 2 :=
      ⟨Function.extend Subtype.val (fun h : H ↦ η h) (0 : G → ℂ), memℓp_extend_subgroup H η⟩
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num : (2 : ℕ) ≠ 0)).mp ?_
    change ‖v‖ ^ 2 = ‖η‖ ^ 2
    rw [lp_norm_sq_eq_tsum v, lp_norm_sq_eq_tsum η]
    have hfun : (fun g : G ↦ ‖v g‖ ^ 2) =
        Function.extend Subtype.val (fun h : H ↦ ‖η h‖ ^ 2) (0 : G → ℝ) := by
      ext g
      by_cases hg : ∃ h : H, h.1 = g
      · obtain ⟨h, rfl⟩ := hg
        change ‖Function.extend Subtype.val (fun h : H ↦ η h) (0 : G → ℂ) h.1‖ ^ 2 = _
        simp only [Subtype.val_injective.extend_apply]
      · change ‖Function.extend Subtype.val (fun h : H ↦ η h) (0 : G → ℂ) g‖ ^ 2 = _
        simp only [Function.extend_apply' _ _ _ hg, Pi.zero_apply, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [hfun, tsum_extend_zero Subtype.val_injective]

/-- Evaluation of `subgroupL2Inclusion H η` on $h \in H$ equals $\eta(h)$. -/
@[simp, grind =]
lemma subgroupL2Inclusion_apply_mem {G : Type*} [Group G] (H : Subgroup G)
    (η : lp (fun _ : H ↦ ℂ) 2) (h : H) :
    subgroupL2Inclusion H η h.1 = η h :=
  Subtype.val_injective.extend_apply _ (0 : G → ℂ) h

/-- Evaluation of `subgroupL2Inclusion H η` outside $H$ equals $0$. -/
@[simp]
lemma subgroupL2Inclusion_apply_notMem {G : Type*} [Group G] (H : Subgroup G)
    (η : lp (fun _ : H ↦ ℂ) 2) {g : G} (hg : g ∉ H) :
    subgroupL2Inclusion H η g = 0 :=
  Function.extend_apply' _ _ _ fun ⟨h, hh⟩ ↦ hg (hh ▸ h.2)

private noncomputable def subgroupL2Proj {G : Type*} [Group G] (H : Subgroup G) :
    lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : H ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun h : H ↦ f h.1, (memℓp_gen_iff (by norm_num)).mpr
        (((lp.memℓp f).summable (by norm_num)).comp_injective Subtype.val_injective)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun f ↦ by
      rw [one_mul]
      refine le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (norm_nonneg f) ?_
      change ‖(⟨fun h : H ↦ f h.1, _⟩ : lp (fun _ : H ↦ ℂ) 2)‖ ^ 2 ≤ ‖f‖ ^ 2
      rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum,
        ← tsum_extend_zero Subtype.val_injective (fun h : H ↦ ‖f h.1‖ ^ 2)]
      refine Summable.tsum_le_tsum (fun g ↦ ?_)
        ((summable_extend_zero Subtype.val_injective).mpr
          ((summable_lp_norm_sq f).comp_injective Subtype.val_injective))
        (summable_lp_norm_sq f)
      by_cases hg : ∃ h : H, h.1 = g
      · obtain ⟨h, rfl⟩ := hg; rw [Subtype.val_injective.extend_apply]
      · rw [Function.extend_apply' _ _ _ hg]; exact sq_nonneg _

private lemma subgroupL2Proj_apply {G : Type*} [Group G] (H : Subgroup G)
    (f : lp (fun _ : G ↦ ℂ) 2) (h : H) : subgroupL2Proj H f h = f h.1 := rfl

private lemma adjoint_subgroupL2Inclusion {G : Type*} [Group G] (H : Subgroup G) :
    (subgroupL2Inclusion H).toContinuousLinearMap.adjoint = subgroupL2Proj H := by
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun η ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hfun : (fun g : G ↦ ⟪(subgroupL2Inclusion H).toContinuousLinearMap η g, f g⟫_ℂ) =
      Function.extend Subtype.val (fun h : H ↦ ⟪η h, subgroupL2Proj H f h⟫_ℂ) (0 : G → ℂ) := by
    ext g
    by_cases hg : g ∈ H
    · let h : H := ⟨g, hg⟩
      change ⟪subgroupL2Inclusion H η h.1, f h.1⟫_ℂ =
        Function.extend Subtype.val (fun k : H ↦ ⟪η k, subgroupL2Proj H f k⟫_ℂ) (0 : G → ℂ) h.1
      rw [subgroupL2Inclusion_apply_mem, Subtype.val_injective.extend_apply, subgroupL2Proj_apply]
    · change ⟪subgroupL2Inclusion H η g, f g⟫_ℂ = _
      rw [subgroupL2Inclusion_apply_notMem H η hg, inner_zero_left]
      symm; exact Function.extend_apply' _ _ _ fun ⟨h, hh⟩ ↦ hg (hh ▸ h.2)
  rw [hfun, tsum_extend_zero Subtype.val_injective]

private noncomputable def subgroupCompression {G : Type*} [Group G] (H : Subgroup G) :
    (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) →L[ℂ]
      (lp (fun _ : H ↦ ℂ) 2 →L[ℂ] lp (fun _ : H ↦ ℂ) 2) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦
        (subgroupL2Proj H).comp (T.comp (subgroupL2Inclusion H).toContinuousLinearMap)
      map_add' := fun _ _ ↦ by ext η h; rfl
      map_smul' := fun _ _ ↦ by ext η h; rfl }
    1
    fun T ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun η ↦ ?_
      have hp : ‖subgroupL2Proj H‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
      calc
        ‖subgroupL2Proj H (T (subgroupL2Inclusion H η))‖
            ≤ ‖subgroupL2Proj H‖ * ‖T (subgroupL2Inclusion H η)‖ := (subgroupL2Proj H).le_opNorm _
        _ ≤ 1 * ‖T (subgroupL2Inclusion H η)‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg _)
        _ = ‖T (subgroupL2Inclusion H η)‖ := one_mul _
        _ ≤ ‖T‖ * ‖subgroupL2Inclusion H η‖ := T.le_opNorm _
        _ = ‖T‖ * ‖η‖ := by rw [(subgroupL2Inclusion H).norm_map]

private lemma subgroupCompression_apply {G : Type*} [Group G] (H : Subgroup G)
    (T : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :
    subgroupCompression H T =
      (subgroupL2Proj H).comp (T.comp (subgroupL2Inclusion H).toContinuousLinearMap) := rfl

private lemma subgroupCompression_one {G : Type*} [Group G] (H : Subgroup G) :
    subgroupCompression H 1 = 1 := by
  ext η h; change subgroupL2Proj H (subgroupL2Inclusion H η) h = η h
  rw [subgroupL2Proj_apply, subgroupL2Inclusion_apply_mem]

private lemma subgroupCompression_leftRegularCLM_of_mem {G : Type*} [Group G] (H : Subgroup G)
    {g : G} (hg : g ∈ H) :
    subgroupCompression H (leftRegularCLM G g) = leftRegularCLM H ⟨g, hg⟩ := by
  ext η k
  change subgroupL2Inclusion H η (g⁻¹ * k.1) = η (⟨g, hg⟩⁻¹ * k)
  have hmem : g⁻¹ * k.1 ∈ H := H.mul_mem (H.inv_mem hg) k.2
  have heq : (⟨g⁻¹ * k.1, hmem⟩ : H) = ⟨g, hg⟩⁻¹ * k := Subtype.ext rfl
  rw [← heq]; exact subgroupL2Inclusion_apply_mem H η ⟨g⁻¹ * k.1, hmem⟩

private lemma subgroupCompression_leftRegularCLM_of_notMem {G : Type*} [Group G] (H : Subgroup G)
    {g : G} (hg : g ∉ H) : subgroupCompression H (leftRegularCLM G g) = 0 := by
  ext η k; change subgroupL2Inclusion H η (g⁻¹ * k.1) = 0
  have hnot : g⁻¹ * k.1 ∉ H := fun hm ↦ hg (by
    have hg' : g = k.1 * (g⁻¹ * k.1)⁻¹ := by group
    exact hg' ▸ H.mul_mem k.2 (H.inv_mem hm))
  exact subgroupL2Inclusion_apply_notMem H η hnot

private lemma subgroupCompression_mem_reducedGroupCStarSubalgebra {G : Type*} [Group G]
    (H : Subgroup G) (x : ReducedGroupCStar G) :
    subgroupCompression H x.1 ∈ reducedGroupCStarSubalgebra H := by
  obtain ⟨T₀, hT₀⟩ := x
  change T₀ ∈ (reducedGroupCStarSubalgebra G :
    Set (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)) at hT₀
  rw [reducedGroupCStarSubalgebra_def, StarSubalgebra.topologicalClosure_coe] at hT₀
  have hcl : IsClosed ((subgroupCompression H) ⁻¹' (reducedGroupCStarSubalgebra H :
      Set (lp (fun _ : H ↦ ℂ) 2 →L[ℂ] lp (fun _ : H ↦ ℂ) 2))) :=
    (instIsClosedReducedGroupCStarSubalgebra H).preimage (subgroupCompression H).continuous
  refine closure_minimal (fun T hT ↦ ?_) hcl hT₀
  refine Submodule.span_induction (fun _ ⟨g, hg⟩ ↦ ?_) (by simp [zero_mem])
    (fun _ _ _ _ hu hv ↦ by
      change subgroupCompression H (_ + _) ∈ reducedGroupCStarSubalgebra H
      rw [map_add]; exact add_mem hu hv)
    (fun c _ _ hu ↦ by
      change subgroupCompression H (c • _) ∈ reducedGroupCStarSubalgebra H
      rw [map_smul]; exact StarSubalgebra.smul_mem (reducedGroupCStarSubalgebra H) hu c)
    (adjoin_leftRegularCLM_subset_span G hT)
  subst hg; change subgroupCompression H (leftRegularCLM G g) ∈ reducedGroupCStarSubalgebra H
  by_cases hg : g ∈ H
  · rw [subgroupCompression_leftRegularCLM_of_mem H hg]
    exact leftRegularCLM_mem_reducedGroupCStarSubalgebra (⟨g, hg⟩ : H)
  · rw [subgroupCompression_leftRegularCLM_of_notMem H hg]; exact zero_mem _

private lemma subgroupL2Inclusion_leftRegular {G : Type*} [Group G] (H : Subgroup G) (h : H)
    (η : lp (fun _ : H ↦ ℂ) 2) :
    subgroupL2Inclusion H (leftRegularCLM H h η) =
      leftRegularCLM G h.1 (subgroupL2Inclusion H η) := by
  ext g
  by_cases hg : g ∈ H
  · let k : H := ⟨g, hg⟩
    change subgroupL2Inclusion H (leftRegularCLM H h η) k.1 = subgroupL2Inclusion H η (h.1⁻¹ * k.1)
    have hk : h.1⁻¹ * k.1 ∈ H := H.mul_mem (H.inv_mem h.2) k.2
    rw [subgroupL2Inclusion_apply_mem]
    change η (h⁻¹ * k) = subgroupL2Inclusion H η (⟨h.1⁻¹ * k.1, hk⟩ : H).1
    rw [subgroupL2Inclusion_apply_mem]; rfl
  · have hnot : h.1⁻¹ * g ∉ H := fun hm ↦ hg (by simpa using H.mul_mem h.2 hm)
    rw [subgroupL2Inclusion_apply_notMem H _ hg, leftRegularCLM_apply,
      subgroupL2Inclusion_apply_notMem H _ hnot]

private lemma subgroupL2Proj_leftRegular {G : Type*} [Group G] (H : Subgroup G) (h : H)
    (f : lp (fun _ : G ↦ ℂ) 2) :
    subgroupL2Proj H (leftRegularCLM G h.1 f) = leftRegularCLM H h (subgroupL2Proj H f) := by
  ext k; rfl

private lemma denseRange_induction_monoidAlgebra {G : Type*} [Group G]
    (P : ReducedGroupCStar G → Prop) (hclosed : IsClosed {y | P y}) (h0 : P 0)
    (hadd : ∀ p₁ p₂ : MonoidAlgebra ℂ G,
      P (groupAlgebraToReducedGroupCStar G p₁) → P (groupAlgebraToReducedGroupCStar G p₂) →
        P (groupAlgebraToReducedGroupCStar G (p₁ + p₂)))
    (hsingle : ∀ (g : G) (c : ℂ), P (c • leftRegular G g)) (b : ReducedGroupCStar G) : P b := by
  refine (denseRange_groupAlgebraToReducedGroupCStar G).induction_on b hclosed fun p ↦ ?_
  refine MonoidAlgebra.induction_linear p ?_ hadd fun g c ↦ ?_
  · rw [map_zero]; exact h0
  · rw [groupAlgebraToReducedGroupCStar_single]; exact hsingle g c

private lemma subgroupL2Inclusion_mul {G : Type*} [Group G] (H : Subgroup G)
    (b : ReducedGroupCStar H) (η : lp (fun _ : H ↦ ℂ) 2) :
    subgroupL2Inclusion H (b.1 η) =
      (subgroupToReducedGroupCStar H b).1 (subgroupL2Inclusion H η) := by
  refine denseRange_induction_monoidAlgebra
    (fun y ↦ subgroupL2Inclusion H (y.1 η) =
      (subgroupToReducedGroupCStar H y).1 (subgroupL2Inclusion H η))
    (isClosed_eq ((subgroupL2Inclusion H).continuous.comp
        ((ContinuousLinearMap.apply ℂ _ η).continuous.comp continuous_subtype_val))
      ((ContinuousLinearMap.apply ℂ _ (subgroupL2Inclusion H η)).continuous.comp
        (continuous_subtype_val.comp (continuous_subgroupToReducedGroupCStar H))))
    (by simp) (fun p₁ p₂ hp₁ hp₂ ↦ by
      rw [map_add (groupAlgebraToReducedGroupCStar H), map_add (subgroupToReducedGroupCStar H)]
      change subgroupL2Inclusion H
          (((groupAlgebraToReducedGroupCStar H p₁).1 +
            (groupAlgebraToReducedGroupCStar H p₂).1) η) =
        ((subgroupToReducedGroupCStar H (groupAlgebraToReducedGroupCStar H p₁)).1 +
          (subgroupToReducedGroupCStar H (groupAlgebraToReducedGroupCStar H p₂)).1)
          (subgroupL2Inclusion H η)
      rw [add_apply, add_apply, map_add (subgroupL2Inclusion H), hp₁, hp₂])
    (fun h c ↦ by
      rw [map_smul, subgroupToReducedGroupCStar_leftRegular]
      change subgroupL2Inclusion H (c • leftRegularCLM H h η) =
        c • leftRegularCLM G h.1 (subgroupL2Inclusion H η)
      rw [map_smul, subgroupL2Inclusion_leftRegular]) b

private lemma subgroupL2Proj_mul {G : Type*} [Group G] (H : Subgroup G)
    (b : ReducedGroupCStar H) (f : lp (fun _ : G ↦ ℂ) 2) :
    subgroupL2Proj H ((subgroupToReducedGroupCStar H b).1 f) = b.1 (subgroupL2Proj H f) := by
  refine denseRange_induction_monoidAlgebra
    (fun y ↦ subgroupL2Proj H ((subgroupToReducedGroupCStar H y).1 f) = y.1 (subgroupL2Proj H f))
    (isClosed_eq ((subgroupL2Proj H).continuous.comp
        ((ContinuousLinearMap.apply ℂ _ f).continuous.comp
          (continuous_subtype_val.comp (continuous_subgroupToReducedGroupCStar H))))
      ((ContinuousLinearMap.apply ℂ _ (subgroupL2Proj H f)).continuous.comp continuous_subtype_val))
    (by simp) (fun p₁ p₂ hp₁ hp₂ ↦ by
      rw [map_add (groupAlgebraToReducedGroupCStar H), map_add (subgroupToReducedGroupCStar H)]
      change subgroupL2Proj H
          (((subgroupToReducedGroupCStar H (groupAlgebraToReducedGroupCStar H p₁)).1 +
            (subgroupToReducedGroupCStar H (groupAlgebraToReducedGroupCStar H p₂)).1) f) =
        ((groupAlgebraToReducedGroupCStar H p₁).1 +
          (groupAlgebraToReducedGroupCStar H p₂).1) (subgroupL2Proj H f)
      rw [add_apply, add_apply, map_add (subgroupL2Proj H), hp₁, hp₂])
    (fun h c ↦ by
      rw [map_smul, subgroupToReducedGroupCStar_leftRegular]
      change subgroupL2Proj H (c • leftRegularCLM G h.1 f) =
        c • leftRegularCLM H h (subgroupL2Proj H f)
      rw [map_smul, subgroupL2Proj_leftRegular]) b

/-- Canonical faithful trace-preserving $C^*$-conditional expectation
$E_H : C^*_r(G) \to C^*_r(H)$ along `subgroupToReducedGroupCStar H`, induced by orthogonal
compression $\ell^2(H) \hookrightarrow \ell^2(G) \twoheadrightarrow \ell^2(H)$. -/
noncomputable def subgroupConditionalExpectation {G : Type*} [Group G] (H : Subgroup G) :
    CStarConditionalExpectation (subgroupToReducedGroupCStar H) where
  toPositiveLinearMap := PositiveLinearMap.mk₀
    { toFun := fun x ↦ ⟨subgroupCompression H x.1,
        subgroupCompression_mem_reducedGroupCStarSubalgebra H x⟩
      map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add (subgroupCompression H) x₁.1 x₂.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul (subgroupCompression H) c x.1) }
    fun x hx ↦ by
      have hpos : x.1.IsPositive :=
        ContinuousLinearMap.nonneg_iff_isPositive.mp (Subtype.coe_le_coe.mpr hx)
      have hcomp : (subgroupCompression H x.1).IsPositive := by
        rw [subgroupCompression_apply, ← adjoint_subgroupL2Inclusion H]
        exact hpos.adjoint_conj (subgroupL2Inclusion H).toContinuousLinearMap
      exact Subtype.coe_le_coe.mp (ContinuousLinearMap.nonneg_iff_isPositive.mpr hcomp)
  map_one' := Subtype.ext (subgroupCompression_one H)
  map_mul_left' b a := Subtype.ext (by
    ext η k
    change subgroupL2Proj H ((subgroupToReducedGroupCStar H b).1
        (a.1 (subgroupL2Inclusion H η))) k =
      b.1 (subgroupL2Proj H (a.1 (subgroupL2Inclusion H η))) k
    rw [subgroupL2Proj_mul])
  map_mul_right' a b := Subtype.ext (by
    ext η k
    change subgroupL2Proj H (a.1 ((subgroupToReducedGroupCStar H b).1
        (subgroupL2Inclusion H η))) k =
      subgroupL2Proj H (a.1 (subgroupL2Inclusion H (b.1 η))) k
    rw [subgroupL2Inclusion_mul])

/-- Pointwise evaluation of `(subgroupConditionalExpectation H x)` on $\ell^2(H)$. -/
@[simp, grind =]
theorem subgroupConditionalExpectation_apply {G : Type*} [Group G] (H : Subgroup G)
    (x : ReducedGroupCStar G) (η : lp (fun _ : H ↦ ℂ) 2) (h : H) :
    (subgroupConditionalExpectation H x).1 η h = x.1 (subgroupL2Inclusion H η) h.1 := by
  change subgroupL2Proj H (x.1 (subgroupL2Inclusion H η)) h = x.1 (subgroupL2Inclusion H η) h.1; rfl

/-- The $\ell^2$-inclusion sends $\delta_1^H$ to $\delta_1^G$. -/
@[simp]
lemma subgroupL2Inclusion_ell2Basis_one {G : Type*} [Group G] (H : Subgroup G) :
    subgroupL2Inclusion H (ell2Basis H 1) = ell2Basis G 1 := by
  ext g
  by_cases hg : g = 1
  · subst hg; change subgroupL2Inclusion H (ell2Basis H 1) (1 : H).1 = ell2Basis G 1 1
    rw [subgroupL2Inclusion_apply_mem, ell2Basis_apply_self, ell2Basis_apply_self]
  · by_cases hm : g ∈ H
    · let h : H := ⟨g, hm⟩
      change subgroupL2Inclusion H (ell2Basis H 1) h.1 = ell2Basis G 1 g
      rw [subgroupL2Inclusion_apply_mem,
        ell2Basis_apply_of_ne (fun h1 ↦ hg (congrArg Subtype.val h1)), ell2Basis_apply_of_ne hg]
    · rw [subgroupL2Inclusion_apply_notMem H _ hm, ell2Basis_apply_of_ne hg]

/-- Evaluating `(subgroupConditionalExpectation H x)` on $\delta_1^H$ restricts `x.1 δ_1^G` to
$H$. -/
theorem subgroupConditionalExpectation_apply_ell2Basis_one {G : Type*} [Group G] (H : Subgroup G)
    (x : ReducedGroupCStar G) (h : H) :
    (subgroupConditionalExpectation H x).1 (ell2Basis H 1) h = x.1 (ell2Basis G 1) h.1 := by
  rw [subgroupConditionalExpectation_apply, subgroupL2Inclusion_ell2Basis_one]

/-- Evaluating `(subgroupToReducedGroupCStar H b)` on $\delta_1^G$ agrees with extending
`b.1 δ_1^H` by zero off $H$. -/
theorem subgroupToReducedGroupCStar_apply_ell2Basis_one {G : Type*} [Group G] (H : Subgroup G)
    (b : ReducedGroupCStar H) :
    (subgroupToReducedGroupCStar H b).1 (ell2Basis G 1) =
      subgroupL2Inclusion H (b.1 (ell2Basis H 1)) := by
  rw [← subgroupL2Inclusion_ell2Basis_one H, ← subgroupL2Inclusion_mul]

/-- The subgroup conditional expectation preserves the canonical group trace:
$\tau_H(E_H(x)) = \tau_G(x)$. -/
@[simp, grind =]
theorem canonicalGroupTrace_subgroupConditionalExpectation {G : Type*} [Group G] (H : Subgroup G)
    (x : ReducedGroupCStar G) :
    canonicalGroupTrace H (subgroupConditionalExpectation H x) = canonicalGroupTrace G x := by
  rw [canonicalGroupTrace_apply, canonicalGroupTrace_apply, inner_ell2Basis_left,
    inner_ell2Basis_left]
  exact subgroupConditionalExpectation_apply_ell2Basis_one H x 1

/-- The subgroup inclusion preserves the canonical group trace:
$\tau_G(\iota_H(b)) = \tau_H(b)$. -/
@[simp, grind =]
theorem canonicalGroupTrace_subgroupToReducedGroupCStar {G : Type*} [Group G] (H : Subgroup G)
    (b : ReducedGroupCStar H) :
    canonicalGroupTrace G (subgroupToReducedGroupCStar H b) = canonicalGroupTrace H b := by
  have h := canonicalGroupTrace_subgroupConditionalExpectation H (subgroupToReducedGroupCStar H b)
  rw [CStarConditionalExpectation.map_inclusion] at h; exact h.symm

/-- `subgroupConditionalExpectation H` is $\tau_G$-preserving. -/
theorem isTracePreserving_subgroupConditionalExpectation {G : Type*} [Group G] (H : Subgroup G) :
    (subgroupConditionalExpectation H).IsTracePreserving (canonicalGroupTracePositive G) :=
  fun x ↦ by
    simp only [canonicalGroupTracePositive_apply, canonicalGroupTrace_subgroupToReducedGroupCStar,
      canonicalGroupTrace_subgroupConditionalExpectation]

/-- Faithfulness of `subgroupConditionalExpectation H`:
$E_H(x^* x) = 0 \iff x = 0$. -/
@[simp, grind =]
theorem subgroupConditionalExpectation_star_mul_self_eq_zero_iff {G : Type*} [Group G]
    (H : Subgroup G) (x : ReducedGroupCStar G) :
    subgroupConditionalExpectation H (star x * x) = 0 ↔ x = 0 :=
  (isTracePreserving_subgroupConditionalExpectation H).map_star_mul_self_eq_zero_iff
    (isFaithful_canonicalGroupTracePositive G) x

/-- Action of `subgroupConditionalExpectation H` on left regular generators inside $H$. -/
@[simp]
theorem subgroupConditionalExpectation_leftRegular_of_mem {G : Type*} [Group G] (H : Subgroup G)
    {g : G} (hg : g ∈ H) :
    subgroupConditionalExpectation H (leftRegular G g) = leftRegular H ⟨g, hg⟩ :=
  Subtype.ext (subgroupCompression_leftRegularCLM_of_mem H hg)

/-- Action of `subgroupConditionalExpectation H` on left regular generators outside $H$. -/
@[simp]
theorem subgroupConditionalExpectation_leftRegular_of_notMem {G : Type*} [Group G] (H : Subgroup G)
    {g : G} (hg : g ∉ H) :
    subgroupConditionalExpectation H (leftRegular G g) = 0 :=
  Subtype.ext (subgroupCompression_leftRegularCLM_of_notMem H hg)

end SubgroupConditionalExpectation

/-! ### Lamplighter Group Sharpness Counterexample -/

section LamplighterSharpness

/-- Normal subgroup $\bigoplus_{\mathbb{Z}} \mathbb{Z}/2\mathbb{Z}$ (written multiplicatively) of
the lamplighter group. -/
abbrev LamplighterNormal : Type := Multiplicative (ℤ →₀ ZMod 2)

/-- Shift automorphism $(k \cdot f)(i) = f(i - k)$ on $\mathbb{Z} \to_0 \mathbb{Z}/2\mathbb{Z}$. -/
noncomputable def lamplighterShiftAdd (k : ℤ) : (ℤ →₀ ZMod 2) ≃+ (ℤ →₀ ZMod 2) where
  toFun := Finsupp.equivMapDomain (Equiv.addRight k)
  invFun := Finsupp.equivMapDomain (Equiv.addRight (-k))
  left_inv f := by ext i; simp [add_assoc]
  right_inv f := by ext i; simp [add_assoc]
  map_add' f g := by ext i; simp

/-- Pointwise formula $(k \cdot f)(i) = f(i - k)$ for `lamplighterShiftAdd`. -/
@[simp, grind =]
lemma lamplighterShiftAdd_apply (k : ℤ) (f : ℤ →₀ ZMod 2) (i : ℤ) :
    lamplighterShiftAdd k f i = f (i - k) := by rfl

private lemma lamplighterShiftAdd_zero (f : ℤ →₀ ZMod 2) :
    lamplighterShiftAdd 0 f = f := by ext i; simp

private lemma lamplighterShiftAdd_add (k₁ k₂ : ℤ) (f : ℤ →₀ ZMod 2) :
    lamplighterShiftAdd (k₁ + k₂) f = lamplighterShiftAdd k₁ (lamplighterShiftAdd k₂ f) := by
  ext i; simp [sub_sub]

private lemma lamplighterShiftAdd_eq_self_iff {k : ℤ} {f : ℤ →₀ ZMod 2} (hf : f ≠ 0) :
    lamplighterShiftAdd k f = f ↔ k = 0 := by
  refine ⟨fun h ↦ ?_, fun hk ↦ hk ▸ lamplighterShiftAdd_zero f⟩
  have hne : f.support.Nonempty := Finsupp.support_nonempty_iff.mpr hf
  let m : ℤ := f.support.max' hne
  have hm := Finset.max'_mem f.support hne
  have h1 : m + k ∈ f.support := by
    rw [← h, Finsupp.mem_support_iff, lamplighterShiftAdd_apply, add_sub_cancel_right]
    exact Finsupp.mem_support_iff.mp hm
  have h2 : m - k ∈ f.support := by
    rw [Finsupp.mem_support_iff, ← lamplighterShiftAdd_apply k f m, h]
    exact Finsupp.mem_support_iff.mp hm
  have hle1 := Finset.le_max' f.support (m + k) h1
  have hle2 := Finset.le_max' f.support (m - k) h2
  omega

/-- Shift automorphism action `lamplighterShift : Multiplicative ℤ →* MulAut LamplighterNormal`
defined by `(shift k f)(i) = f(i - k)`. -/
noncomputable def lamplighterShift : Multiplicative ℤ →* MulAut LamplighterNormal where
  toFun k :=
    { toFun := fun x ↦
        Multiplicative.ofAdd (lamplighterShiftAdd (Multiplicative.toAdd k) (Multiplicative.toAdd x))
      invFun := fun x ↦
        Multiplicative.ofAdd
          (lamplighterShiftAdd (-Multiplicative.toAdd k) (Multiplicative.toAdd x))
      left_inv x := Multiplicative.toAdd.injective
        (by simp [← lamplighterShiftAdd_add, lamplighterShiftAdd_zero])
      right_inv x := Multiplicative.toAdd.injective
        (by simp [← lamplighterShiftAdd_add, lamplighterShiftAdd_zero])
      map_mul' x y := Multiplicative.toAdd.injective (by simp [toAdd_mul]) }
  map_one' := MulEquiv.ext fun x ↦ Multiplicative.toAdd.injective
    (by simp [lamplighterShiftAdd_zero])
  map_mul' k₁ k₂ := MulEquiv.ext fun x ↦ Multiplicative.toAdd.injective
    (by simp [toAdd_mul, lamplighterShiftAdd_add])

/-- Definitional formula for `lamplighterShift`. -/
lemma lamplighterShift_def (k : Multiplicative ℤ) (x : LamplighterNormal) :
    lamplighterShift k x =
      Multiplicative.ofAdd
        (lamplighterShiftAdd (Multiplicative.toAdd k) (Multiplicative.toAdd x)) := by rfl

/-- Additive evaluation formula for `lamplighterShift`. -/
@[simp, grind =]
lemma lamplighterShift_apply (k : Multiplicative ℤ) (x : LamplighterNormal) :
    Multiplicative.toAdd (lamplighterShift k x) =
      lamplighterShiftAdd (Multiplicative.toAdd k) (Multiplicative.toAdd x) := by rfl

/-- The lamplighter group $(\bigoplus_{\mathbb{Z}} \mathbb{Z}/2\mathbb{Z}) \rtimes \mathbb{Z}$. -/
abbrev LamplighterGroup : Type := LamplighterNormal ⋊[lamplighterShift] Multiplicative ℤ

/-- The canonical subgroup $\mathbb{Z} \le \mathrm{LamplighterGroup}$ given by the range of
`SemidirectProduct.inr`. -/
noncomputable def lamplighterH : Subgroup LamplighterGroup :=
  (SemidirectProduct.inr : Multiplicative ℤ →* LamplighterGroup).range

/-- Definitional unfolding of `lamplighterH`. -/
lemma lamplighterH_def :
    lamplighterH = (SemidirectProduct.inr : Multiplicative ℤ →* LamplighterGroup).range := by rfl

/-- Membership characterization for `lamplighterH`: $(f, k) \in \mathrm{lamplighterH} \iff f = 1$.
-/
@[simp, grind =]
lemma mem_lamplighterH_iff {g : LamplighterGroup} : g ∈ lamplighterH ↔ g.left = 1 := by
  rw [lamplighterH_def]
  refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ SemidirectProduct.left_inr k, fun h ↦ ⟨g.right, ?_⟩⟩
  ext <;> simp [h]

/-- Trivial relative commutant: any element of $C^*_r(\mathrm{LamplighterGroup})$ commuting with
`subgroupToReducedGroupCStar lamplighterH` lies in its range. -/
theorem lamplighter_centralizer_le (x : ReducedGroupCStar LamplighterGroup)
    (hx : ∀ b : ReducedGroupCStar lamplighterH,
      subgroupToReducedGroupCStar lamplighterH b * x =
        x * subgroupToReducedGroupCStar lamplighterH b) :
    x ∈ Set.range (subgroupToReducedGroupCStar lamplighterH) := by
  have hvanish : ∀ g : LamplighterGroup, g ∉ lamplighterH →
      x.1 (ell2Basis LamplighterGroup 1) g = 0 := fun g hg ↦ by
    let h : ℤ → lamplighterH := fun n ↦
      ⟨SemidirectProduct.inr (Multiplicative.ofAdd n), ⟨Multiplicative.ofAdd n, rfl⟩⟩
    have hinv : ∀ n : ℤ,
        x.1 (ell2Basis LamplighterGroup 1) ((h n).1 * g * (h n).1⁻¹) =
          x.1 (ell2Basis LamplighterGroup 1) g := fun n ↦ by
      have hcommL := congrArg Subtype.val (hx (leftRegular lamplighterH (h n)))
      rw [Subalgebra.coe_mul, Subalgebra.coe_mul, subgroupToReducedGroupCStar_leftRegular,
        coe_leftRegular] at hcommL
      have hL := DFunLike.congr_fun hcommL (ell2Basis LamplighterGroup 1)
      have hR := DFunLike.congr_fun (commute_reducedGroupCStar_rightRegularCLM x (h n).1⁻¹).eq
        (ell2Basis LamplighterGroup 1)
      change (leftRegularCLM LamplighterGroup (h n).1) (x.1 (ell2Basis LamplighterGroup 1)) =
        x.1 (leftRegularCLM LamplighterGroup (h n).1 (ell2Basis LamplighterGroup 1)) at hL
      change x.1 (rightRegularCLM LamplighterGroup (h n).1⁻¹ (ell2Basis LamplighterGroup 1)) =
        (rightRegularCLM LamplighterGroup (h n).1⁻¹) (x.1 (ell2Basis LamplighterGroup 1)) at hR
      rw [leftRegularCLM_ell2Basis, mul_one] at hL
      rw [rightRegularCLM_ell2Basis, one_mul, inv_inv] at hR
      have heval := congrArg (fun v : lp (fun _ : LamplighterGroup ↦ ℂ) 2 ↦ v ((h n).1 * g))
        (hL.trans hR)
      change (x.1 (ell2Basis LamplighterGroup 1)) ((h n).1⁻¹ * ((h n).1 * g)) =
        (x.1 (ell2Basis LamplighterGroup 1)) (((h n).1 * g) * (h n).1⁻¹) at heval
      rw [inv_mul_cancel_left] at heval; exact heval.symm
    have hinj : Function.Injective (fun n : ℤ ↦ (h n).1 * g * (h n).1⁻¹) := fun n₁ n₂ heq ↦ by
      have hleft := congrArg SemidirectProduct.left heq
      have hleft_eq : ∀ n : ℤ, ((h n).1 * g * (h n).1⁻¹).left =
          lamplighterShift (Multiplicative.ofAdd n) g.left := fun n ↦ by simp [h]
      rw [hleft_eq n₁, hleft_eq n₂] at hleft
      have hadd := congrArg Multiplicative.toAdd hleft
      rw [lamplighterShift_apply, lamplighterShift_apply, toAdd_ofAdd, toAdd_ofAdd] at hadd
      have hshift := congrArg (lamplighterShiftAdd (-n₂)) hadd
      rw [← lamplighterShiftAdd_add, ← lamplighterShiftAdd_add, neg_add_cancel,
        lamplighterShiftAdd_zero, ← sub_eq_neg_add] at hshift
      have hfne : Multiplicative.toAdd g.left ≠ 0 := fun h0 ↦ hg (mem_lamplighterH_iff.mpr
        (Multiplicative.toAdd.injective (h0.trans toAdd_one.symm)))
      have hn0 : n₁ - n₂ = 0 := (lamplighterShiftAdd_eq_self_iff hfne).mp hshift
      omega
    have hsum : Summable (fun _ : ℤ ↦ ‖x.1 (ell2Basis LamplighterGroup 1) g‖ ^ 2) := by
      refine ((summable_lp_norm_sq (x.1 (ell2Basis LamplighterGroup 1))).comp_injective
        hinj).congr fun n ↦ ?_
      change ‖x.1 (ell2Basis LamplighterGroup 1) ((h n).1 * g * (h n).1⁻¹)‖ ^ 2 = _
      rw [hinv n]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((summable_const_iff _).mp hsum))
  let b := subgroupConditionalExpectation lamplighterH x
  let y := x - subgroupToReducedGroupCStar lamplighterH b
  have hy_vec : y.1 (ell2Basis LamplighterGroup 1) = 0 := by
    ext g
    change (x.1 - (subgroupToReducedGroupCStar lamplighterH b).1)
      (ell2Basis LamplighterGroup 1) g = 0
    rw [sub_apply, lp.coeFn_sub, Pi.sub_apply, subgroupToReducedGroupCStar_apply_ell2Basis_one]
    by_cases hg : g ∈ lamplighterH
    · let k : lamplighterH := ⟨g, hg⟩
      change x.1 (ell2Basis LamplighterGroup 1) k.1 -
          subgroupL2Inclusion lamplighterH (b.1 (ell2Basis lamplighterH 1)) k.1 = 0
      rw [subgroupL2Inclusion_apply_mem,
        subgroupConditionalExpectation_apply_ell2Basis_one lamplighterH x k, sub_self]
    · rw [hvanish g hg, subgroupL2Inclusion_apply_notMem lamplighterH _ hg, sub_zero]
  have hy_tr : canonicalGroupTrace LamplighterGroup (star y * y) = 0 := by
    rw [canonicalGroupTrace_star_mul_self, hy_vec, norm_zero]; simp
  exact ⟨b, (sub_eq_zero.mp ((canonicalGroupTrace_star_mul_self_eq_zero_iff).mp hy_tr)).symm⟩

/-- Quotient group retraction `LamplighterGroup →* lamplighterH` sending `(f, k) ↦ (0, k)`. -/
noncomputable def lamplighterQuotient : LamplighterGroup →* lamplighterH where
  toFun g := ⟨SemidirectProduct.inr g.right, ⟨g.right, rfl⟩⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g₁ g₂ := Subtype.ext (by simp)

/-- `lamplighterQuotient` restricts to the identity on `lamplighterH`. -/
@[simp, grind =]
lemma lamplighterQuotient_coe (h : lamplighterH) : lamplighterQuotient h.1 = h := by
  apply Subtype.ext; have hl : h.1.left = 1 := mem_lamplighterH_iff.mp h.2
  change SemidirectProduct.inr h.1.right = h.1; ext <;> simp [hl]

/-- Underlying group element of `lamplighterQuotient g`. -/
@[simp, grind =]
lemma lamplighterQuotient_apply (g : LamplighterGroup) :
    (lamplighterQuotient g : LamplighterGroup) = SemidirectProduct.inr g.right := by rfl

private lemma lamplighterQuotient_right (g : LamplighterGroup) :
    (lamplighterQuotient g).1.right = g.right := by rw [lamplighterQuotient_apply]; rfl

private noncomputable def lamplighterBoxFinset (M : ℕ) : Finset (ℤ →₀ ZMod 2) :=
  (Finset.univ : Finset (Finset.Icc (-(M : ℤ)) M → ZMod 2)).image fun g ↦
    Finsupp.onFinset (Finset.Icc (-(M : ℤ)) M)
      (fun i ↦ if hi : i ∈ Finset.Icc (-(M : ℤ)) M then g ⟨i, hi⟩ else 0)
      (fun i h ↦ by by_contra hi; simp [hi] at h)

private lemma mem_lamplighterBoxFinset_iff (M : ℕ) (f : ℤ →₀ ZMod 2) :
    f ∈ lamplighterBoxFinset M ↔ ∀ i ∈ f.support, |i| ≤ (M : ℤ) := by
  rw [lamplighterBoxFinset, Finset.mem_image]
  refine ⟨?_, fun hf ↦ ⟨fun i ↦ f i.1, Finset.mem_univ _, Finsupp.ext fun i ↦ ?_⟩⟩
  · rintro ⟨g, _, rfl⟩ i hi; rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply] at hi
    by_cases hmem : i ∈ Finset.Icc (-(M : ℤ)) M
    · exact abs_le.mpr (Finset.mem_Icc.mp hmem)
    · simp [hmem] at hi
  · rw [Finsupp.onFinset_apply]
    by_cases hi : i ∈ Finset.Icc (-(M : ℤ)) M
    · simp [hi]
    · simp only [hi, ↓reduceDIte]; by_contra h0
      exact hi (Finset.mem_Icc.mpr (abs_le.mp (hf i (Finsupp.mem_support_iff.mpr (Ne.symm h0)))))

private lemma lamplighterBoxFinset_card_pos (M : ℕ) : 0 < (lamplighterBoxFinset M).card :=
  Finset.Nonempty.card_pos ⟨0, (mem_lamplighterBoxFinset_iff M 0).mpr fun _ hi ↦ by simp at hi⟩

private lemma sub_mem_lamplighterBoxFinset_iff {M : ℕ} {u v : ℤ →₀ ZMod 2}
    (hv : v ∈ lamplighterBoxFinset M) :
    u - v ∈ lamplighterBoxFinset M ↔ u ∈ lamplighterBoxFinset M := by
  rw [mem_lamplighterBoxFinset_iff] at hv
  rw [mem_lamplighterBoxFinset_iff, mem_lamplighterBoxFinset_iff]
  refine ⟨fun huv i hi ↦ ?_, fun hu i hi ↦ ?_⟩
  · rw [(sub_add_cancel u v).symm] at hi
    rcases Finset.mem_union.mp (Finsupp.support_add hi) with h1 | h2 <;>
      [exact huv i h1; exact hv i h2]
  · rw [sub_eq_add_neg] at hi
    rcases Finset.mem_union.mp (Finsupp.support_add hi) with h1 | h2
    · exact hu i h1
    · rw [Finsupp.support_neg] at h2; exact hv i h2

private noncomputable def lamplighterCoordEquiv :
    (ℤ →₀ ZMod 2) × lamplighterH ≃ LamplighterGroup where
  toFun p := ⟨Multiplicative.ofAdd (lamplighterShiftAdd p.2.1.right.toAdd p.1), p.2.1.right⟩
  invFun g := (lamplighterShiftAdd (-g.right.toAdd) g.left.toAdd, lamplighterQuotient g)
  left_inv p := by
    rcases p with ⟨u, h⟩
    refine Prod.ext (by simp [← lamplighterShiftAdd_add, lamplighterShiftAdd_zero]) (Subtype.ext ?_)
    have hl : h.1.left = 1 := mem_lamplighterH_iff.mp h.2
    change SemidirectProduct.inr h.1.right = h.1; ext <;> simp [hl]
  right_inv g := by ext <;> simp [← lamplighterShiftAdd_add, lamplighterShiftAdd_zero]

@[simp]
private lemma lamplighterCoordEquiv_symm_toFun (p : (ℤ →₀ ZMod 2) × lamplighterH) :
    lamplighterShiftAdd (-(lamplighterCoordEquiv p).right.toAdd)
        (lamplighterCoordEquiv p).left.toAdd = p.1 ∧
      lamplighterQuotient (lamplighterCoordEquiv p) = p.2 :=
  Prod.ext_iff.mp (lamplighterCoordEquiv.left_inv p)

private noncomputable def lamplighterWitnessVec (M : ℕ)
    (η : lp (fun _ : lamplighterH ↦ ℂ) 2) : lp (fun _ : LamplighterGroup ↦ ℂ) 2 :=
  ⟨fun g ↦
      if lamplighterShiftAdd (-g.right.toAdd) g.left.toAdd ∈ lamplighterBoxFinset M then
        (((Real.sqrt ((lamplighterBoxFinset M).card : ℝ))⁻¹ : ℝ) : ℂ) * η (lamplighterQuotient g)
      else 0, by
    refine (memℓp_gen_iff (by norm_num)).mpr ?_
    let c : ℝ := (Real.sqrt ((lamplighterBoxFinset M).card : ℝ))⁻¹
    have hs : Summable (fun p : (ℤ →₀ ZMod 2) × lamplighterH ↦
        ‖if p.1 ∈ lamplighterBoxFinset M then (c : ℂ) * η p.2 else 0‖ ^
          (2 : ENNReal).toReal) := by
      rw [ENNReal.toReal_ofNat]; norm_cast
      rw [summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)]
      refine ⟨fun u ↦ ?_, (summable_of_ne_finset_zero
        (f := fun u : ℤ →₀ ZMod 2 ↦
          if u ∈ lamplighterBoxFinset M then ∑' h : lamplighterH, c ^ 2 * ‖η h‖ ^ 2 else 0)
        (s := lamplighterBoxFinset M) fun u hu ↦ ite_eq_right hu).congr fun u ↦ ?_⟩
      · by_cases hu : u ∈ lamplighterBoxFinset M
        · simp only [hu, ↓reduceIte, norm_mul, Complex.norm_real, mul_pow]
          exact (summable_lp_norm_sq η).mul_left _
        · simp [hu, summable_zero]
      · by_cases hu : u ∈ lamplighterBoxFinset M
        · simp only [hu, ↓reduceIte, norm_mul, Complex.norm_real, mul_pow,
            Real.norm_eq_abs, sq_abs]
        · simp [hu]
    have hs' : Summable (fun p : (ℤ →₀ ZMod 2) × lamplighterH ↦
        ‖if lamplighterShiftAdd (-(lamplighterCoordEquiv p).right.toAdd)
            (lamplighterCoordEquiv p).left.toAdd ∈ lamplighterBoxFinset M then
          (c : ℂ) * η (lamplighterQuotient (lamplighterCoordEquiv p)) else 0‖ ^
          (2 : ENNReal).toReal) := hs.congr fun p ↦ by simp only [lamplighterCoordEquiv_symm_toFun]
    exact lamplighterCoordEquiv.summable_iff.mp hs'⟩

private lemma lamplighterWitnessVec_apply (M : ℕ) (η : lp (fun _ : lamplighterH ↦ ℂ) 2)
    (g : LamplighterGroup) :
    lamplighterWitnessVec M η g =
      if lamplighterShiftAdd (-g.right.toAdd) g.left.toAdd ∈ lamplighterBoxFinset M then
        (((Real.sqrt ((lamplighterBoxFinset M).card : ℝ))⁻¹ : ℝ) : ℂ) * η (lamplighterQuotient g)
      else 0 := rfl

private lemma norm_lamplighterWitnessVec (M : ℕ) (η : lp (fun _ : lamplighterH ↦ ℂ) 2) :
    ‖lamplighterWitnessVec M η‖ = ‖η‖ := by
  let c : ℝ := (Real.sqrt ((lamplighterBoxFinset M).card : ℝ))⁻¹
  have hc2 : ((lamplighterBoxFinset M).card : ℝ) * c ^ 2 = 1 := by
    rw [show c ^ 2 = ((lamplighterBoxFinset M).card : ℝ)⁻¹ by
      dsimp [c]; rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (lamplighterBoxFinset_card_pos M).ne')
  have hs1 : Summable (fun p : (ℤ →₀ ZMod 2) × lamplighterH ↦
      ‖if p.1 ∈ lamplighterBoxFinset M then (c : ℂ) * η p.2 else 0‖ ^ 2) :=
    (lamplighterCoordEquiv.summable_iff.mpr
      (summable_lp_norm_sq (lamplighterWitnessVec M η))).congr fun p ↦ by
      change ‖lamplighterWitnessVec M η (lamplighterCoordEquiv p)‖ ^ 2 = _
      simp [lamplighterWitnessVec_apply, c]
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num : (2 : ℕ) ≠ 0)).mp ?_
  calc
    ‖lamplighterWitnessVec M η‖ ^ 2
        = ∑' p : (ℤ →₀ ZMod 2) × lamplighterH,
            ‖lamplighterWitnessVec M η (lamplighterCoordEquiv p)‖ ^ 2 :=
          (lp_norm_sq_eq_tsum _).trans (lamplighterCoordEquiv.tsum_eq _).symm
    _ = ∑' p : (ℤ →₀ ZMod 2) × lamplighterH,
          ‖if p.1 ∈ lamplighterBoxFinset M then (c : ℂ) * η p.2 else 0‖ ^ 2 :=
          tsum_congr fun p ↦ by simp [lamplighterWitnessVec_apply, c]
    _ = ∑' u : ℤ →₀ ZMod 2, if u ∈ lamplighterBoxFinset M then c ^ 2 * ‖η‖ ^ 2 else 0 := by
          rw [hs1.tsum_prod]
          refine tsum_congr fun u ↦ ?_
          by_cases hu : u ∈ lamplighterBoxFinset M
          · simp only [hu, ↓reduceIte, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs,
              sq_abs]
            rw [tsum_mul_left, ← lp_norm_sq_eq_tsum]
          · simp [hu]
    _ = ∑ u ∈ lamplighterBoxFinset M,
          (if u ∈ lamplighterBoxFinset M then c ^ 2 * ‖η‖ ^ 2 else 0) :=
          tsum_eq_sum fun u hu ↦ ite_eq_right hu
    _ = ∑ _ ∈ lamplighterBoxFinset M, (c ^ 2 * ‖η‖ ^ 2) :=
          Finset.sum_congr rfl fun u hu ↦ ite_eq_left hu
    _ = ‖η‖ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hc2, one_mul]

private noncomputable def lamplighterAlgQuotient :
    MonoidAlgebra ℂ LamplighterGroup →ₐ[ℂ] ReducedGroupCStar lamplighterH :=
  MonoidAlgebra.lift ℂ (ReducedGroupCStar lamplighterH) LamplighterGroup
    { toFun := fun g ↦ leftRegular lamplighterH (lamplighterQuotient g)
      map_one' := by rw [map_one, leftRegular_one]
      map_mul' := fun g₁ g₂ ↦ by rw [map_mul, leftRegular_mul] }

private lemma lamplighterAlgQuotient_single (g : LamplighterGroup) (c : ℂ) :
    lamplighterAlgQuotient (MonoidAlgebra.single g c) =
      c • leftRegular lamplighterH (lamplighterQuotient g) := by
  simp [lamplighterAlgQuotient]

private lemma lamplighter_leftRegular_witnessVec (M : ℕ) (g : LamplighterGroup)
    (ξ : lp (fun _ : lamplighterH ↦ ℂ) 2) (sξ : Finset lamplighterH)
    (hsupp : ∀ h ∉ sξ, ξ h = 0)
    (hM : ∀ i ∈ g.left.toAdd.support, ∀ h ∈ sξ,
      |i - (g.right.toAdd + h.1.right.toAdd)| ≤ (M : ℤ)) :
    leftRegularCLM LamplighterGroup g (lamplighterWitnessVec M ξ) =
      lamplighterWitnessVec M (leftRegularCLM lamplighterH (lamplighterQuotient g) ξ) := by
  ext z
  rw [leftRegularCLM_apply, lamplighterWitnessVec_apply, lamplighterWitnessVec_apply,
    leftRegularCLM_apply, show lamplighterQuotient (g⁻¹ * z) =
      (lamplighterQuotient g)⁻¹ * lamplighterQuotient z from by rw [map_mul, map_inv]]
  by_cases hmem : (lamplighterQuotient g)⁻¹ * lamplighterQuotient z ∈ sξ
  · have hright : (g⁻¹ * z).right.toAdd = z.right.toAdd - g.right.toAdd := by
      simp [sub_eq_add_neg, add_comm]
    have hleft_eq : (g⁻¹ * z).left.toAdd =
        lamplighterShiftAdd (-g.right.toAdd) (z.left.toAdd - g.left.toAdd) := by
      simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left,
        SemidirectProduct.inv_right, toAdd_mul, lamplighterShift_apply, toAdd_inv, ← map_add]
      rw [sub_eq_add_neg, add_comm z.left.toAdd (-g.left.toAdd)]
    have hshift : lamplighterShiftAdd (-(g⁻¹ * z).right.toAdd) (g⁻¹ * z).left.toAdd =
        lamplighterShiftAdd (-z.right.toAdd) z.left.toAdd -
          lamplighterShiftAdd (-z.right.toAdd) g.left.toAdd := by
      rw [hright, hleft_eq, ← lamplighterShiftAdd_add,
        show -(z.right.toAdd - g.right.toAdd) + -g.right.toAdd = -z.right.toAdd by ring, map_sub]
    have hbox : lamplighterShiftAdd (-z.right.toAdd) g.left.toAdd ∈ lamplighterBoxFinset M := by
      rw [mem_lamplighterBoxFinset_iff]; intro j hj
      rw [Finsupp.mem_support_iff, lamplighterShiftAdd_apply, sub_neg_eq_add] at hj
      have hdz : ((lamplighterQuotient g)⁻¹ * lamplighterQuotient z).1.right.toAdd =
          z.right.toAdd - g.right.toAdd := by simp [lamplighterQuotient, sub_eq_add_neg, add_comm]
      have hbound := hM (j + z.right.toAdd) (Finsupp.mem_support_iff.mpr hj) _ hmem
      rw [hdz] at hbound; simpa [add_sub_cancel_right] using hbound
    by_cases hu : lamplighterShiftAdd (-z.right.toAdd) z.left.toAdd ∈ lamplighterBoxFinset M
    · rw [hshift]; simp [hu, (sub_mem_lamplighterBoxFinset_iff hbox).mpr hu]
    · have huv : lamplighterShiftAdd (-z.right.toAdd) z.left.toAdd -
          lamplighterShiftAdd (-z.right.toAdd) g.left.toAdd ∉ lamplighterBoxFinset M :=
        fun h ↦ hu ((sub_mem_lamplighterBoxFinset_iff hbox).mp h)
      rw [hshift]; simp [hu, huv]
  · simp [hsupp _ hmem]

private lemma coe_sum_reducedGroupCStar {α : Type*} [Group α] {ι : Type*}
    (t : Finset ι) (f : ι → ReducedGroupCStar α) :
    (∑ i ∈ t, f i).1 = ∑ i ∈ t, (f i).1 := by
  classical
  induction t using Finset.induction_on with
  | empty => rfl
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMemClass.coe_add, ih]

private lemma monoidAlgebra_lift_coe_sum {G H : Type*} [Group G] [Group H]
    (φ : MonoidAlgebra ℂ G →ₐ[ℂ] ReducedGroupCStar H)
    (f : G → lp (fun _ : H ↦ ℂ) 2 →L[ℂ] lp (fun _ : H ↦ ℂ) 2)
    (hf : ∀ g c, (φ (MonoidAlgebra.single g c)).1 = c • f g) (p : MonoidAlgebra ℂ G) :
    (φ p).1 = ∑ g ∈ p.coeff.support, p.coeff g • f g := by
  have hp_eq : p = ∑ g ∈ p.coeff.support, MonoidAlgebra.single g (p.coeff g) :=
    (MonoidAlgebra.sum_coeff_single p).symm
  conv_lhs => rw [hp_eq, map_sum, coe_sum_reducedGroupCStar]
  exact Finset.sum_congr rfl fun g _ ↦ hf g (p.coeff g)

private lemma norm_lamplighterAlgQuotient_le (p : MonoidAlgebra ℂ LamplighterGroup) :
    ‖lamplighterAlgQuotient p‖ ≤ ‖groupAlgebraToReducedGroupCStar LamplighterGroup p‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun η ↦ ?_
  have hfact : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  have htend : Filter.Tendsto (fun s : Finset lamplighterH ↦ ∑ h ∈ s, lp.single 2 h (η h))
      Filter.atTop (nhds η) := lp.hasSum_single (by norm_num) η
  have hfin : ∀ s : Finset lamplighterH,
      ‖(lamplighterAlgQuotient p).1 (∑ h ∈ s, lp.single 2 h (η h))‖ ≤
        ‖groupAlgebraToReducedGroupCStar LamplighterGroup p‖ *
          ‖∑ h ∈ s, lp.single 2 h (η h)‖ := fun s ↦ by
    let ξ : lp (fun _ : lamplighterH ↦ ℂ) 2 := ∑ h ∈ s, lp.single 2 h (η h)
    have hsupp : ∀ h ∉ s, ξ h = 0 := fun h hh ↦ by
      change (∑ k ∈ s, lp.single (E := fun _ : lamplighterH ↦ ℂ) 2 k (η k)) h = 0
      simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single]
      exact Finset.sum_eq_zero fun k hk ↦
        Pi.single_eq_of_ne (fun heq ↦ hh (by subst heq; exact hk)) _
    let fsup : LamplighterGroup → ℕ := fun g ↦
      g.left.toAdd.support.sup fun i ↦ (i - g.right.toAdd).natAbs
    let M₁ := p.coeff.support.sup fsup
    let M₂ := s.sup fun h ↦ h.1.right.toAdd.natAbs
    let M := M₁ + M₂
    have hM : ∀ g ∈ p.coeff.support, ∀ i ∈ g.left.toAdd.support, ∀ h ∈ s,
        |i - (g.right.toAdd + h.1.right.toAdd)| ≤ (M : ℤ) := fun g hg i hi h hh ↦ by
      have ha1 : |i - g.right.toAdd| ≤ (M₁ : ℤ) := by
        rw [← Int.natCast_natAbs (i - g.right.toAdd)]
        exact Int.ofNat_le.mpr ((Finset.le_sup (f := fun j ↦ (j - g.right.toAdd).natAbs) hi).trans
          (Finset.le_sup (f := fsup) hg))
      have ha2 : |h.1.right.toAdd| ≤ (M₂ : ℤ) := by
        rw [← Int.natCast_natAbs h.1.right.toAdd]
        exact Int.ofNat_le.mpr
          (Finset.le_sup (f := fun k : lamplighterH ↦ k.1.right.toAdd.natAbs) hh)
      calc
        |i - (g.right.toAdd + h.1.right.toAdd)| = |(i - g.right.toAdd) - h.1.right.toAdd| := by
          ring_nf
        _ ≤ |i - g.right.toAdd| + |h.1.right.toAdd| := abs_sub _ _
        _ ≤ (M : ℤ) := by push_cast [M]; linarith
    have hG := monoidAlgebra_lift_coe_sum (groupAlgebraToReducedGroupCStar LamplighterGroup)
      (leftRegularCLM LamplighterGroup)
      (fun g c ↦ by rw [groupAlgebraToReducedGroupCStar_single]; rfl) p
    have hH := monoidAlgebra_lift_coe_sum lamplighterAlgQuotient
      (fun g ↦ leftRegularCLM lamplighterH (lamplighterQuotient g))
      (fun g c ↦ by rw [lamplighterAlgQuotient_single]; rfl) p
    have hlin : ∀ (t : Finset LamplighterGroup)
        (u : LamplighterGroup → lp (fun _ : lamplighterH ↦ ℂ) 2),
        lamplighterWitnessVec M (∑ g ∈ t, u g) = ∑ g ∈ t, lamplighterWitnessVec M (u g) := by
      intro t u
      induction t using Finset.induction_on with
      | empty => ext z; simp [lamplighterWitnessVec_apply]
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        ext z; simp only [lamplighterWitnessVec_apply, lp.coeFn_add, Pi.add_apply]
        split_ifs <;> ring
    have hvec : (groupAlgebraToReducedGroupCStar LamplighterGroup p).1 (lamplighterWitnessVec M ξ) =
        lamplighterWitnessVec M ((lamplighterAlgQuotient p).1 ξ) := by
      rw [hG, hH, FunLike.coe_sum, FunLike.coe_sum, Finset.sum_apply, Finset.sum_apply, hlin]
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      simp only [smul_apply]; rw [lamplighter_leftRegular_witnessVec M g ξ s hsupp (hM g hg)]
      ext z; simp only [lamplighterWitnessVec_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    calc
      ‖(lamplighterAlgQuotient p).1 ξ‖ =
          ‖lamplighterWitnessVec M ((lamplighterAlgQuotient p).1 ξ)‖ :=
        (norm_lamplighterWitnessVec M _).symm
      _ = ‖(groupAlgebraToReducedGroupCStar LamplighterGroup p).1 (lamplighterWitnessVec M ξ)‖ := by
        rw [← hvec]
      _ ≤ ‖(groupAlgebraToReducedGroupCStar LamplighterGroup p).1‖ * ‖lamplighterWitnessVec M ξ‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ = ‖groupAlgebraToReducedGroupCStar LamplighterGroup p‖ * ‖ξ‖ := by
        rw [norm_lamplighterWitnessVec]; rfl
  exact le_of_tendsto_of_tendsto
    ((continuous_norm.comp (lamplighterAlgQuotient p).1.continuous).continuousAt.tendsto.comp htend)
    ((continuous_const.mul continuous_norm).continuousAt.tendsto.comp htend)
    (Filter.Eventually.of_forall hfin)

private noncomputable def extendReducedGroupCStarCLM {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (φ₀ : MonoidAlgebra ℂ G₁ →ₐ[ℂ] ReducedGroupCStar G₂) :
    ReducedGroupCStar G₁ →L[ℂ] ReducedGroupCStar G₂ :=
  have _ : CompleteSpace (ReducedGroupCStar G₂) :=
    (instIsClosedReducedGroupCStarSubalgebra G₂).completeSpace_coe
  φ₀.toLinearMap.extendOfNorm (groupAlgebraToReducedGroupCStar G₁).toLinearMap

private lemma extendReducedGroupCStarCLM_eq {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (φ₀ : MonoidAlgebra ℂ G₁ →ₐ[ℂ] ReducedGroupCStar G₂)
    (hbound : ∀ p : MonoidAlgebra ℂ G₁, ‖φ₀ p‖ ≤ ‖groupAlgebraToReducedGroupCStar G₁ p‖)
    (p : MonoidAlgebra ℂ G₁) :
    extendReducedGroupCStarCLM φ₀ (groupAlgebraToReducedGroupCStar G₁ p) = φ₀ p := by
  have _ : CompleteSpace (ReducedGroupCStar G₂) :=
    (instIsClosedReducedGroupCStarSubalgebra G₂).completeSpace_coe
  exact LinearMap.extendOfNorm_eq (denseRange_groupAlgebraToReducedGroupCStar G₁)
    ⟨1, fun x ↦ by simpa using hbound x⟩ p

private lemma continuous_reducedGroupCStar_star (G : Type*) [Group G] :
    Continuous (fun x : ReducedGroupCStar G ↦ star x) :=
  Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ by
    have hnorm : ‖star y - star x‖ = ‖y - x‖ := by
      change ‖ContinuousLinearMap.adjoint y.1 - ContinuousLinearMap.adjoint x.1‖ = ‖y.1 - x.1‖
      rw [← map_sub, LinearIsometryEquiv.norm_map]
    rwa [dist_eq_norm, hnorm, ← dist_eq_norm]⟩

private lemma extendReducedGroupCStarCLM_map_mul {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (φ₀ : MonoidAlgebra ℂ G₁ →ₐ[ℂ] ReducedGroupCStar G₂)
    (hbound : ∀ p : MonoidAlgebra ℂ G₁, ‖φ₀ p‖ ≤ ‖groupAlgebraToReducedGroupCStar G₁ p‖)
    (a b : ReducedGroupCStar G₁) :
    extendReducedGroupCStarCLM φ₀ (a * b) =
      extendReducedGroupCStarCLM φ₀ a * extendReducedGroupCStarCLM φ₀ b := by
  have hcl : IsClosed {q : ReducedGroupCStar G₁ × ReducedGroupCStar G₁ |
      extendReducedGroupCStarCLM φ₀ (q.1 * q.2) =
        extendReducedGroupCStarCLM φ₀ q.1 * extendReducedGroupCStarCLM φ₀ q.2} :=
    isClosed_eq
      ((extendReducedGroupCStarCLM φ₀).continuous.comp (continuous_fst.mul continuous_snd))
      (((extendReducedGroupCStarCLM φ₀).continuous.comp continuous_fst).mul
        ((extendReducedGroupCStarCLM φ₀).continuous.comp continuous_snd))
  refine (denseRange_groupAlgebraToReducedGroupCStar G₁).induction_on₂ hcl (fun p q ↦ ?_) a b
  rw [← map_mul (groupAlgebraToReducedGroupCStar G₁), extendReducedGroupCStarCLM_eq φ₀ hbound,
    extendReducedGroupCStarCLM_eq φ₀ hbound, extendReducedGroupCStarCLM_eq φ₀ hbound, map_mul]

private lemma extendReducedGroupCStarCLM_map_star {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (φ₀ : MonoidAlgebra ℂ G₁ →ₐ[ℂ] ReducedGroupCStar G₂)
    (hstar : ∀ (g : G₁) (c : ℂ),
      φ₀ (MonoidAlgebra.single g⁻¹ (star c)) = star (φ₀ (MonoidAlgebra.single g c)))
    (hbound : ∀ p : MonoidAlgebra ℂ G₁, ‖φ₀ p‖ ≤ ‖groupAlgebraToReducedGroupCStar G₁ p‖)
    (a : ReducedGroupCStar G₁) :
    extendReducedGroupCStarCLM φ₀ (star a) = star (extendReducedGroupCStarCLM φ₀ a) := by
  have hcl : IsClosed {x : ReducedGroupCStar G₁ |
      extendReducedGroupCStarCLM φ₀ (star x) = star (extendReducedGroupCStarCLM φ₀ x)} :=
    isClosed_eq ((extendReducedGroupCStarCLM φ₀).continuous.comp
      (continuous_reducedGroupCStar_star G₁))
      ((continuous_reducedGroupCStar_star G₂).comp (extendReducedGroupCStarCLM φ₀).continuous)
  refine (denseRange_groupAlgebraToReducedGroupCStar G₁).induction_on a hcl fun p ↦ ?_
  rw [extendReducedGroupCStarCLM_eq φ₀ hbound]
  refine MonoidAlgebra.induction_linear p ?_ (fun p₁ p₂ hp₁ hp₂ ↦ by
    rw [map_add, star_add, map_add, hp₁, hp₂, map_add, star_add]) fun g c ↦ ?_
  · have hL : extendReducedGroupCStarCLM φ₀ (star (groupAlgebraToReducedGroupCStar G₁ 0)) = 0 := by
      rw [map_zero (groupAlgebraToReducedGroupCStar G₁),
        show star (0 : ReducedGroupCStar G₁) = 0 from
          Subtype.ext ContinuousLinearMap.adjoint.map_zero]
      exact ContinuousLinearMap.map_zero _
    have hR : star (φ₀ 0) = 0 := by
      rw [map_zero φ₀]; exact Subtype.ext ContinuousLinearMap.adjoint.map_zero
    exact hL.trans hR.symm
  · have hs1 : star (groupAlgebraToReducedGroupCStar G₁ (MonoidAlgebra.single g c)) =
        groupAlgebraToReducedGroupCStar G₁ (MonoidAlgebra.single g⁻¹ (star c)) := by
      rw [groupAlgebraToReducedGroupCStar_single, groupAlgebraToReducedGroupCStar_single,
        star_smul, star_leftRegular]
    rw [hs1, extendReducedGroupCStarCLM_eq φ₀ hbound, hstar]

private noncomputable def extendReducedGroupCStarHom {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (φ₀ : MonoidAlgebra ℂ G₁ →ₐ[ℂ] ReducedGroupCStar G₂)
    (hstar : ∀ (g : G₁) (c : ℂ),
      φ₀ (MonoidAlgebra.single g⁻¹ (star c)) = star (φ₀ (MonoidAlgebra.single g c)))
    (hbound : ∀ p : MonoidAlgebra ℂ G₁, ‖φ₀ p‖ ≤ ‖groupAlgebraToReducedGroupCStar G₁ p‖) :
    ReducedGroupCStar G₁ →⋆ₐ[ℂ] ReducedGroupCStar G₂ where
  toFun := extendReducedGroupCStarCLM φ₀
  map_one' := by
    have h1 := extendReducedGroupCStarCLM_eq φ₀ hbound (1 : MonoidAlgebra ℂ G₁)
    rwa [map_one (groupAlgebraToReducedGroupCStar G₁), map_one φ₀] at h1
  map_mul' := extendReducedGroupCStarCLM_map_mul φ₀ hbound
  map_zero' := ContinuousLinearMap.map_zero _
  map_add' := ContinuousLinearMap.map_add _
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul]; congr 1
    have h1 := extendReducedGroupCStarCLM_eq φ₀ hbound (1 : MonoidAlgebra ℂ G₁)
    rwa [map_one (groupAlgebraToReducedGroupCStar G₁), map_one φ₀] at h1
  map_star' := extendReducedGroupCStarCLM_map_star φ₀ hstar hbound

private lemma lamplighterAlgQuotient_star (g : LamplighterGroup) (c : ℂ) :
    lamplighterAlgQuotient (MonoidAlgebra.single g⁻¹ (star c)) =
      star (lamplighterAlgQuotient (MonoidAlgebra.single g c)) := by
  rw [lamplighterAlgQuotient_single, lamplighterAlgQuotient_single, star_smul, star_leftRegular,
    map_inv]

/-- Quotient retraction unital $*$-homomorphism
$C^*_r(\mathrm{LamplighterGroup}) \to C^*_r(\mathrm{lamplighterH})$, $(f, k) \mapsto (0, k)$. -/
noncomputable def lamplighterQuotientHom :
    ReducedGroupCStar LamplighterGroup →⋆ₐ[ℂ] ReducedGroupCStar lamplighterH :=
  extendReducedGroupCStarHom lamplighterAlgQuotient lamplighterAlgQuotient_star
    norm_lamplighterAlgQuotient_le

/-- Action of `lamplighterQuotientHom` on left regular generators. -/
@[simp, grind =]
theorem lamplighterQuotientHom_leftRegular (g : LamplighterGroup) :
    lamplighterQuotientHom (leftRegular LamplighterGroup g) =
      leftRegular lamplighterH (lamplighterQuotient g) := by
  have hs : leftRegular LamplighterGroup g =
      groupAlgebraToReducedGroupCStar LamplighterGroup (MonoidAlgebra.single g 1) := by
    simp [groupAlgebraToReducedGroupCStar_single]
  change extendReducedGroupCStarCLM lamplighterAlgQuotient (leftRegular LamplighterGroup g) = _
  rw [hs, extendReducedGroupCStarCLM_eq lamplighterAlgQuotient norm_lamplighterAlgQuotient_le,
    lamplighterAlgQuotient_single, one_smul]

/-- `lamplighterQuotientHom` is continuous. -/
theorem continuous_lamplighterQuotientHom : Continuous lamplighterQuotientHom :=
  (extendReducedGroupCStarCLM lamplighterAlgQuotient).continuous

private lemma starAlgHom_eq_of_leftRegular {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (φ₁ φ₂ : ReducedGroupCStar G₁ →⋆ₐ[ℂ] ReducedGroupCStar G₂)
    (hcont₁ : Continuous φ₁) (hcont₂ : Continuous φ₂)
    (hgen : ∀ g : G₁, φ₁ (leftRegular G₁ g) = φ₂ (leftRegular G₁ g))
    (b : ReducedGroupCStar G₁) : φ₁ b = φ₂ b :=
  denseRange_induction_monoidAlgebra (fun y ↦ φ₁ y = φ₂ y) (isClosed_eq hcont₁ hcont₂)
    (by rw [map_zero, map_zero]) (fun p₁ p₂ hp₁ hp₂ ↦ by
      rw [map_add (groupAlgebraToReducedGroupCStar G₁), map_add φ₁, map_add φ₂, hp₁, hp₂])
    (fun g c ↦ by rw [map_smul, map_smul, hgen g]) b

/-- Uniqueness characterization of `lamplighterQuotientHom`: any continuous unital
$*$-homomorphism sending $\lambda^G_g$ to $\lambda^H_{\pi(g)}$ equals
`lamplighterQuotientHom`. -/
theorem lamplighterQuotientHom_eq
    (φ : ReducedGroupCStar LamplighterGroup →⋆ₐ[ℂ] ReducedGroupCStar lamplighterH)
    (hcont : Continuous φ) (hgen : ∀ g : LamplighterGroup,
      φ (leftRegular LamplighterGroup g) = leftRegular lamplighterH (lamplighterQuotient g)) :
    φ = lamplighterQuotientHom :=
  DFunLike.ext _ _ fun b ↦ starAlgHom_eq_of_leftRegular φ lamplighterQuotientHom hcont
    continuous_lamplighterQuotientHom
    (fun g ↦ (hgen g).trans (lamplighterQuotientHom_leftRegular g).symm) b

/-- `lamplighterQuotientHom` is a left inverse to `subgroupToReducedGroupCStar lamplighterH`. -/
theorem lamplighterQuotientHom_leftInverse :
    Function.LeftInverse lamplighterQuotientHom (subgroupToReducedGroupCStar lamplighterH) :=
  fun h ↦ starAlgHom_eq_of_leftRegular
    (lamplighterQuotientHom.comp (subgroupToReducedGroupCStar lamplighterH))
    (StarAlgHom.id ℂ (ReducedGroupCStar lamplighterH))
    (continuous_lamplighterQuotientHom.comp (continuous_subgroupToReducedGroupCStar lamplighterH))
    continuous_id (fun k ↦ by
      change lamplighterQuotientHom
        (subgroupToReducedGroupCStar lamplighterH (leftRegular lamplighterH k)) =
        leftRegular lamplighterH k
      rw [subgroupToReducedGroupCStar_leftRegular, lamplighterQuotientHom_leftRegular,
        lamplighterQuotient_coe]) h

/-- Non-faithful conditional expectation $F : C^*_r(\mathrm{LamplighterGroup}) \to
C^*_r(\mathrm{lamplighterH})$ induced by the quotient retraction `lamplighterQuotientHom`. -/
noncomputable def lamplighterQuotientExpectation :
    CStarConditionalExpectation (subgroupToReducedGroupCStar lamplighterH) :=
  lamplighterQuotientHom.toCStarConditionalExpectation lamplighterQuotientHom_leftInverse

/-- Evaluation of `lamplighterQuotientExpectation` agrees with `lamplighterQuotientHom`. -/
@[simp, grind =]
theorem lamplighterQuotientExpectation_apply (x : ReducedGroupCStar LamplighterGroup) :
    lamplighterQuotientExpectation x = lamplighterQuotientHom x :=
  StarAlgHom.toCStarConditionalExpectation_apply lamplighterQuotientHom
    lamplighterQuotientHom_leftInverse x

private noncomputable def lamplighterWitnessElem : LamplighterGroup :=
  ⟨Multiplicative.ofAdd (Finsupp.single (0 : ℤ) (1 : ZMod 2)), 1⟩

private lemma lamplighterWitnessElem_notMem : lamplighterWitnessElem ∉ lamplighterH := by
  rw [mem_lamplighterH_iff]; intro h1
  have h0 := DFunLike.congr_fun (congrArg Multiplicative.toAdd h1) 0
  change (Finsupp.single (0 : ℤ) (1 : ZMod 2)) 0 = (0 : ℤ →₀ ZMod 2) 0 at h0
  rw [Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply] at h0; exact one_ne_zero h0

private lemma lamplighterQuotient_witnessElem : lamplighterQuotient lamplighterWitnessElem = 1 :=
  Subtype.ext (by change SemidirectProduct.inr (1 : Multiplicative ℤ) = 1; exact map_one _)

private lemma canonicalGroupTrace_one_ne_zero (G : Type*) [Group G] :
    (1 : ReducedGroupCStar G) ≠ 0 := fun h ↦ by
  have htr := congrArg (canonicalGroupTrace G) h
  rw [canonicalGroupTrace_one, map_zero] at htr; exact one_ne_zero htr

private lemma lamplighterQuotientExpectation_witness :
    lamplighterQuotientExpectation (leftRegular LamplighterGroup lamplighterWitnessElem) = 1 := by
  rw [lamplighterQuotientExpectation_apply, lamplighterQuotientHom_leftRegular,
    lamplighterQuotient_witnessElem, leftRegular_one]

private lemma starAlgHom_sub_one_sq_eq_zero {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] (φ : A →⋆ₐ[ℂ] B) {a : A} (ha : φ a = 1) :
    φ (star (a - 1) * (a - 1)) = 0 := by
  have hx : φ (a - 1) = 0 := by rw [map_sub, map_one, ha, sub_self]
  rw [map_mul, map_star, hx, star_zero, mul_zero]

private lemma lamplighterQuotientExpectation_witness_sub_one_sq :
    lamplighterQuotientExpectation (star (leftRegular LamplighterGroup lamplighterWitnessElem - 1) *
        (leftRegular LamplighterGroup lamplighterWitnessElem - 1)) = 0 := by
  rw [lamplighterQuotientExpectation_apply]
  exact starAlgHom_sub_one_sq_eq_zero lamplighterQuotientHom
    (by rw [lamplighterQuotientHom_leftRegular, lamplighterQuotient_witnessElem, leftRegular_one])

/-- The quotient conditional expectation `lamplighterQuotientExpectation` is distinct from
`subgroupConditionalExpectation lamplighterH`. -/
theorem lamplighterQuotientExpectation_ne :
    lamplighterQuotientExpectation ≠ subgroupConditionalExpectation lamplighterH := fun hFE ↦ by
  have hval := DFunLike.congr_fun hFE (leftRegular LamplighterGroup lamplighterWitnessElem)
  rw [lamplighterQuotientExpectation_witness,
    subgroupConditionalExpectation_leftRegular_of_notMem _ lamplighterWitnessElem_notMem] at hval
  exact canonicalGroupTrace_one_ne_zero lamplighterH hval

/-- `lamplighterQuotientExpectation` is not faithful on $C^*_r(\mathrm{LamplighterGroup})$. -/
theorem not_faithful_lamplighterQuotientExpectation :
    ¬ ∀ a : ReducedGroupCStar LamplighterGroup,
      lamplighterQuotientExpectation (star a * a) = 0 → a = 0 := fun hF ↦ by
  have hE := congrArg (subgroupConditionalExpectation lamplighterH)
    (sub_eq_zero.mp (hF _ lamplighterQuotientExpectation_witness_sub_one_sq))
  rw [subgroupConditionalExpectation_leftRegular_of_notMem lamplighterH
      lamplighterWitnessElem_notMem, map_one] at hE
  exact canonicalGroupTrace_one_ne_zero lamplighterH hE.symm

/-- Infinite-dimensional sharpness witness for $C^*_r(\mathbb{Z}) \subseteq
C^*_r((\bigoplus_{\mathbb{Z}} \mathbb{Z}/2\mathbb{Z}) \rtimes \mathbb{Z})$. -/
private theorem lamplighter_infiniteDim_witness :
    let ι := subgroupToReducedGroupCStar lamplighterH
    let E := subgroupConditionalExpectation lamplighterH
    let F := lamplighterQuotientExpectation
    (∀ z, (∀ b, ι b * z = z * ι b) → z ∈ Set.range ι) ∧
      (∀ a, E (star a * a) = 0 → a = 0) ∧ F ≠ E ∧ ¬ (∀ a, F (star a * a) = 0 → a = 0) :=
  ⟨lamplighter_centralizer_le,
    fun a ha ↦ (subgroupConditionalExpectation_star_mul_self_eq_zero_iff lamplighterH a).mp ha,
    lamplighterQuotientExpectation_ne, not_faithful_lamplighterQuotientExpectation⟩

end LamplighterSharpness
end CStarAlgebra
end PaperLib
