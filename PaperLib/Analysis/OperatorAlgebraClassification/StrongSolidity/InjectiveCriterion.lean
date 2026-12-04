module

public import PaperLib.Analysis.OperatorAlgebraClassification.StrongSolidity.CentralState
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Order.Zorn

/-!
# Injectivity Criterion from Tracial Central States

Under standard Lean axioms, converse direction (`VonNeumannAlgebra.isInjective_of_centralState`):
if every nonzero
central projection $z \in \mathcal{Z}(P)$ of $P \le L(G)$ admits a $P$-central positive linear
functional $\Phi$ on $\mathcal{B}(\ell^2(G))$ with $\mathrm{Re}\Phi(z) > 0$ and
$\Phi|_{P_+} \le C \tau_G$, then $P$ is injective.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder ENNReal
open TauCeti

namespace VonNeumannAlgebra

section AbstractLocalGluing

private lemma le_of_sq_le_sq_nonneg {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma exists_local_expectation_of_bimodular
    {P : VonNeumannAlgebra H} {z : H →L[ℂ] H}
    (hzP : z ∈ P) (hzP' : z ∈ P.commutant) (hz_proj : IsStarProjection z)
    (Ψ : (H →L[ℂ] H) →ₗ[ℂ] P)
    (hΨ_pos : ∀ T, 0 ≤ T → 0 ≤ (Ψ T).1)
    (hΨ_l : ∀ (d : P) T, Ψ (d.1 * T) = d * Ψ T)
    (hΨ_r : ∀ T (d : P), Ψ (T * d.1) = Ψ T * d)
    (hx_ne : (Ψ 1).1 * z ≠ 0) :
    ∃ (q : H →L[ℂ] H) (Eq : (H →L[ℂ] H) →ₗ[ℂ] P),
      q ∈ P ∧ q ∈ P.commutant ∧ IsStarProjection q ∧ q ≠ 0 ∧ q * z = q ∧
      (∀ T, 0 ≤ T → 0 ≤ (Eq T).1) ∧
      (Eq 1).1 = q ∧
      (∀ (a : P) T, Eq (a.1 * T) = a * Eq T) ∧
      (∀ T (a : P), Eq (T * a.1) = Eq T * a) := by
  let h : P := Ψ 1
  have hh_pos : 0 ≤ h.1 := hΨ_pos 1 zero_le_one
  have hh_cent : h.1 ∈ P.commutant := by
    rw [mem_commutant_iff]; intro a ha
    have hl := congrArg Subtype.val (hΨ_l ⟨a, ha⟩ 1)
    have hr := congrArg Subtype.val (hΨ_r 1 ⟨a, ha⟩)
    simp only [mul_one, one_mul] at hl hr
    exact hl.symm.trans hr
  let x : H →L[ℂ] H := h.1 * z
  have hx_P : x ∈ P := mul_mem h.2 hzP
  have hx_P' : x ∈ P.commutant := mul_mem hh_cent hzP'
  have hx_pos : 0 ≤ x := by
    have hzx : x = star z * h.1 * z := by
      calc x = h.1 * z := rfl
        _ = h.1 * (z * z) := by rw [hz_proj.isIdempotentElem.eq]
        _ = (h.1 * z) * z := (mul_assoc _ _ _).symm
        _ = (z * h.1) * z := by rw [mem_commutant_iff.mp hzP' h.1 h.2]
        _ = star z * h.1 * z := by rw [hz_proj.isSelfAdjoint]
    rw [hzx]; exact star_mul_mul_nonneg hh_pos
  have hx_sa : IsSelfAdjoint x :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hx_pos).isSelfAdjoint
  let ε : ℝ := ‖x‖ / 2
  have hε_pos : 0 < ε := half_pos (norm_pos_iff.mpr hx_ne)
  let f : ℝ → ℝ := fun t ↦ max (t - ε) 0
  let g : ℝ → ℝ := fun t ↦ max (t - ε) 0 / max t ε
  let k : ℝ → ℝ := fun t ↦ (max t ε)⁻¹
  have hf_cont : Continuous f := (continuous_id.sub continuous_const).max continuous_const
  have hmax_pos : ∀ t : ℝ, 0 < max t ε := fun t ↦ lt_of_lt_of_le hε_pos (le_max_right t ε)
  have hg_cont : Continuous g :=
    hf_cont.div (continuous_id.max continuous_const) fun t ↦ (hmax_pos t).ne'
  have hk_cont : Continuous k :=
    (continuous_id.max continuous_const).inv₀ fun t ↦ (hmax_pos t).ne'
  let y : H →L[ℂ] H := cfc f x
  have hy_P : y ∈ P := by
    rw [← commutant_commutant P, mem_commutant_iff]
    intro T hT
    exact (Commute.cfc_real (mem_commutant_iff.mp hT x hx_P) f).symm
  have hy_P' : y ∈ P.commutant := by
    rw [mem_commutant_iff]; intro a ha
    exact (Commute.cfc_real (mem_commutant_iff.mp hx_P' a ha).symm f).symm
  have hy_ne : y ≠ 0 := by
    intro h0
    have hle : 0 ≤ (ε : ℂ) • (1 : H →L[ℂ] H) - x := by
      have hcfc_le : cfc (fun t : ℝ ↦ t - ε) x ≤ cfc f x :=
        cfc_mono fun t _ ↦ le_max_left (t - ε) 0
      change cfc f x = 0 at h0
      rw [h0] at hcfc_le
      have hsub : cfc (fun t : ℝ ↦ t - ε) x = x - (ε : ℂ) • (1 : H →L[ℂ] H) := by
        rw [cfc_sub (f := fun t : ℝ ↦ t) (g := fun _ ↦ ε) (a := x) (hf := continuousOn_id)
          (hg := continuousOn_const),
          cfc_id' ℝ x (ha := hx_sa), cfc_const (r := ε) (a := x)]
        simp [Algebra.algebraMap_eq_smul_one]
      rw [hsub] at hcfc_le
      exact sub_nonneg.mpr (sub_nonpos.mp hcfc_le)
    have hnorm := opNorm_le_of_nonneg_of_le_smul_one hε_pos.le hx_pos hle
    dsimp only [ε] at hnorm
    linarith [norm_pos_iff.mpr hx_ne]
  let q : H →L[ℂ] H := y.range.topologicalClosure.starProjection
  have hq_P : q ∈ P := P.starProjection_topologicalClosure_range_mem hy_P
  have hq_P' : q ∈ P.commutant := P.commutant.starProjection_topologicalClosure_range_mem hy_P'
  have hq_proj : IsStarProjection q := isStarProjection_starProjection
  have hq_ne : q ≠ 0 := by
    intro h0; apply hy_ne; ext1 ξ
    have hmem : y ξ ∈ y.range.topologicalClosure :=
      Submodule.le_topologicalClosure _ ⟨ξ, rfl⟩
    have h1 := Submodule.starProjection_eq_self_iff.mpr hmem
    change q (y ξ) = y ξ at h1
    rw [h0, zero_apply] at h1
    exact h1.symm
  have hy_fac : y = x * cfc g x := by
    calc y = cfc f x := rfl
      _ = cfc (fun t : ℝ ↦ t * g t) x := by
          refine cfc_congr fun t _ ↦ ?_
          dsimp only [f, g]
          by_cases ht : ε ≤ t
          · rw [max_eq_left ht]; field_simp [(lt_of_lt_of_le hε_pos ht).ne']
          · have hlt : t - ε ≤ 0 := by linarith
            rw [max_eq_right hlt, zero_div, mul_zero]
      _ = cfc (id : ℝ → ℝ) x * cfc g x :=
          cfc_mul (f := id) (g := g) (a := x)
            (hf := continuousOn_id) (hg := hg_cont.continuousOn)
      _ = x * cfc g x := by rw [cfc_id ℝ x (ha := hx_sa)]
  have hqz : q * z = q := by
    have hzx : z * x = x := by
      calc z * x = z * (h.1 * z) := rfl
        _ = (z * h.1) * z := (mul_assoc _ _ _).symm
        _ = (h.1 * z) * z := by rw [← mem_commutant_iff.mp hzP' h.1 h.2]
        _ = h.1 * (z * z) := mul_assoc _ _ _
        _ = x := by rw [hz_proj.isIdempotentElem.eq]
    have hz_y : z * y = y := by rw [hy_fac, ← mul_assoc, hzx]
    have hzq : z * q = q := by
      ext1 ξ
      have hcl : IsClosed {w : H | z w = w} := isClosed_eq z.continuous continuous_id
      have hsub : (y.range : Set H) ⊆ {w : H | z w = w} := by
        rintro _ ⟨η, rfl⟩
        change z (y η) = y η
        rw [← mul_apply_eq_comp, hz_y]
      exact closure_minimal hsub hcl
        (Submodule.starProjection_apply_mem y.range.topologicalClosure ξ)
    rw [mem_commutant_iff.mp hzP' q hq_P, hzq]
  have hkx_y : (cfc k x * x) * y = y := by
    have h1 : cfc k x * x = cfc (fun t : ℝ ↦ k t * t) x := by
      calc cfc k x * x = cfc k x * cfc (id : ℝ → ℝ) x := by rw [cfc_id ℝ x (ha := hx_sa)]
        _ = cfc (fun t : ℝ ↦ k t * t) x :=
            (cfc_mul (f := k) (g := id) (a := x)
              (hf := hk_cont.continuousOn) (hg := continuousOn_id)).symm
    rw [h1]
    calc cfc (fun t : ℝ ↦ k t * t) x * cfc f x
        = cfc (fun t : ℝ ↦ (k t * t) * f t) x :=
            (cfc_mul (f := fun t ↦ k t * t) (g := f) (a := x)
              (hf := (hk_cont.mul continuous_id).continuousOn)
              (hg := hf_cont.continuousOn)).symm
      _ = cfc f x := by
          refine cfc_congr fun t _ ↦ ?_
          dsimp only [k, f]
          by_cases ht : ε ≤ t
          · rw [max_eq_left ht, inv_mul_cancel₀ (lt_of_lt_of_le hε_pos ht).ne', one_mul]
          · have hlt : t - ε ≤ 0 := by linarith
            rw [max_eq_right hlt, mul_zero]
  have hkx_q : (cfc k x * x) * q = q := by
    ext1 ξ
    have hcl : IsClosed {w : H | (cfc k x * x) w = w} :=
      isClosed_eq (cfc k x * x).continuous continuous_id
    have hsub : (y.range : Set H) ⊆ {w : H | (cfc k x * x) w = w} := by
      rintro _ ⟨η, rfl⟩
      change (cfc k x * x) (y η) = y η
      rw [← mul_apply_eq_comp, hkx_y]
    exact closure_minimal hsub hcl
      (Submodule.starProjection_apply_mem y.range.topologicalClosure ξ)
  let w : H →L[ℂ] H := cfc k x * q
  have hk_P : cfc k x ∈ P := by
    rw [← commutant_commutant P, mem_commutant_iff]
    intro T hT
    exact (Commute.cfc_real (mem_commutant_iff.mp hT x hx_P) k).symm
  have hk_P' : cfc k x ∈ P.commutant := by
    rw [mem_commutant_iff]; intro a ha
    exact (Commute.cfc_real (mem_commutant_iff.mp hx_P' a ha).symm k).symm
  have hw_P : w ∈ P := mul_mem hk_P hq_P
  have hw_P' : w ∈ P.commutant := mul_mem hk_P' hq_P'
  have hw_pos : 0 ≤ w := by
    have hk_pos : 0 ≤ cfc k x := cfc_nonneg fun t _ ↦ inv_nonneg.mpr (hmax_pos t).le
    have h1 : w = star q * cfc k x * q := by
      calc w = cfc k x * q := rfl
        _ = cfc k x * (q * q) := by rw [hq_proj.isIdempotentElem.eq]
        _ = (cfc k x * q) * q := (mul_assoc _ _ _).symm
        _ = (q * cfc k x) * q := by rw [mem_commutant_iff.mp hq_P' (cfc k x) hk_P]
        _ = star q * cfc k x * q := by rw [hq_proj.isSelfAdjoint]
    rw [h1]; exact star_mul_mul_nonneg hk_pos
  have hwh : w * h.1 = q := by
    have hqh : q * h.1 = h.1 * q := mem_commutant_iff.mp hh_cent q hq_P
    have hzh : z * h.1 = h.1 * z := mem_commutant_iff.mp hh_cent z hzP
    have hzq : z * q = q * z := mem_commutant_iff.mp hq_P' z hzP
    calc w * h.1 = cfc k x * (q * z) * h.1 := by rw [hqz]
      _ = cfc k x * (q * (z * h.1)) := by simp only [mul_assoc]
      _ = cfc k x * (q * (h.1 * z)) := by rw [hzh]
      _ = cfc k x * ((q * h.1) * z) := by rw [← mul_assoc q h.1 z]
      _ = cfc k x * ((h.1 * q) * z) := by rw [hqh]
      _ = cfc k x * (h.1 * (q * z)) := by rw [mul_assoc h.1 q z]
      _ = cfc k x * (h.1 * (z * q)) := by rw [hzq]
      _ = (cfc k x * x) * q := by simp only [x, mul_assoc]
      _ = q := hkx_q
  let wP : P := ⟨w, hw_P⟩
  let Eq : (H →L[ℂ] H) →ₗ[ℂ] P :=
    { toFun := fun T ↦ wP * Ψ T
      map_add' := fun T₁ T₂ ↦ Subtype.ext (by
        change w * (Ψ (T₁ + T₂)).1 = w * (Ψ T₁).1 + w * (Ψ T₂).1
        rw [map_add]; exact mul_add w (Ψ T₁).1 (Ψ T₂).1)
      map_smul' := fun c T ↦ Subtype.ext (by
        change w * (Ψ (c • T)).1 = c • (w * (Ψ T).1)
        rw [map_smul]; exact mul_smul_comm c w (Ψ T).1) }
  refine ⟨q, Eq, hq_P, hq_P', hq_proj, hq_ne, hqz, ?_, ?_, ?_, ?_⟩
  · intro T hT
    change 0 ≤ w * (Ψ T).1
    have hw_sa : IsSelfAdjoint w :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hw_pos).isSelfAdjoint
    let Rw := cfc (Real.sqrt : ℝ → ℝ) w
    have hRw_sa : star Rw = Rw :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (cfc_nonneg fun _ _ ↦ Real.sqrt_nonneg _)).isSelfAdjoint
    have hRw_sq : Rw * Rw = w := by
      rw [← cfc_mul (f := Real.sqrt) (g := Real.sqrt) (a := w)]
      rw [cfc_congr (fun t ht ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hw_pos ht)),
        cfc_id' ℝ w (ha := hw_sa)]
    have hRw_comm : Rw * (Ψ T).1 = (Ψ T).1 * Rw :=
      Commute.cfc_real (mem_commutant_iff.mp hw_P' (Ψ T).1 (Ψ T).2).symm Real.sqrt
    have heq : w * (Ψ T).1 = star Rw * (Ψ T).1 * Rw := by
      calc w * (Ψ T).1 = (Rw * Rw) * (Ψ T).1 := by rw [hRw_sq]
        _ = Rw * (Rw * (Ψ T).1) := mul_assoc _ _ _
        _ = Rw * ((Ψ T).1 * Rw) := by rw [hRw_comm]
        _ = star Rw * (Ψ T).1 * Rw := by rw [hRw_sa, ← mul_assoc]
    rw [heq]; exact star_mul_mul_nonneg (hΨ_pos T hT)
  · exact hwh
  · intro a T
    apply Subtype.ext
    change w * (Ψ (a.1 * T)).1 = a.1 * (w * (Ψ T).1)
    rw [hΨ_l a T]
    change w * (a.1 * (Ψ T).1) = a.1 * (w * (Ψ T).1)
    rw [← mul_assoc, ← mem_commutant_iff.mp hw_P' a.1 a.2, mul_assoc]
  · intro T a
    apply Subtype.ext
    change w * (Ψ (T * a.1)).1 = (w * (Ψ T).1) * a.1
    rw [hΨ_r T a]; exact (mul_assoc _ _ _).symm

private lemma local_expectation_range_and_norm
    {P : VonNeumannAlgebra H} {q : H →L[ℂ] H}
    (hqP' : q ∈ P.commutant) (hq_proj : IsStarProjection q)
    (Eq : (H →L[ℂ] H) →ₗ[ℂ] P)
    (hEq_pos : ∀ T, 0 ≤ T → 0 ≤ (Eq T).1)
    (hEq_one : (Eq 1).1 = q) :
    (∀ T, q * (Eq T).1 = (Eq T).1) ∧ (∀ T, ‖(Eq T).1‖ ≤ 4 * ‖T‖) := by
  have hE_le_of_pos : ∀ R : H →L[ℂ] H, 0 ≤ R → 0 ≤ (‖R‖ : ℂ) • q - (Eq R).1 := fun R hR ↦ by
    have hRsa : star R = R :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hR).isSelfAdjoint
    have hle : 0 ≤ (‖R‖ : ℂ) • (1 : H →L[ℂ] H) - R :=
      selfAdjoint_opNorm_smul_one_sub_nonneg hRsa
    have h := hEq_pos _ hle
    rw [map_sub, map_smul] at h
    change 0 ≤ (‖R‖ : ℂ) • (Eq 1).1 - (Eq R).1 at h
    rwa [hEq_one] at h
  have h1q_proj : IsStarProjection (1 - q) := hq_proj.one_sub
  have hzero_q : (1 - q) * q = 0 := by
    rw [sub_mul, one_mul, hq_proj.isIdempotentElem.eq, sub_self]
  have hpos_zero : ∀ R : H →L[ℂ] H, 0 ≤ R → (1 - q) * (Eq R).1 = 0 := fun R hR ↦ by
    have hconj1 : 0 ≤ star (1 - q) * (Eq R).1 * (1 - q) :=
      star_mul_mul_nonneg (hEq_pos R hR)
    have hconj2 : 0 ≤ star (1 - q) * ((‖R‖ : ℂ) • q - (Eq R).1) * (1 - q) :=
      star_mul_mul_nonneg (hE_le_of_pos R hR)
    have hsim : star (1 - q) * ((‖R‖ : ℂ) • q - (Eq R).1) * (1 - q) =
        -(star (1 - q) * (Eq R).1 * (1 - q)) := by
      rw [h1q_proj.isSelfAdjoint, mul_sub (1 - q), mul_smul_comm, hzero_q, smul_zero, zero_sub,
        neg_mul]
    rw [hsim] at hconj2
    have hX0 : star (1 - q) * (Eq R).1 * (1 - q) = 0 :=
      le_antisymm (neg_nonneg.mp hconj2) hconj1
    have hcomm1q : (1 - q) * (Eq R).1 = (Eq R).1 * (1 - q) :=
      (mem_commutant_iff.mp (sub_mem (one_mem P.commutant) hqP') (Eq R).1 (Eq R).2).symm
    rw [h1q_proj.isSelfAdjoint, mul_assoc, ← hcomm1q, ← mul_assoc,
      h1q_proj.isIdempotentElem.eq] at hX0
    exact hX0
  have hq_mul : ∀ T, q * (Eq T).1 = (Eq T).1 := fun T ↦ by
    obtain ⟨R₁, R₂, R₃, R₄, hr1, hr2, hr3, hr4, _, _, _, _, hTeq⟩ :=
      exists_decomp_four_nonneg T
    have h0 : (1 - q) * (Eq T).1 = 0 := by
      rw [hTeq, map_add, map_sub, map_smul, map_sub]
      change (1 - q) * ((Eq R₁).1 - (Eq R₂).1 + Complex.I • ((Eq R₃).1 - (Eq R₄).1)) = 0
      rw [mul_add, mul_sub, mul_smul_comm, mul_sub,
        hpos_zero R₁ hr1, hpos_zero R₂ hr2, hpos_zero R₃ hr3, hpos_zero R₄ hr4]
      simp
    rw [sub_mul, one_mul, sub_eq_zero] at h0
    exact h0.symm
  have h1q_nonneg : 0 ≤ (1 : H →L[ℂ] H) - q := by
    rw [← h1q_proj.isIdempotentElem.eq]
    conv_rhs => arg 1; rw [← h1q_proj.isSelfAdjoint]
    exact star_mul_self_nonneg _
  have hpos_bound : ∀ R : H →L[ℂ] H, 0 ≤ R → ‖(Eq R).1‖ ≤ ‖R‖ := fun R hR ↦ by
    have hsmul_1q : 0 ≤ (‖R‖ : ℂ) • ((1 : H →L[ℂ] H) - q) := by
      rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
      have hp := ContinuousLinearMap.nonneg_iff_isPositive.mp h1q_nonneg
      refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
      · change ⟪((‖R‖ : ℂ) • ((1 : H →L[ℂ] H) - q)) x, y⟫_ℂ =
          ⟪x, ((‖R‖ : ℂ) • ((1 : H →L[ℂ] H) - q)) y⟫_ℂ
        rw [smul_apply, smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        have hsym : ⟪((1 : H →L[ℂ] H) - q) x, y⟫_ℂ = ⟪x, ((1 : H →L[ℂ] H) - q) y⟫_ℂ :=
          hp.isSymmetric x y
        rw [hsym]
      · change 0 ≤ ⟪((‖R‖ : ℂ) • ((1 : H →L[ℂ] H) - q)) x, x⟫_ℂ
        rw [smul_apply, inner_smul_left, Complex.conj_ofReal]
        exact mul_nonneg (Complex.le_def.mpr ⟨norm_nonneg R, rfl⟩) (hp.inner_nonneg_left x)
    have hle_one : 0 ≤ (‖R‖ : ℂ) • (1 : H →L[ℂ] H) - (Eq R).1 := by
      have hsum : (‖R‖ : ℂ) • (1 : H →L[ℂ] H) - (Eq R).1 =
          ((‖R‖ : ℂ) • q - (Eq R).1) + (‖R‖ : ℂ) • ((1 : H →L[ℂ] H) - q) := by
        rw [smul_sub]; abel
      rw [hsum]; exact add_nonneg (hE_le_of_pos R hR) hsmul_1q
    exact opNorm_le_of_nonneg_of_le_smul_one (norm_nonneg R) (hEq_pos R hR) hle_one
  refine ⟨hq_mul, fun T ↦ ?_⟩
  obtain ⟨R₁, R₂, R₃, R₄, hr1, hr2, hr3, hr4, hn1, hn2, hn3, hn4, hTeq⟩ :=
    exists_decomp_four_nonneg T
  have hTeq' : (Eq T).1 = (Eq R₁).1 - (Eq R₂).1 + Complex.I • ((Eq R₃).1 - (Eq R₄).1) := by
    rw [hTeq, map_add, map_sub, map_smul, map_sub]; rfl
  rw [hTeq']
  calc _ ≤ ‖(Eq R₁).1 - (Eq R₂).1‖ + ‖Complex.I • ((Eq R₃).1 - (Eq R₄).1)‖ := norm_add_le _ _
    _ ≤ (‖(Eq R₁).1‖ + ‖(Eq R₂).1‖) + (‖(Eq R₃).1‖ + ‖(Eq R₄).1‖) := by
        rw [norm_smul, Complex.norm_I, one_mul]
        exact add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
    _ ≤ 4 * ‖T‖ := by
        linarith [hpos_bound R₁ hr1, hpos_bound R₂ hr2, hpos_bound R₃ hr3, hpos_bound R₄ hr4]

private lemma isInjective_of_exists_local_expectation
    {P : VonNeumannAlgebra H}
    (hloc : ∀ z : H →L[ℂ] H, z ∈ P → z ∈ P.commutant → IsStarProjection z → z ≠ 0 →
      ∃ (q : H →L[ℂ] H) (Eq : (H →L[ℂ] H) →ₗ[ℂ] P),
        q ∈ P ∧ q ∈ P.commutant ∧ IsStarProjection q ∧ q ≠ 0 ∧ q * z = q ∧
        (∀ T, 0 ≤ T → 0 ≤ (Eq T).1) ∧
        (Eq 1).1 = q ∧
        (∀ (a : P) T, Eq (a.1 * T) = a * Eq T) ∧
        (∀ T (a : P), Eq (T * a.1) = Eq T * a)) :
    P.IsInjective := by
  let HasLocalExp (q : H →L[ℂ] H) : Prop :=
    q ∈ P ∧ q ∈ P.commutant ∧ IsStarProjection q ∧ q ≠ 0 ∧
      ∃ Eq : (H →L[ℂ] H) →ₗ[ℂ] P,
        (∀ T, 0 ≤ T → 0 ≤ (Eq T).1) ∧ (Eq 1).1 = q ∧
        (∀ (a : P) T, Eq (a.1 * T) = a * Eq T) ∧
        (∀ T (a : P), Eq (T * a.1) = Eq T * a)
  let S_fam : Set (Set (H →L[ℂ] H)) :=
    {F | (∀ q ∈ F, HasLocalExp q) ∧
      ∀ q₁ ∈ F, ∀ q₂ ∈ F, q₁ ≠ q₂ → q₁ * q₂ = 0}
  have hchain : ∀ c ⊆ S_fam, IsChain (· ⊆ ·) c →
      ∃ ub ∈ S_fam, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hch
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · rintro q ⟨s, hs, hq⟩; exact (hcS hs).1 q hq
    · rintro q₁ ⟨s₁, hs₁, hq₁⟩ q₂ ⟨s₂, hs₂, hq₂⟩ hne
      rcases hch.total hs₁ hs₂ with h12 | h21
      · exact (hcS hs₂).2 q₁ (h12 hq₁) q₂ hq₂ hne
      · exact (hcS hs₁).2 q₁ hq₁ q₂ (h21 hq₂) hne
  obtain ⟨F, hF_mem, hF_max⟩ := zorn_subset S_fam hchain
  let Hq : F → Submodule ℂ H := fun q ↦ q.1.range
  have hHq_closed : ∀ q : F, IsClosed (Hq q : Set H) := fun q ↦
    ContinuousLinearMap.IsIdempotentElem.isClosed_range (hF_mem.1 q.1 q.2).2.2.1.isIdempotentElem
  let _ : ∀ q : F, CompleteSpace (Hq q) := fun q ↦ (hHq_closed q).completeSpace_coe
  have hOrtho : OrthogonalFamily ℂ (fun q : F ↦ Hq q) (fun q : F ↦ (Hq q).subtypeₗᵢ) := by
    intro q₁ q₂ hne x y
    obtain ⟨ξ, hξ⟩ := x.2; obtain ⟨η, hη⟩ := y.2
    change ⟪x.1, y.1⟫_ℂ = 0
    rw [← hξ, ← hη]
    change ⟪q₁.1 ξ, q₂.1 η⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint q₁.1,
      (hF_mem.1 q₁.1 q₁.2).2.2.1.isSelfAdjoint,
      ← mul_apply_eq_comp, hF_mem.2 q₁.1 q₁.2 q₂.1 q₂.2 (fun h ↦ hne (Subtype.ext h)),
      zero_apply, inner_zero_right]
  let supSub : Submodule ℂ H := (⨆ q : F, Hq q).topologicalClosure
  let _ : CompleteSpace supSub := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let pSup : H →L[ℂ] H := supSub.starProjection
  have hsup_comm : ∀ R : H →L[ℂ] H,
      (∀ q : F, R * q.1 = q.1 * R ∧ star R * q.1 = q.1 * star R) →
      R * pSup = pSup * R := fun R hR ↦ by
    have hinv : ∀ S : H →L[ℂ] H, (∀ q : F, S * q.1 = q.1 * S) →
        ∀ v ∈ supSub, S v ∈ supSub := fun S hS v hv ↦ by
      have hcl : IsClosed (S ⁻¹' (supSub : Set H)) :=
        (Submodule.isClosed_topologicalClosure _).preimage S.continuous
      have hsub : ((⨆ q : F, Hq q : Submodule ℂ H) : Set H) ⊆ S ⁻¹' (supSub : Set H) := by
        have hle : (⨆ q : F, Hq q) ≤ supSub.comap S.toLinearMap := by
          rw [iSup_le_iff]; intro q
          rintro _ ⟨ξ, rfl⟩
          change S (q.1 ξ) ∈ supSub
          have hSq := DFunLike.congr_fun (hS q) ξ
          simp only [mul_apply_eq_comp] at hSq
          rw [hSq]
          exact Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem q ⟨S ξ, rfl⟩)
        exact fun w hw ↦ hle hw
      exact closure_minimal hsub hcl hv
    ext1 v; apply ext_inner_left ℂ; intro w
    have hinv1 : pSup (R (pSup v)) = R (pSup v) :=
      Submodule.starProjection_eq_self_iff.mpr
        (hinv R (fun q ↦ (hR q).1) _ (Submodule.starProjection_apply_mem supSub v))
    have hinv2 : pSup ((star R) (pSup w)) = (star R) (pSup w) :=
      Submodule.starProjection_eq_self_iff.mpr
        (hinv (star R) (fun q ↦ (hR q).2) _ (Submodule.starProjection_apply_mem supSub w))
    calc ⟪w, (R * pSup) v⟫_ℂ
        = ⟪w, pSup (R (pSup v))⟫_ℂ := by rw [mul_apply_eq_comp, hinv1]
      _ = ⟪pSup w, R (pSup v)⟫_ℂ :=
            (Submodule.inner_starProjection_left_eq_right supSub w _).symm
      _ = ⟪(star R) (pSup w), pSup v⟫_ℂ := by
            rw [ContinuousLinearMap.star_eq_adjoint R,
              ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪pSup ((star R) (pSup w)), v⟫_ℂ :=
            (Submodule.inner_starProjection_left_eq_right supSub _ v).symm
      _ = ⟪(star R) (pSup w), v⟫_ℂ := by rw [hinv2]
      _ = ⟪pSup w, R v⟫_ℂ := by
            rw [ContinuousLinearMap.star_eq_adjoint R,
              ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪w, (pSup * R) v⟫_ℂ := by
            rw [mul_apply_eq_comp,
              Submodule.inner_starProjection_left_eq_right supSub w (R v)]
  have hpSup_P : pSup ∈ P := by
    rw [← commutant_commutant P, mem_commutant_iff]
    intro R hR
    exact hsup_comm R fun q ↦
      ⟨(mem_commutant_iff.mp hR q.1 (hF_mem.1 q.1 q.2).1).symm,
        (mem_commutant_iff.mp (star_mem hR) q.1 (hF_mem.1 q.1 q.2).1).symm⟩
  have hpSup_P' : pSup ∈ P.commutant := by
    rw [mem_commutant_iff]
    intro a ha
    exact hsup_comm a fun q ↦
      ⟨mem_commutant_iff.mp (hF_mem.1 q.1 q.2).2.1 a ha,
        mem_commutant_iff.mp (hF_mem.1 q.1 q.2).2.1 (star a) (star_mem ha)⟩
  let z : H →L[ℂ] H := 1 - pSup
  have hz_zero : z = 0 := by
    by_contra hzne
    have hzP : z ∈ P := sub_mem (one_mem P) hpSup_P
    have hzP' : z ∈ P.commutant := sub_mem (one_mem P.commutant) hpSup_P'
    have hz_proj : IsStarProjection z := isStarProjection_starProjection.one_sub
    obtain ⟨q', Eq', hq'P, hq'P', hq'proj, hq'ne, hq'z, hEq'pos, hEq'one, hEq'l, hEq'r⟩ :=
      hloc z hzP hzP' hz_proj hzne
    have hq'_ortho : ∀ q ∈ F, q' * q = 0 ∧ q * q' = 0 := fun q hq ↦ by
      have hqp : pSup * q = q := by
        ext1 ξ
        exact Submodule.starProjection_eq_self_iff.mpr
          (Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem ⟨q, hq⟩ ⟨ξ, rfl⟩))
      have hzq : z * q = 0 := by
        dsimp only [z]; rw [sub_mul, one_mul, hqp, sub_self]
      have h1 : q' * q = 0 := by rw [← hq'z, mul_assoc, hzq, mul_zero]
      have h2 : q * q' = 0 := by
        have hst := congrArg star h1
        rw [star_mul, star_zero, hq'proj.isSelfAdjoint, (hF_mem.1 q hq).2.2.1.isSelfAdjoint] at hst
        exact hst
      exact ⟨h1, h2⟩
    have hq'_not : q' ∉ F := fun hmem ↦ by
      have h0 := (hq'_ortho q' hmem).1
      rw [hq'proj.isIdempotentElem.eq] at h0
      exact hq'ne h0
    have hF'_mem : insert q' F ∈ S_fam := by
      refine ⟨?_, ?_⟩
      · rintro q (rfl | hq)
        · exact ⟨hq'P, hq'P', hq'proj, hq'ne, Eq', hEq'pos, hEq'one, hEq'l, hEq'r⟩
        · exact hF_mem.1 q hq
      · rintro q₁ (rfl | hq₁) q₂ (rfl | hq₂) hne
        · exact (hne rfl).elim
        · exact (hq'_ortho q₂ hq₂).1
        · exact (hq'_ortho q₁ hq₁).2
        · exact hF_mem.2 q₁ hq₁ q₂ hq₂ hne
    exact hq'_not (hF_max hF'_mem (Set.subset_insert q' F) (Set.mem_insert q' F))
  have hRange_top : LinearMap.range hOrtho.linearIsometry.toLinearMap = ⊤ := by
    rw [hOrtho.range_linearIsometry]
    have heq : (⨆ q : F, LinearMap.range (Hq q).subtypeₗᵢ.toLinearMap).topologicalClosure =
        supSub := by
      congr 1; exact iSup_congr fun q ↦ by ext ξ; simp [Hq]
    rw [heq, eq_top_iff]; intro ξ _
    have hp1 : pSup = 1 := sub_eq_zero.mp hz_zero |>.symm
    have h1 : pSup ξ = ξ := by rw [hp1, one_apply_eq_self]
    exact Submodule.starProjection_eq_self_iff.mp h1
  let U : lp (fun q : F ↦ Hq q) 2 ≃ₗᵢ[ℂ] H :=
    LinearIsometryEquiv.ofSurjective hOrtho.linearIsometry
      (LinearMap.range_eq_top.mp hRange_top)
  have hU_symm_apply : ∀ (ξ : H) (q : F), (U.symm ξ q).1 = q.1 ξ := by
    intro ξ q
    have hsum : HasSum (fun r : F ↦ (U.symm ξ r).1) ξ := by
      have h0 := hOrtho.hasSum_linearIsometry (U.symm ξ)
      have hUeq : hOrtho.linearIsometry (U.symm ξ) = ξ := U.apply_symm_apply ξ
      simpa only [Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype, hUeq] using h0
    have hsum_q : HasSum (fun r : F ↦ q.1 (U.symm ξ r).1) (q.1 ξ) :=
      hsum.map q.1.toLinearMap q.1.continuous
    have hterm : ∀ r : F, r ≠ q → q.1 (U.symm ξ r).1 = 0 := fun r hr ↦ by
      obtain ⟨w, hw⟩ := (U.symm ξ r).2
      rw [← hw]
      change q.1 (r.1 w) = 0
      rw [← mul_apply_eq_comp,
        hF_mem.2 q.1 q.2 r.1 r.2 (fun h ↦ hr (Subtype.ext h.symm)), zero_apply]
    have hself : q.1 (U.symm ξ q).1 = (U.symm ξ q).1 := by
      obtain ⟨w, hw⟩ := (U.symm ξ q).2
      rw [← hw]
      change q.1 (q.1 w) = q.1 w
      rw [← mul_apply_eq_comp, (hF_mem.1 q.1 q.2).2.2.1.isIdempotentElem.eq]
    rw [← hself]
    exact (hasSum_single q hterm).unique hsum_q
  let Eq : F → ((H →L[ℂ] H) →ₗ[ℂ] P) := fun q ↦ (hF_mem.1 q.1 q.2).2.2.2.2.choose
  have hEq_spec (q : F) := (hF_mem.1 q.1 q.2).2.2.2.2.choose_spec
  have hEq_rn (q : F) := local_expectation_range_and_norm
    (hF_mem.1 q.1 q.2).2.1 (hF_mem.1 q.1 q.2).2.2.1 (Eq q) (hEq_spec q).1 (hEq_spec q).2.1
  have hEq_range : ∀ (q : F) (T : H →L[ℂ] H) (ξ : H), (Eq q T).1 ξ ∈ Hq q := fun q T ξ ↦ by
    rw [← (hEq_rn q).1 T]; exact ⟨(Eq q T).1 ξ, rfl⟩
  have hEq_norm : ∀ (q : F) (T : H →L[ℂ] H), ‖(Eq q T).1‖ ≤ 4 * ‖T‖ := fun q T ↦ (hEq_rn q).2 T
  have hmem_block : ∀ (T : H →L[ℂ] H) (f : lp (fun q : F ↦ Hq q) 2),
      Memℓp (fun q : F ↦ (⟨(Eq q T).1 (f q).1, hEq_range q T (f q).1⟩ : Hq q)) 2 :=
    fun T f ↦ by
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), h2]
      have hf := (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      rw [h2] at hf
      refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun q ↦ ?_)
        (hf.mul_left ((4 * ‖T‖) ^ 2))
      have hle : ‖(Eq q T).1 (f q).1‖ ≤ (4 * ‖T‖) * ‖f q‖ :=
        ((Eq q T).1.le_opNorm (f q).1).trans
          (mul_le_mul_of_nonneg_right (hEq_norm q T) (norm_nonneg (f q)))
      calc ‖(⟨(Eq q T).1 (f q).1, hEq_range q T (f q).1⟩ : Hq q)‖ ^ (2 : ℝ)
          = ‖(Eq q T).1 (f q).1‖ ^ (2 : ℕ) := Real.rpow_two _
        _ ≤ ((4 * ‖T‖) * ‖f q‖) ^ (2 : ℕ) := by gcongr
        _ = (4 * ‖T‖) ^ 2 * ‖f q‖ ^ (2 : ℝ) := by rw [mul_pow, Real.rpow_two]
  let blockOp (T : H →L[ℂ] H) : lp (fun q : F ↦ Hq q) 2 →L[ℂ] lp (fun q : F ↦ Hq q) 2 :=
    LinearMap.mkContinuous
      { toFun := fun f ↦
          ⟨fun q ↦ ⟨(Eq q T).1 (f q).1, hEq_range q T (f q).1⟩, hmem_block T f⟩
        map_add' := fun f g ↦
          Subtype.ext (funext fun q ↦ Subtype.ext (map_add (Eq q T).1 (f q).1 (g q).1))
        map_smul' := fun c f ↦
          Subtype.ext (funext fun q ↦ Subtype.ext (map_smul (Eq q T).1 c (f q).1)) }
      (4 * ‖T‖) fun f ↦ by
        have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
        let g : lp (fun q : F ↦ Hq q) 2 :=
          ⟨fun q ↦ ⟨(Eq q T).1 (f q).1, hEq_range q T (f q).1⟩, hmem_block T f⟩
        change ‖g‖ ≤ 4 * ‖T‖ * ‖f‖
        have hsq : ‖g‖ ^ 2 ≤ (4 * ‖T‖ * ‖f‖) ^ 2 := by
          have hg_sum := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) g
          have hf_sum := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
          rw [h2] at hg_sum hf_sum
          have hgs : Summable fun q ↦ ‖g q‖ ^ (2 : ℝ) := by
            simpa [h2] using (lp.memℓp g).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
          have hfs : Summable fun q ↦ ‖f q‖ ^ (2 : ℝ) := by
            simpa [h2] using (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
          have hle : ∑' q, ‖g q‖ ^ (2 : ℝ) ≤
              ∑' q, ((4 * ‖T‖) ^ 2 * ‖f q‖ ^ (2 : ℝ)) :=
            hgs.tsum_le_tsum (fun q ↦ by
              have hle' : ‖(Eq q T).1 (f q).1‖ ≤ (4 * ‖T‖) * ‖f q‖ :=
                ((Eq q T).1.le_opNorm (f q).1).trans
                  (mul_le_mul_of_nonneg_right (hEq_norm q T) (norm_nonneg (f q)))
              calc ‖g q‖ ^ (2 : ℝ) = ‖(Eq q T).1 (f q).1‖ ^ (2 : ℕ) := Real.rpow_two _
                _ ≤ ((4 * ‖T‖) * ‖f q‖) ^ (2 : ℕ) := by gcongr
                _ = (4 * ‖T‖) ^ 2 * ‖f q‖ ^ (2 : ℝ) := by rw [mul_pow, Real.rpow_two])
              (hfs.mul_left _)
          rw [tsum_mul_left] at hle
          calc ‖g‖ ^ (2 : ℕ) = ‖g‖ ^ (2 : ℝ) := (Real.rpow_two _).symm
            _ = ∑' q, ‖g q‖ ^ (2 : ℝ) := hg_sum
            _ ≤ (4 * ‖T‖) ^ 2 * ∑' q, ‖f q‖ ^ (2 : ℝ) := hle
            _ = (4 * ‖T‖) ^ 2 * ‖f‖ ^ (2 : ℝ) := by rw [← hf_sum]
            _ = (4 * ‖T‖) ^ 2 * ‖f‖ ^ (2 : ℕ) := by rw [Real.rpow_two]
            _ = (4 * ‖T‖ * ‖f‖) ^ 2 := (mul_pow _ _ _).symm
        exact le_of_sq_le_sq_nonneg (by positivity) hsq
  let E_op (T : H →L[ℂ] H) : H →L[ℂ] H :=
    (U.toLinearIsometry.toContinuousLinearMap.comp (blockOp T)).comp
      U.symm.toLinearIsometry.toContinuousLinearMap
  have hE_coord : ∀ (T : H →L[ℂ] H) (ξ : H) (q : F),
      (U.symm (E_op T ξ) q).1 = (Eq q T).1 (q.1 ξ) := fun T ξ q ↦ by
    change (U.symm (U (blockOp T (U.symm ξ))) q).1 = (Eq q T).1 (q.1 ξ)
    rw [U.symm_apply_apply]
    change (Eq q T).1 (U.symm ξ q).1 = (Eq q T).1 (q.1 ξ)
    rw [hU_symm_apply]
  have hE_mem : ∀ T : H →L[ℂ] H, E_op T ∈ P := by
    intro T
    rw [← commutant_commutant P, mem_commutant_iff]
    intro R hR
    ext1 ξ
    apply U.symm.injective
    refine Subtype.ext (funext fun q ↦ Subtype.ext ?_)
    have hRq : R * q.1 = q.1 * R := (mem_commutant_iff.mp hR q.1 (hF_mem.1 q.1 q.2).1).symm
    have hREq : R * (Eq q T).1 = (Eq q T).1 * R :=
      (mem_commutant_iff.mp hR (Eq q T).1 (Eq q T).2).symm
    change (U.symm (R (E_op T ξ)) q).1 = (U.symm (E_op T (R ξ)) q).1
    rw [hU_symm_apply, hE_coord]
    have h1 := DFunLike.congr_fun hRq (E_op T ξ)
    have h2 := DFunLike.congr_fun hRq ξ
    have h3 := DFunLike.congr_fun hREq (q.1 ξ)
    simp only [mul_apply_eq_comp] at h1 h2 h3
    rw [← h1, ← hU_symm_apply (E_op T ξ) q, hE_coord, ← h2, h3]
  let E_lin : (H →L[ℂ] H) →ₗ[ℂ] P :=
    { toFun := fun T ↦ ⟨E_op T, hE_mem T⟩
      map_add' := fun T₁ T₂ ↦ Subtype.ext <| by
        ext1 ξ; apply U.symm.injective
        refine Subtype.ext (funext fun q ↦ Subtype.ext ?_)
        change (U.symm (E_op (T₁ + T₂) ξ) q).1 = (U.symm (E_op T₁ ξ + E_op T₂ ξ) q).1
        rw [map_add, lp.coeFn_add, Pi.add_apply, Submodule.coe_add, hE_coord, hE_coord,
          hE_coord, map_add]
        rfl
      map_smul' := fun c T ↦ Subtype.ext <| by
        ext1 ξ; apply U.symm.injective
        refine Subtype.ext (funext fun q ↦ Subtype.ext ?_)
        change (U.symm (E_op (c • T) ξ) q).1 = (U.symm (c • E_op T ξ) q).1
        rw [map_smul, lp.coeFn_smul, Pi.smul_apply, Submodule.coe_smul, hE_coord, hE_coord,
          map_smul]
        rfl }
  refine isInjective_of_expectation E_lin ?_ ?_ ?_ ?_
  · intro T hT
    change 0 ≤ E_op T
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · have hinner : ∀ u v : H, ⟪E_op T u, v⟫_ℂ =
          ∑' q : F, ⟪(Eq q T).1 (q.1 u), q.1 v⟫_ℂ := fun u v ↦ by
        rw [← U.symm.inner_map_map, lp.inner_eq_tsum]
        congr 1; funext q
        change ⟪(U.symm (E_op T u) q).1, (U.symm v q).1⟫_ℂ = _
        rw [hE_coord, hU_symm_apply]
      have hinner2 : ∀ u v : H, ⟪u, E_op T v⟫_ℂ =
          ∑' q : F, ⟪q.1 u, (Eq q T).1 (q.1 v)⟫_ℂ := fun u v ↦ by
        rw [← U.symm.inner_map_map, lp.inner_eq_tsum]
        congr 1; funext q
        change ⟪(U.symm u q).1, (U.symm (E_op T v) q).1⟫_ℂ = _
        rw [hE_coord, hU_symm_apply]
      change ⟪E_op T x, y⟫_ℂ = ⟪x, E_op T y⟫_ℂ
      rw [hinner, hinner2]
      congr 1; funext q
      exact (ContinuousLinearMap.nonneg_iff_isPositive.mp ((hEq_spec q).1 T hT)).isSymmetric _ _
    · change 0 ≤ ⟪E_op T x, x⟫_ℂ
      rw [← U.symm.inner_map_map, lp.inner_eq_tsum]
      have hterm : (fun q : F ↦ ⟪U.symm (E_op T x) q, U.symm x q⟫_ℂ) =
          fun q : F ↦ ⟪(Eq q T).1 (q.1 x), q.1 x⟫_ℂ := by
        funext q
        change ⟪(U.symm (E_op T x) q).1, (U.symm x q).1⟫_ℂ = _
        rw [hE_coord, hU_symm_apply]
      rw [hterm]
      have hsum : Summable fun q : F ↦ ⟪(Eq q T).1 (q.1 x), q.1 x⟫_ℂ := by
        rw [← hterm]; exact lp.summable_inner _ _
      have hnn : ∀ q : F, 0 ≤ ⟪(Eq q T).1 (q.1 x), q.1 x⟫_ℂ := fun q ↦
        (ContinuousLinearMap.nonneg_iff_isPositive.mp ((hEq_spec q).1 T hT)).inner_nonneg_left _
      rw [Complex.le_def]
      have hre_sum : (∑' q : F, ⟪(Eq q T).1 (q.1 x), q.1 x⟫_ℂ).re =
          ∑' q : F, (⟪(Eq q T).1 (q.1 x), q.1 x⟫_ℂ).re :=
        Complex.reCLM.map_tsum hsum
      have him_sum : (∑' q : F, ⟪(Eq q T).1 (q.1 x), q.1 x⟫_ℂ).im =
          ∑' q : F, (⟪(Eq q T).1 (q.1 x), q.1 x⟫_ℂ).im :=
        Complex.imCLM.map_tsum hsum
      refine ⟨?_, ?_⟩
      · rw [Complex.zero_re, hre_sum]
        exact tsum_nonneg fun q ↦ (Complex.le_def.mp (hnn q)).1
      · rw [Complex.zero_im, him_sum]
        have hzero : (fun q : F ↦ (⟪(Eq q T).1 (q.1 x), q.1 x⟫_ℂ).im) = fun _ ↦ 0 :=
          funext fun q ↦ (Complex.le_def.mp (hnn q)).2.symm
        rw [hzero, tsum_zero]
  · apply Subtype.ext; ext1 ξ; apply U.symm.injective
    refine Subtype.ext (funext fun q ↦ Subtype.ext ?_)
    change (U.symm (E_op 1 ξ) q).1 = (U.symm ξ q).1
    rw [hE_coord, (hEq_spec q).2.1, ← mul_apply_eq_comp,
      (hF_mem.1 q.1 q.2).2.2.1.isIdempotentElem.eq, hU_symm_apply]
  · intro a T
    apply Subtype.ext; ext1 ξ; apply U.symm.injective
    refine Subtype.ext (funext fun q ↦ Subtype.ext ?_)
    change (U.symm (E_op (a.1 * T) ξ) q).1 = (U.symm (a.1 (E_op T ξ)) q).1
    rw [hE_coord, (hEq_spec q).2.2.1 a T, hU_symm_apply]
    have haq := DFunLike.congr_fun
      (mem_commutant_iff.mp (hF_mem.1 q.1 q.2).2.1 a.1 a.2) (E_op T ξ)
    simp only [mul_apply_eq_comp] at haq
    rw [← haq, ← hU_symm_apply (E_op T ξ) q, hE_coord]; rfl
  · intro T a
    apply Subtype.ext; ext1 ξ; apply U.symm.injective
    refine Subtype.ext (funext fun q ↦ Subtype.ext ?_)
    change (U.symm (E_op (T * a.1) ξ) q).1 = (U.symm (E_op T (a.1 ξ)) q).1
    rw [hE_coord, hE_coord, (hEq_spec q).2.2.2 T a]
    have haq := DFunLike.congr_fun
      (mem_commutant_iff.mp (hF_mem.1 q.1 q.2).2.1 a.1 a.2) ξ
    simp only [mul_apply_eq_comp] at haq
    rw [← haq]; rfl

end AbstractLocalGluing

section CentralStateToInjective

variable {G : Type*} [Group G]

private lemma centralState_sesquilinear_bound_pos
    {P : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hPM : P ≤ groupVonNeumannAlgebra G)
    {Φ : (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) →ₗ[ℂ] ℂ}
    (hΦ_pos : ∀ T, 0 ≤ T → 0 ≤ Φ T)
    {C : ℝ} (hC : 0 ≤ C)
    (hΦ_dom : ∀ a : P, 0 ≤ a.1 → (Φ a.1).re ≤ C * (groupTrace G ⟨a.1, hPM a.2⟩).re)
    {S : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2} (hS : 0 ≤ S) (a b : P) :
    ‖Φ (star a.1 * S * b.1)‖ ≤
      C * ‖S‖ * ‖a.1 (groupDelta (1 : G))‖ * ‖b.1 (groupDelta (1 : G))‖ := by
  have hS_sa : IsSelfAdjoint S :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hS).isSelfAdjoint
  let R := cfc (Real.sqrt : ℝ → ℝ) S
  have hR_sa : star R = R :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (cfc_nonneg fun _ _ ↦ Real.sqrt_nonneg _)).isSelfAdjoint
  have hR_sq : R * R = S := by
    rw [← cfc_mul (f := Real.sqrt) (g := Real.sqrt) (a := S)]
    rw [cfc_congr (fun t ht ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hS ht)),
      cfc_id' ℝ S (ha := hS_sa)]
  have hfac : ∀ u v : P, star u.1 * S * v.1 = star (R * u.1) * (R * v.1) := fun u v ↦ by
    calc star u.1 * S * v.1 = star u.1 * (R * R) * v.1 := by rw [hR_sq]
      _ = (star u.1 * R) * (R * v.1) := by simp only [mul_assoc]
      _ = star (R * u.1) * (R * v.1) := by rw [star_mul, hR_sa]
  have hcs := posLinear_cauchy_schwarz hΦ_pos (R * a.1) (R * b.1)
  rw [← hfac a b] at hcs
  have hR_bound : ∀ u : P,
      (Φ (star (R * u.1) * (R * u.1))).re ≤
        C * ‖S‖ * ‖u.1 (groupDelta (1 : G))‖ ^ 2 := by
    intro u
    rw [← hfac u u]
    have h2 := posLinear_re_conj_le hΦ_pos hS u.1
    have h3 := hΦ_dom (star u * u) (star_mul_self_nonneg u.1)
    have htr : (groupTrace G ⟨(star u * u).1, hPM (star u * u).2⟩).re =
        ‖u.1 (groupDelta (1 : G))‖ ^ 2 := by
      rw [groupTrace_apply]
      change (⟪groupDelta (1 : G), (star u.1 * u.1) (groupDelta (1 : G))⟫_ℂ).re = _
      have hxx : ⟪u.1 (groupDelta (1 : G)), u.1 (groupDelta (1 : G))⟫_ℂ =
          ((‖u.1 (groupDelta (1 : G))‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
      rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, hxx, Complex.ofReal_re]
    rw [htr] at h3
    calc (Φ (star u.1 * S * u.1)).re ≤ ‖S‖ * (Φ (star u.1 * u.1)).re := h2
      _ ≤ ‖S‖ * (C * ‖u.1 (groupDelta (1 : G))‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (norm_nonneg S)
      _ = C * ‖S‖ * ‖u.1 (groupDelta (1 : G))‖ ^ 2 := by ring
  have hprod : ‖Φ (star a.1 * S * b.1)‖ ^ 2 ≤
      (C * ‖S‖ * ‖a.1 (groupDelta (1 : G))‖ * ‖b.1 (groupDelta (1 : G))‖) ^ 2 := by
    calc ‖Φ (star a.1 * S * b.1)‖ ^ 2
        ≤ (Φ (star (R * a.1) * (R * a.1))).re *
          (Φ (star (R * b.1) * (R * b.1))).re := hcs
      _ ≤ (C * ‖S‖ * ‖a.1 (groupDelta (1 : G))‖ ^ 2) *
          (C * ‖S‖ * ‖b.1 (groupDelta (1 : G))‖ ^ 2) :=
          mul_le_mul (hR_bound a) (hR_bound b)
            (Complex.le_def.mp (hΦ_pos _ (star_mul_self_nonneg _))).1 (by positivity)
      _ = (C * ‖S‖ * ‖a.1 (groupDelta (1 : G))‖ *
          ‖b.1 (groupDelta (1 : G))‖) ^ 2 := by ring
  exact le_of_sq_le_sq_nonneg (by positivity) hprod

private lemma centralState_sesquilinear_bound
    {P : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hPM : P ≤ groupVonNeumannAlgebra G)
    {Φ : (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) →ₗ[ℂ] ℂ}
    (hΦ_pos : ∀ T, 0 ≤ T → 0 ≤ Φ T)
    {C : ℝ} (hC : 0 ≤ C)
    (hΦ_dom : ∀ a : P, 0 ≤ a.1 → (Φ a.1).re ≤ C * (groupTrace G ⟨a.1, hPM a.2⟩).re)
    (T : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) (a b : P) :
    ‖Φ (star a.1 * T * b.1)‖ ≤
      4 * C * ‖T‖ * ‖a.1 (groupDelta (1 : G))‖ * ‖b.1 (groupDelta (1 : G))‖ := by
  obtain ⟨T₁, T₂, T₃, T₄, h1, h2, h3, h4, hn1, hn2, hn3, hn4, hTeq⟩ :=
    exists_decomp_four_nonneg T
  let z₁ : ℂ := Φ (star a.1 * T₁ * b.1)
  let z₂ : ℂ := Φ (star a.1 * T₂ * b.1)
  let z₃ : ℂ := Φ (star a.1 * T₃ * b.1)
  let z₄ : ℂ := Φ (star a.1 * T₄ * b.1)
  have hexp : Φ (star a.1 * T * b.1) = z₁ - z₂ + Complex.I * (z₃ - z₄) := by
    dsimp only [z₁, z₂, z₃, z₄]
    rw [hTeq, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
      mul_sub, sub_mul, map_add, map_sub, map_smul, map_sub, smul_eq_mul]
  rw [hexp]
  let na : ℝ := ‖a.1 (groupDelta (1 : G))‖
  let nb : ℝ := ‖b.1 (groupDelta (1 : G))‖
  let M₀ : ℝ := C * ‖T‖ * na * nb
  have hle_M₀ : ∀ {S : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2},
      0 ≤ S → ‖S‖ ≤ ‖T‖ → ‖Φ (star a.1 * S * b.1)‖ ≤ M₀ := fun {S} hS hnS ↦
    (centralState_sesquilinear_bound_pos hPM hΦ_pos hC hΦ_dom hS a b).trans <|
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnS hC) (norm_nonneg _))
        (norm_nonneg _)
  have hb1 : ‖z₁‖ ≤ M₀ := hle_M₀ h1 hn1
  have hb2 : ‖z₂‖ ≤ M₀ := hle_M₀ h2 hn2
  have hb3 : ‖z₃‖ ≤ M₀ := hle_M₀ h3 hn3
  have hb4 : ‖z₄‖ ≤ M₀ := hle_M₀ h4 hn4
  have h4M : 4 * M₀ = 4 * C * ‖T‖ * na * nb := by dsimp only [M₀]; ring
  calc ‖z₁ - z₂ + Complex.I * (z₃ - z₄)‖
      ≤ ‖z₁ - z₂‖ + ‖Complex.I * (z₃ - z₄)‖ := norm_add_le _ _
    _ = ‖z₁ - z₂‖ + ‖z₃ - z₄‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ (‖z₁‖ + ‖z₂‖) + (‖z₃‖ + ‖z₄‖) := add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
    _ ≤ 4 * M₀ := by linarith
    _ = 4 * C * ‖T‖ * na * nb := h4M

private lemma exists_subL2_op_of_centralState
    {P : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hPM : P ≤ groupVonNeumannAlgebra G)
    {Φ : (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) →ₗ[ℂ] ℂ}
    (hΦ_pos : ∀ T, 0 ≤ T → 0 ≤ Φ T)
    (hΦ_cent : ∀ a ∈ P, ∀ T, Φ (a * T) = Φ (T * a))
    {C : ℝ} (hC : 0 ≤ C)
    (hΦ_dom : ∀ a : P, 0 ≤ a.1 → (Φ a.1).re ≤ C * (groupTrace G ⟨a.1, hPM a.2⟩).re)
    (T : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :
    ∃ y : P,
      (∀ a b : P,
        ⟪a.1 (groupDelta (1 : G)), y.1 (b.1 (groupDelta (1 : G)))⟫_ℂ =
          Φ (star a.1 * T * b.1)) ∧
      (0 ≤ T → 0 ≤ y.1) := by
  let H := lp (fun _ : G ↦ ℂ) 2
  let eP : P →ₗ[ℂ] subL2 P :=
    { toFun := fun a ↦ subL2Left a (subL2Delta P)
      map_add' := fun a b ↦ Subtype.ext (by
        change (a.1 + b.1) (groupDelta (1 : G)) =
          a.1 (groupDelta (1 : G)) + b.1 (groupDelta (1 : G))
        rw [add_apply])
      map_smul' := fun c a ↦ Subtype.ext (by
        change (c • a.1) (groupDelta (1 : G)) = c • a.1 (groupDelta (1 : G))
        rw [smul_apply]) }
  have hdenseP : DenseRange eP := by
    intro v
    have hv :
        v.1 ∈ closure ((fun a : H →L[ℂ] H ↦ a (groupDelta (1 : G))) '' (P : Set _)) := by
      rw [← coe_cyclicSubspace]; exact v.2
    rw [Metric.mem_closure_iff] at hv ⊢
    intro ε hε
    obtain ⟨w, ⟨a, ha, rfl⟩, hw⟩ := hv ε hε
    exact ⟨eP ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩, hw⟩
  let flin (b : P) : P →ₗ[ℂ] ℂ :=
    { toFun := fun a ↦ Φ (star b.1 * star T * a.1)
      map_add' := fun a₁ a₂ ↦ by
        change Φ (star b.1 * star T * (a₁.1 + a₂.1)) = _; rw [mul_add, map_add]
      map_smul' := fun c a ↦ by
        change Φ (star b.1 * star T * (c • a.1)) = c * _
        rw [mul_smul_comm, map_smul, smul_eq_mul] }
  let vec (b : P) : subL2 P :=
    (InnerProductSpace.toDual ℂ (subL2 P)).symm ((flin b).extendOfNorm eP)
  have hflin_bound : ∀ b x : P, ‖flin b x‖ ≤ (4 * C * ‖T‖ * ‖eP b‖) * ‖eP x‖ := by
    intro b x
    have h := centralState_sesquilinear_bound hPM hΦ_pos hC hΦ_dom (star T) b x
    rw [norm_star] at h
    have hnb : ‖eP b‖ = ‖b.1 (groupDelta (1 : G))‖ := rfl
    have hnx : ‖eP x‖ = ‖x.1 (groupDelta (1 : G))‖ := rfl
    change ‖Φ (star b.1 * star T * x.1)‖ ≤ (4 * C * ‖T‖ * ‖eP b‖) * ‖eP x‖
    rw [hnb, hnx]
    exact h
  have hvec_inner : ∀ b a : P, ⟪vec b, eP a⟫_ℂ = Φ (star b.1 * star T * a.1) := by
    intro b a
    change ⟪(InnerProductSpace.toDual ℂ (subL2 P)).symm ((flin b).extendOfNorm eP),
      eP a⟫_ℂ = flin b a
    rw [InnerProductSpace.toDual_symm_apply]
    exact LinearMap.extendOfNorm_eq hdenseP ⟨_, hflin_bound b⟩ a
  have hvec_symm : ∀ a b : P, ⟪eP a, vec b⟫_ℂ = Φ (star a.1 * T * b.1) := fun a b ↦ by
    rw [← inner_conj_symm, hvec_inner b a]
    have hpos_conj : ∀ Z : H →L[ℂ] H, Φ (star Z) = star (Φ Z) := fun Z ↦ by
      simpa using posLinear_conj_symm hΦ_pos (1 : H →L[ℂ] H) Z
    have hst : star (star b.1 * star T * a.1) = star a.1 * T * b.1 := by
      simp [star_mul, mul_assoc]
    rw [← Complex.star_def, ← hpos_conj, hst]
  have hvec_norm : ∀ b : P, ‖vec b‖ ≤ (4 * C * ‖T‖) * ‖eP b‖ := by
    intro b
    have h1 : ‖vec b‖ = ‖(flin b).extendOfNorm eP‖ := LinearIsometryEquiv.norm_map _ _
    rw [h1]
    exact LinearMap.opNorm_extendOfNorm_le hdenseP (by positivity) (hflin_bound b)
  have hvec_add : ∀ b₁ b₂ : P, vec (b₁ + b₂) = vec b₁ + vec b₂ := fun b₁ b₂ ↦ by
    apply ext_inner_left ℂ; intro ξ
    have hcl : IsClosed {w : subL2 P | ⟪w, vec (b₁ + b₂)⟫_ℂ = ⟪w, vec b₁ + vec b₂⟫_ℂ} :=
      isClosed_eq (continuous_id.inner continuous_const)
        (continuous_id.inner continuous_const)
    have hsub : Set.range eP ⊆
        {w : subL2 P | ⟪w, vec (b₁ + b₂)⟫_ℂ = ⟪w, vec b₁ + vec b₂⟫_ℂ} := by
      rintro _ ⟨a, rfl⟩
      change ⟪eP a, vec (b₁ + b₂)⟫_ℂ = ⟪eP a, vec b₁ + vec b₂⟫_ℂ
      rw [inner_add_right, hvec_symm, hvec_symm, hvec_symm]
      change Φ (star a.1 * T * (b₁.1 + b₂.1)) = _
      rw [mul_add, map_add]
    exact closure_minimal hsub hcl (hdenseP ξ)
  have hvec_smul : ∀ (c : ℂ) (b : P), vec (c • b) = c • vec b := fun c b ↦ by
    apply ext_inner_left ℂ; intro ξ
    have hcl : IsClosed {w : subL2 P | ⟪w, vec (c • b)⟫_ℂ = ⟪w, c • vec b⟫_ℂ} :=
      isClosed_eq (continuous_id.inner continuous_const)
        (continuous_id.inner continuous_const)
    have hsub : Set.range eP ⊆ {w : subL2 P | ⟪w, vec (c • b)⟫_ℂ = ⟪w, c • vec b⟫_ℂ} := by
      rintro _ ⟨a, rfl⟩
      change ⟪eP a, vec (c • b)⟫_ℂ = ⟪eP a, c • vec b⟫_ℂ
      rw [inner_smul_right, hvec_symm, hvec_symm]
      change Φ (star a.1 * T * (c • b.1)) = c * _
      rw [mul_smul_comm, map_smul, smul_eq_mul]
    exact closure_minimal hsub hcl (hdenseP ξ)
  let v_lin : P →ₗ[ℂ] subL2 P :=
    { toFun := vec, map_add' := hvec_add, map_smul' := hvec_smul }
  let S : subL2 P →L[ℂ] subL2 P := v_lin.extendOfNorm eP
  have hS : ∀ a b : P, ⟪eP a, S (eP b)⟫_ℂ = Φ (star a.1 * T * b.1) := fun a b ↦ by
    have hSb : S (eP b) = vec b :=
      LinearMap.extendOfNorm_eq hdenseP ⟨4 * C * ‖T‖, hvec_norm⟩ b
    rw [hSb, hvec_symm]
  have hS_comm : ∀ c : P, S * subL2Right hPM c = subL2Right hPM c * S := by
    intro c
    ext1 η; apply ext_inner_left ℂ; intro ξ
    have h1 : ∀ a : P, ⟪eP a, (S * subL2Right hPM c) η⟫_ℂ =
        ⟪eP a, (subL2Right hPM c * S) η⟫_ℂ := fun a ↦ by
      have hcl : IsClosed {w : subL2 P |
          ⟪eP a, (S * subL2Right hPM c) w⟫_ℂ = ⟪eP a, (subL2Right hPM c * S) w⟫_ℂ} :=
        isClosed_eq (continuous_const.inner (S * subL2Right hPM c).continuous)
          (continuous_const.inner (subL2Right hPM c * S).continuous)
      have hsub : Set.range eP ⊆ {w : subL2 P |
          ⟪eP a, (S * subL2Right hPM c) w⟫_ℂ = ⟪eP a, (subL2Right hPM c * S) w⟫_ℂ} := by
        rintro _ ⟨b, rfl⟩
        change ⟪eP a, S (subL2Right hPM c (eP b))⟫_ℂ =
          ⟪eP a, subL2Right hPM c (S (eP b))⟫_ℂ
        have hrb : subL2Right hPM c (eP b) = eP (b * c) := Subtype.ext <| by
          change rightMulOp ⟨c.1, hPM c.2⟩ (b.1 (groupDelta (1 : G))) =
            (b.1 * c.1) (groupDelta (1 : G))
          exact rightMulOp_apply_delta ⟨c.1, hPM c.2⟩ ⟨b.1, hPM b.2⟩
        have hst_r : (subL2Right hPM c).adjoint = subL2Right hPM (star c) := by
          rw [← ContinuousLinearMap.star_eq_adjoint]
          ext1 u; apply ext_inner_left ℂ; intro v
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
          change ⟪rightMulOp ⟨c.1, hPM c.2⟩ v.1, u.1⟫_ℂ =
            ⟪v.1, rightMulOp ⟨star c.1, hPM (star_mem c.2)⟩ u.1⟫_ℂ
          have hs : rightMulOp ⟨star c.1, hPM (star_mem c.2)⟩ =
              star (rightMulOp ⟨c.1, hPM c.2⟩) := (rightMulOp_star ⟨c.1, hPM c.2⟩).symm
          rw [hs, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
        have hra : subL2Right hPM (star c) (eP a) = eP (a * star c) := Subtype.ext <| by
          change rightMulOp ⟨star c.1, hPM (star_mem c.2)⟩ (a.1 (groupDelta (1 : G))) =
            (a.1 * star c.1) (groupDelta (1 : G))
          exact rightMulOp_apply_delta ⟨star c.1, hPM (star_mem c.2)⟩ ⟨a.1, hPM a.2⟩
        rw [hrb, hS a (b * c), ← ContinuousLinearMap.adjoint_inner_left, hst_r, hra,
          hS (a * star c) b]
        change Φ (star a.1 * T * (b.1 * c.1)) = Φ (star (a.1 * star c.1) * T * b.1)
        rw [star_mul, star_star, ← mul_assoc, ← hΦ_cent c.1 c.2 (star a.1 * T * b.1)]
        simp only [mul_assoc]
      exact closure_minimal hsub hcl (hdenseP η)
    have hcl2 : IsClosed {w : subL2 P |
        ⟪w, (S * subL2Right hPM c) η⟫_ℂ = ⟪w, (subL2Right hPM c * S) η⟫_ℂ} :=
      isClosed_eq (continuous_id.inner continuous_const)
        (continuous_id.inner continuous_const)
    exact closure_minimal (by rintro _ ⟨a, rfl⟩; exact h1 a) hcl2 (hdenseP ξ)
  obtain ⟨y, _, hy_sub, hy_pos⟩ := exists_lift_of_comm_subL2Right hPM S hS_comm
  refine ⟨y, fun a b ↦ ?_, fun hT ↦ hy_pos ?_⟩
  · have heq : subL2Left y (eP b) = S (eP b) := Subtype.ext (hy_sub (eP b))
    have h0 := hS a b
    rw [← heq] at h0
    exact h0
  · rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
    refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
    · have hsym_ab : ∀ a b : P,
          ⟪S (eP a), eP b⟫_ℂ = ⟪eP a, S (eP b)⟫_ℂ := fun a b ↦ by
        rw [← inner_conj_symm, hS b a, hS a b]
        have hTsa : star T = T :=
          (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).isSelfAdjoint
        have hpos_conj : ∀ Z : H →L[ℂ] H, Φ (star Z) = star (Φ Z) := fun Z ↦ by
          simpa using posLinear_conj_symm hΦ_pos (1 : H →L[ℂ] H) Z
        rw [← Complex.star_def, ← hpos_conj, star_mul, star_mul, star_star, hTsa, mul_assoc]
      have h1 : ∀ a : P, ⟪S (eP a), v⟫_ℂ = ⟪eP a, S v⟫_ℂ := fun a ↦ by
        have hcl : IsClosed {w : subL2 P | ⟪S (eP a), w⟫_ℂ = ⟪eP a, S w⟫_ℂ} :=
          isClosed_eq (continuous_const.inner continuous_id)
            (continuous_const.inner S.continuous)
        exact closure_minimal (by rintro _ ⟨b, rfl⟩; exact hsym_ab a b) hcl (hdenseP v)
      have hcl2 : IsClosed {w : subL2 P | ⟪S w, v⟫_ℂ = ⟪w, S v⟫_ℂ} :=
        isClosed_eq (S.continuous.inner continuous_const)
          (continuous_id.inner continuous_const)
      exact closure_minimal (by rintro _ ⟨a, rfl⟩; exact h1 a) hcl2 (hdenseP u)
    · have hcl : IsClosed {w : subL2 P | 0 ≤ ⟪S w, w⟫_ℂ} :=
        isClosed_le continuous_const (S.continuous.inner continuous_id)
      have hsub : Set.range eP ⊆ {w : subL2 P | 0 ≤ ⟪S w, w⟫_ℂ} := by
        rintro _ ⟨a, rfl⟩
        change 0 ≤ ⟪S (eP a), eP a⟫_ℂ
        rw [← inner_conj_symm, hS a a]
        have h0 := hΦ_pos _ (star_mul_mul_nonneg (a := a.1) hT)
        have him0 : (Φ (star a.1 * T * a.1)).im = 0 := (Complex.le_def.mp h0).2.symm
        have hconj : starRingEnd ℂ (Φ (star a.1 * T * a.1)) = Φ (star a.1 * T * a.1) :=
          Complex.conj_eq_iff_im.mpr him0
        rw [hconj]; exact h0
      exact closure_minimal hsub hcl (hdenseP u)

private lemma exists_bimodular_pos_map_of_centralState
    {P : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hPM : P ≤ groupVonNeumannAlgebra G)
    {Φ : (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) →ₗ[ℂ] ℂ}
    (hΦ_pos : ∀ T, 0 ≤ T → 0 ≤ Φ T)
    (hΦ_cent : ∀ a ∈ P, ∀ T, Φ (a * T) = Φ (T * a))
    {C : ℝ} (hC : 0 ≤ C)
    (hΦ_dom : ∀ a : P, 0 ≤ a.1 → (Φ a.1).re ≤ C * (groupTrace G ⟨a.1, hPM a.2⟩).re) :
    ∃ Ψ : (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) →ₗ[ℂ] P,
      (∀ T (a b : P),
        ⟪a.1 (groupDelta (1 : G)), (Ψ T).1 (b.1 (groupDelta (1 : G)))⟫_ℂ =
          Φ (star a.1 * T * b.1)) ∧
      (∀ T, 0 ≤ T → 0 ≤ (Ψ T).1) ∧
      (∀ (d : P) T, Ψ (d.1 * T) = d * Ψ T) ∧
      (∀ T (d : P), Ψ (T * d.1) = Ψ T * d) := by
  let H := lp (fun _ : G ↦ ℂ) 2
  have hex_Ψ : ∀ T : H →L[ℂ] H, ∃ y : P,
      (∀ a b : P,
        ⟪a.1 (groupDelta (1 : G)), y.1 (b.1 (groupDelta (1 : G)))⟫_ℂ =
          Φ (star a.1 * T * b.1)) ∧
      (0 ≤ T → 0 ≤ y.1) := fun T ↦
    exists_subL2_op_of_centralState hPM hΦ_pos hΦ_cent hC hΦ_dom T
  let Ψfun : (H →L[ℂ] H) → P := fun T ↦ (hex_Ψ T).choose
  have hΨ_inner : ∀ T (a b : P),
      ⟪a.1 (groupDelta (1 : G)), (Ψfun T).1 (b.1 (groupDelta (1 : G)))⟫_ℂ =
        Φ (star a.1 * T * b.1) :=
    fun T ↦ (hex_Ψ T).choose_spec.1
  have hΨ_pos : ∀ T, 0 ≤ T → 0 ≤ (Ψfun T).1 := fun T ↦ (hex_Ψ T).choose_spec.2
  have hΨ_uniq : ∀ {y₁ y₂ : P},
      (∀ a b : P,
        ⟪a.1 (groupDelta (1 : G)), y₁.1 (b.1 (groupDelta (1 : G)))⟫_ℂ =
          ⟪a.1 (groupDelta (1 : G)), y₂.1 (b.1 (groupDelta (1 : G)))⟫_ℂ) →
      y₁ = y₂ := by
    intro y₁ y₂ h
    apply Subtype.ext
    have hdiff : (y₁.1 - y₂.1) (groupDelta (1 : G)) = 0 := by
      have h1 := h (y₁ - y₂) 1
      change ⟪(y₁.1 - y₂.1) (groupDelta (1 : G)), y₁.1 ((1 : H →L[ℂ] H) (groupDelta (1 : G)))⟫_ℂ =
        ⟪(y₁.1 - y₂.1) (groupDelta (1 : G)), y₂.1 ((1 : H →L[ℂ] H) (groupDelta (1 : G)))⟫_ℂ at h1
      rw [one_apply_eq_self] at h1
      have hsub : (y₁.1 - y₂.1) (groupDelta (1 : G)) =
          y₁.1 (groupDelta (1 : G)) - y₂.1 (groupDelta (1 : G)) := sub_apply _ _ _
      have h0 : ⟪(y₁.1 - y₂.1) (groupDelta (1 : G)), (y₁.1 - y₂.1) (groupDelta (1 : G))⟫_ℂ = 0 := by
        calc ⟪(y₁.1 - y₂.1) (groupDelta (1 : G)), (y₁.1 - y₂.1) (groupDelta (1 : G))⟫_ℂ
            = ⟪(y₁.1 - y₂.1) (groupDelta (1 : G)),
                y₁.1 (groupDelta (1 : G)) - y₂.1 (groupDelta (1 : G))⟫_ℂ := by rw [← hsub]
          _ = 0 := by rw [inner_sub_right, h1, sub_self]
      exact inner_self_eq_zero.mp h0
    exact sub_eq_zero.mp (eq_zero_of_apply_groupDelta_one' (hPM (sub_mem y₁.2 y₂.2)) hdiff)
  have hΨ_add : ∀ T₁ T₂, Ψfun (T₁ + T₂) = Ψfun T₁ + Ψfun T₂ := fun T₁ T₂ ↦
    hΨ_uniq fun a b ↦ by
      rw [hΨ_inner]
      change Φ (star a.1 * (T₁ + T₂) * b.1) =
        ⟪a.1 (groupDelta (1 : G)), ((Ψfun T₁).1 + (Ψfun T₂).1) (b.1 (groupDelta (1 : G)))⟫_ℂ
      rw [mul_add, add_mul, map_add, add_apply, inner_add_right]
      exact congrArg₂ (· + ·) (hΨ_inner T₁ a b).symm (hΨ_inner T₂ a b).symm
  have hΨ_smul : ∀ (c : ℂ) T, Ψfun (c • T) = c • Ψfun T := fun c T ↦
    hΨ_uniq fun a b ↦ by
      rw [hΨ_inner]
      change Φ (star a.1 * (c • T) * b.1) =
        ⟪a.1 (groupDelta (1 : G)), (c • (Ψfun T).1) (b.1 (groupDelta (1 : G)))⟫_ℂ
      rw [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul,
        smul_apply, inner_smul_right, hΨ_inner T a b]
  have hΨ_l : ∀ (d : P) T, Ψfun (d.1 * T) = d * Ψfun T := fun d T ↦
    hΨ_uniq fun a b ↦ by
      rw [hΨ_inner]
      change Φ (star a.1 * (d.1 * T) * b.1) =
        ⟪a.1 (groupDelta (1 : G)), (d.1 * (Ψfun T).1) (b.1 (groupDelta (1 : G)))⟫_ℂ
      rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint d.1, ← mul_apply_eq_comp]
      have h2 := hΨ_inner T (star d * a) b
      change ⟪(star d.1 * a.1) (groupDelta (1 : G)),
        (Ψfun T).1 (b.1 (groupDelta (1 : G)))⟫_ℂ =
        Φ (star (star d.1 * a.1) * T * b.1) at h2
      rw [h2, star_mul, star_star]; simp only [mul_assoc]
  have hΨ_r : ∀ T (d : P), Ψfun (T * d.1) = Ψfun T * d := fun T d ↦
    hΨ_uniq fun a b ↦ by
      rw [hΨ_inner]
      change Φ (star a.1 * (T * d.1) * b.1) =
        ⟪a.1 (groupDelta (1 : G)), ((Ψfun T).1 * d.1) (b.1 (groupDelta (1 : G)))⟫_ℂ
      rw [mul_apply_eq_comp, ← mul_apply_eq_comp d.1 b.1]
      have h2 := hΨ_inner T a (d * b)
      change ⟪a.1 (groupDelta (1 : G)),
        (Ψfun T).1 ((d.1 * b.1) (groupDelta (1 : G)))⟫_ℂ =
        Φ (star a.1 * T * (d.1 * b.1)) at h2
      rw [h2]; simp only [mul_assoc]
  exact ⟨{ toFun := Ψfun, map_add' := hΨ_add, map_smul' := hΨ_smul },
    hΨ_inner, hΨ_pos, hΨ_l, hΨ_r⟩

/-- **Injectivity from central states:** if $P \le L(G)$ satisfies that for every nonzero central
projection $z \in \mathcal{Z}(P)$ there exists a $P$-central state $\Phi$ on
$\mathcal{B}(\ell^2(G))$ with $\Phi(z) > 0$ and $\Phi|_{P_+} \le C \tau_G$, then $P$ is
injective. -/
theorem isInjective_of_centralState {P : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hPM : P ≤ groupVonNeumannAlgebra G)
    (hcent : ∀ z : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2,
      z ∈ P → z ∈ P.commutant → IsStarProjection z → z ≠ 0 →
      ∃ (Φ : (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) →ₗ[ℂ] ℂ)
        (C : ℝ),
        0 ≤ C ∧
        (∀ T, 0 ≤ T → 0 ≤ Φ T) ∧
        (∀ a ∈ P, ∀ T, Φ (a * T) = Φ (T * a)) ∧
        (∀ a : P, 0 ≤ a.1 → (Φ a.1).re ≤ C * (groupTrace G ⟨a.1, hPM a.2⟩).re) ∧
        0 < (Φ z).re) :
    P.IsInjective := by
  refine isInjective_of_exists_local_expectation fun z hzP hzP' hz_proj hzne ↦ ?_
  obtain ⟨Φ, C, hC, hΦ_pos, hΦ_cent, hΦ_dom, hΦ_z⟩ := hcent z hzP hzP' hz_proj hzne
  obtain ⟨Ψ, hΨ_inner, hΨ_pos, hΨ_l, hΨ_r⟩ :=
    exists_bimodular_pos_map_of_centralState hPM hΦ_pos hΦ_cent hC hΦ_dom
  have hx_ne : (Ψ 1).1 * z ≠ 0 := by
    intro h0
    have h1 := hΨ_inner 1 ⟨z, hzP⟩ ⟨z, hzP⟩
    have h2 : (Ψ 1).1 (z (groupDelta (1 : G))) = 0 := by
      rw [← mul_apply_eq_comp, h0, zero_apply]
    rw [h2, inner_zero_right, mul_one, hz_proj.isSelfAdjoint, hz_proj.isIdempotentElem.eq] at h1
    rw [← h1, Complex.zero_re] at hΦ_z
    exact lt_irrefl 0 hΦ_z
  exact exists_local_expectation_of_bimodular hzP hzP' hz_proj Ψ hΨ_pos hΨ_l hΨ_r hx_ne

end CentralStateToInjective

end VonNeumannAlgebra
