module

public import PaperLib.Analysis.VonNeumannAlgebra.TypeClasses

import PaperLib.Analysis.VonNeumannAlgebra.UnitaryBorelLog
import Mathlib.Order.Zorn

/-!
# Maximal Abelian Subalgebra Subprojections in Type $\mathrm{II}_1$ von Neumann Algebras

This module proves (under standard Lean axioms) Kadison's MASA subprojection theorem
(Kadison 1984, Proposition 3.13 and Corollary 3.14): in any Type $\mathrm{II}_1$ concrete von
Neumann algebra `M` equipped with a maximal abelian self-adjoint subalgebra (MASA) `A` and a
normal faithful center-valued trace `τ : M →ₗ[ℂ] M.center`, every $*$-projection `p ∈ A` and every
scalar `r ∈ [0, 1]` admit a $*$-projection `q ∈ A` with `q ≤ p` and `τ q = (r : ℂ) • τ p`.

## Main results

* `PaperLib.VonNeumannAlgebra.center_le_of_isMaximalAbelianSubalgebra`: the center $Z(M)$ is
  contained in every MASA $A \le M$.
* `PaperLib.VonNeumannAlgebra.exists_subproj_not_central_mul_of_masa_isTypeII1`: every nonzero
  projection $p \in \mathcal{P}(A)$ admits a subprojection $g \in \mathcal{P}(A)$ not of the form
  $z p$ with $z \in Z(M)$.
* `PaperLib.VonNeumannAlgebra.exists_masa_subprojection_trace_le_half`: every nonzero projection
  $p \in \mathcal{P}(A)$ admits a nonzero subprojection $f \in \mathcal{P}(A)$ with
  $\tau(f) \le \frac{1}{2} \tau(p)$.
* `PaperLib.VonNeumannAlgebra.exists_masa_subprojection_trace_smul`: for every projection
  $p \in \mathcal{P}(A)$ and every $r \in [0, 1]$, there exists $q \in \mathcal{P}(A)$ with
  $q \le p$ and $\tau(q) = r \tau(p)$.
* `PaperLib.VonNeumannAlgebra.exists_masa_projection_trace_eq`: specialization to $p = 1$,
  producing $q \in \mathcal{P}(A)$ with $\tau(q) = r \cdot 1$.

## References

* R. V. Kadison, *Diagonalizing matrices*, Amer. J. Math. 106 (1984), Proposition 3.13 and
  Corollary 3.14.
-/

open scoped ComplexOrder InnerProductSpace

namespace PaperLib.VonNeumannAlgebra

open _root_.VonNeumannAlgebra

public section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Section 1: Algebraic and Positivity Helpers in $M$ and $Z(M)$ -/

private lemma center_nonneg_of_real_smul {M : VonNeumannAlgebra H} {x : M.center} {r : ℝ}
    (hr : 0 ≤ r) (hx : 0 ≤ x) : 0 ≤ (r : ℂ) • x := by
  obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
  have heq : (r : ℂ) • (star y * y) =
      star (((Real.sqrt r : ℝ) : ℂ) • y) * (((Real.sqrt r : ℝ) : ℂ) • y) := by
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_smul_comm,
      ← Complex.ofReal_mul, Real.mul_self_sqrt hr]
  rw [heq]
  exact star_mul_self_nonneg _

private lemma center_real_smul_le_smul {M : VonNeumannAlgebra H} {x y : M.center} {r : ℝ}
    (hr : 0 ≤ r) (hxy : x ≤ y) : (r : ℂ) • x ≤ (r : ℂ) • y := by
  have hsub : 0 ≤ (r : ℂ) • (y - x) := center_nonneg_of_real_smul hr (sub_nonneg.mpr hxy)
  rw [smul_sub] at hsub
  exact sub_nonneg.mp hsub

private lemma center_mul_nonneg_of_isStarProjection {M : VonNeumannAlgebra H}
    {z x : M.center} (hz : IsStarProjection z) (hx : 0 ≤ x) : 0 ≤ z * x := by
  obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
  have heq : z * (star y * y) = star (y * z) * (y * z) := by
    calc z * (star y * y)
        = (z * z) * (star y * y) := by rw [hz.isIdempotentElem.eq]
      _ = (z * star y) * (y * z) := by
          rw [mul_assoc, mul_comm_center z (star y * y), mul_assoc, mul_comm_center y z]
          simp only [mul_assoc]
      _ = star (y * z) * (y * z) := by rw [star_mul, hz.isSelfAdjoint.star_eq]
  rw [heq]
  exact star_mul_self_nonneg _

private lemma center_mul_le_of_isStarProjection {M : VonNeumannAlgebra H}
    {z x y : M.center} (hz : IsStarProjection z) (hxy : x ≤ y) : z * x ≤ z * y := by
  have hsub : 0 ≤ z * (y - x) := center_mul_nonneg_of_isStarProjection hz (sub_nonneg.mpr hxy)
  rw [mul_sub] at hsub
  exact sub_nonneg.mp hsub

private lemma center_mul_le_self_of_isStarProjection {M : VonNeumannAlgebra H}
    {z x : M.center} (hz : IsStarProjection z) (hx : 0 ≤ x) : z * x ≤ x := by
  have h1z : IsStarProjection (1 - z) :=
    (StarProjection.projLe_one_right z).isStarProjection_sub hz (.one M.center)
  have hsub : 0 ≤ (1 - z) * x := center_mul_nonneg_of_isStarProjection h1z hx
  rw [sub_mul, one_mul] at hsub
  exact sub_nonneg.mp hsub

private lemma isStarProjection_mul_of_commute {R : Type*} [Ring R] [StarRing R]
    {p q : R} (hp : IsStarProjection p) (hq : IsStarProjection q) (hcomm : p * q = q * p) :
    IsStarProjection (p * q) := by
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem]
    calc (p * q) * (p * q) = p * (q * p) * q := by simp only [mul_assoc]
      _ = p * (p * q) * q := by rw [← hcomm]
      _ = (p * p) * (q * q) := by simp only [mul_assoc]
      _ = p * q := by rw [hp.isIdempotentElem.eq, hq.isIdempotentElem.eq]
  · rw [IsSelfAdjoint, star_mul, hq.isSelfAdjoint.star_eq, hp.isSelfAdjoint.star_eq, hcomm]

private lemma isStarProjection_add_of_mul_eq_zero {R : Type*} [Ring R] [StarRing R]
    {p q : R} (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : p * q = 0) :
    IsStarProjection (p + q) := by
  have hqp : q * p = 0 := StarProjection.mul_eq_zero_symm_of_isStarProjection hp hq hpq
  refine ⟨?_, hp.isSelfAdjoint.add hq.isSelfAdjoint⟩
  rw [IsIdempotentElem, add_mul, mul_add, mul_add, hp.isIdempotentElem.eq,
    hq.isIdempotentElem.eq, hpq, hqp, add_zero, zero_add]

private lemma center_lift_comm {M : VonNeumannAlgebra H} (z : M.center) (x : M) :
    (⟨z.1, M.center_le z.2⟩ : M) * x = x * ⟨z.1, M.center_le z.2⟩ :=
  Subtype.ext (mul_comm_of_mem_center z.2 x.2)

private lemma isStarProjection_coe_lift {A B : VonNeumannAlgebra H} (hAB : A ≤ B) {p : A}
    (hp : IsStarProjection p) : IsStarProjection (⟨p.1, hAB p.2⟩ : B) :=
  ⟨Subtype.ext (congrArg (Subtype.val : A → H →L[ℂ] H) hp.isIdempotentElem.eq),
    Subtype.ext (congrArg (Subtype.val : A → H →L[ℂ] H) hp.isSelfAdjoint.star_eq)⟩

private lemma center_lift_isStarProjection {M : VonNeumannAlgebra H} {z : M.center}
    (hz : IsStarProjection z) : IsStarProjection (⟨z.1, M.center_le z.2⟩ : M) :=
  isStarProjection_coe_lift M.center_le hz

/-! ### Section 2: Center Containment and Non-Central Subprojections in a MASA -/

/-- The center $Z(M)$ of a concrete von Neumann algebra $M$ is contained in every maximal abelian
subalgebra (MASA) $A$ of $M$. -/
theorem center_le_of_isMaximalAbelianSubalgebra {M A : VonNeumannAlgebra H}
    (hA : IsMaximalAbelianSubalgebra M A) : M.center ≤ A := by
  calc M.center = relCommutant M M := (relCommutant_self_eq_center M).symm
    _ ≤ relCommutant M A := relCommutant_antitone_right hA.le
    _ = A := (isMaximalAbelianSubalgebra_iff.mp hA).2

/-- In a Type $\mathrm{II}_1$ concrete von Neumann algebra `M` with MASA `A`, every nonzero
$*$-projection `p ∈ A` admits a $*$-projection `g ∈ A` with `g ≤ p` that is not a central
multiple `z * p` of `p` for any `z ∈ Z(M)`. -/
theorem exists_subproj_not_central_mul_of_masa_isTypeII1
    {M A : VonNeumannAlgebra H} (hM : M.IsTypeII1) (hA : IsMaximalAbelianSubalgebra M A)
    {p : M} (hpA : (p : H →L[ℂ] H) ∈ A) (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    ∃ g : M, (g : H →L[ℂ] H) ∈ A ∧ IsStarProjection g ∧ StarProjection.ProjLe g p ∧
      ∀ z : M.center, g ≠ ⟨z.1, M.center_le z.2⟩ * p := by
  by_contra h
  push Not at h
  have hrel : relCommutant M A = A := (isMaximalAbelianSubalgebra_iff.mp hA).2
  have hcorner_mem : ∀ x : M, ((p * x * p : M) : H →L[ℂ] H) ∈ A := by
    intro x
    have hcommA : ((p * x * p : M) : H →L[ℂ] H) ∈ A.commutant := by
      refine mem_commutant_of_forall_commute_isStarProjection fun q hq ↦ ?_
      let qM : M := ⟨q.1, hA.le q.2⟩
      have hqM_proj : IsStarProjection qM := isStarProjection_coe_lift hA.le hq
      have hqMp : qM * p = p * qM := Subtype.ext (hA.isAbelian.comm q.2 hpA)
      let g : M := qM * p
      have hgA : (g : H →L[ℂ] H) ∈ A := mul_mem q.2 hpA
      have hg_proj : IsStarProjection g := isStarProjection_mul_of_commute hqM_proj hp hqMp
      have hgp : StarProjection.ProjLe g p := by
        rw [StarProjection.projLe_iff]
        dsimp only [g]
        rw [mul_assoc, hp.isIdempotentElem.eq]
      obtain ⟨z, hz⟩ := h g hgA hg_proj hgp
      let zM : M := ⟨z.1, M.center_le z.2⟩
      have hqp_z : qM * p = zM * p := hz
      have hpq_z : p * qM = zM * p := by rw [← hqMp, hqp_z]
      have hcomm_M : (p * x * p) * qM = qM * (p * x * p) := by
        calc (p * x * p) * qM = p * x * (p * qM) := by simp only [mul_assoc]
          _ = p * x * (zM * p) := by rw [hpq_z]
          _ = p * (x * zM) * p := by simp only [mul_assoc]
          _ = p * (zM * x) * p := by rw [← center_lift_comm z x]
          _ = (p * zM) * x * p := by simp only [mul_assoc]
          _ = (zM * p) * x * p := by rw [← center_lift_comm z p]
          _ = (qM * p) * x * p := by rw [← hqp_z]
          _ = qM * (p * x * p) := by simp only [mul_assoc]
      exact congrArg Subtype.val hcomm_M
    rw [← hrel]
    exact mem_relCommutant_iff.mpr ⟨(p * x * p).2, hcommA⟩
  have hp_ab : StarProjection.IsAbelianProjection p := by
    rw [StarProjection.isAbelianProjection_iff]
    refine ⟨hp, fun x y ↦ ?_⟩
    exact Subtype.ext (hA.isAbelian.comm (hcorner_mem x) (hcorner_mem y))
  exact hp0 (hM.eq_zero_of_isAbelianProjection hp_ab)

/-! ### Section 3: Trace Halving and Arbitrarily Small Trace Subprojections -/

/-- In a Type $\mathrm{II}_1$ concrete von Neumann algebra `M` with MASA `A` and center-valued
trace `τ`, every nonzero $*$-projection `p ∈ A` admits a nonzero $*$-projection `f ∈ A` with
`f ≤ p` and `τ f ≤ ((2 : ℝ)⁻¹ : ℂ) • τ p`. -/
theorem exists_masa_subprojection_trace_le_half
    {M A : VonNeumannAlgebra H} (hM : M.IsTypeII1) (hA : IsMaximalAbelianSubalgebra M A)
    {τ : M →ₗ[ℂ] M.center} (hτ : M.IsCenterValuedTrace τ)
    {p : M} (hpA : (p : H →L[ℂ] H) ∈ A) (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    ∃ f : M, (f : H →L[ℂ] H) ∈ A ∧ IsStarProjection f ∧ f ≠ 0 ∧ StarProjection.ProjLe f p ∧
      τ f ≤ (((2 : ℝ)⁻¹ : ℝ) : ℂ) • τ p := by
  obtain ⟨g, hgA, hg, hgp, hg_nc⟩ :=
    exists_subproj_not_central_mul_of_masa_isTypeII1 hM hA hpA hp hp0
  have hpg : IsStarProjection (p - g) := hgp.isStarProjection_sub hg hp
  let a : M.center := τ g - τ (p - g)
  have ha_sa : IsSelfAdjoint a := by
    refine IsSelfAdjoint.sub ?_ ?_
    · rw [IsSelfAdjoint, ← hτ.map_star, hg.isSelfAdjoint.star_eq]
    · rw [IsSelfAdjoint, ← hτ.map_star, hpg.isSelfAdjoint.star_eq]
  obtain ⟨w, hw_proj, _, _, hw_neg, hw_pos⟩ := exists_proj_selfAdjoint_sign_split ha_sa
  have h1w_proj : IsStarProjection (1 - w) :=
    (StarProjection.projLe_one_right w).isStarProjection_sub hw_proj (.one M.center)
  let wM : M := ⟨w.1, M.center_le w.2⟩
  have h1wM_eq : (1 - wM : M) = ⟨(1 - w).1, M.center_le (1 - w).2⟩ := Subtype.ext rfl
  have hwM_proj : IsStarProjection wM := center_lift_isStarProjection hw_proj
  have h1wM_proj : IsStarProjection (1 - wM) :=
    h1wM_eq ▸ center_lift_isStarProjection h1w_proj
  have hwA : (wM : H →L[ℂ] H) ∈ A := center_le_of_isMaximalAbelianSubalgebra hA w.2
  let f₁ : M := wM * g
  let f₂ : M := (1 - wM) * (p - g)
  let f : M := f₁ + f₂
  have hf₁_proj : IsStarProjection f₁ :=
    isStarProjection_mul_of_commute hwM_proj hg (center_lift_comm w g)
  have hf₂_proj : IsStarProjection f₂ := by
    dsimp only [f₂]
    rw [h1wM_eq]
    exact isStarProjection_mul_of_commute (center_lift_isStarProjection h1w_proj) hpg
      (center_lift_comm (1 - w) (p - g))
  have hw_orth : wM * (1 - wM) = 0 := by
    rw [mul_sub, mul_one, hwM_proj.isIdempotentElem.eq, sub_self]
  have hf₁₂_orth : f₁ * f₂ = 0 := by
    dsimp only [f₁, f₂]
    calc (wM * g) * ((1 - wM) * (p - g))
        = (wM * (g * (1 - wM))) * (p - g) := by simp only [mul_assoc]
      _ = (wM * ((1 - wM) * g)) * (p - g) := by
          rw [h1wM_eq, ← center_lift_comm (1 - w) g]
      _ = ((wM * (1 - wM)) * g) * (p - g) := by simp only [mul_assoc]
      _ = 0 := by rw [hw_orth, zero_mul, zero_mul]
  have hf_proj : IsStarProjection f :=
    isStarProjection_add_of_mul_eq_zero hf₁_proj hf₂_proj hf₁₂_orth
  have hfA : (f : H →L[ℂ] H) ∈ A :=
    add_mem (mul_mem hwA hgA) (mul_mem (sub_mem (one_mem A) hwA) (sub_mem hpA hgA))
  have hfp : StarProjection.ProjLe f p := by
    rw [StarProjection.projLe_iff]
    have hpgp : (p - g) * p = p - g := by
      rw [sub_mul, hp.isIdempotentElem.eq, hgp.mul_eq]
    dsimp only [f, f₁, f₂]
    rw [add_mul, mul_assoc, hgp.mul_eq, mul_assoc, hpgp]
  have hf0 : f ≠ 0 := by
    intro hfzero
    have hwg0 : wM * g = 0 := by
      have hmul := congrArg (wM * ·) hfzero
      rw [mul_zero] at hmul
      dsimp only [f, f₁, f₂] at hmul
      rw [mul_add, ← mul_assoc, hwM_proj.isIdempotentElem.eq, ← mul_assoc, hw_orth, zero_mul,
        add_zero] at hmul
      exact hmul
    have h1wpg0 : (1 - wM) * (p - g) = 0 := by
      have h1w_orth : (1 - wM) * wM = 0 := by
        rw [sub_mul, one_mul, hwM_proj.isIdempotentElem.eq, sub_self]
      have hmul := congrArg ((1 - wM) * ·) hfzero
      rw [mul_zero] at hmul
      dsimp only [f, f₁, f₂] at hmul
      rw [mul_add, ← mul_assoc, h1w_orth, zero_mul, zero_add, ← mul_assoc,
        h1wM_proj.isIdempotentElem.eq] at hmul
      exact hmul
    have hg_eq : g = ⟨(1 - w).1, M.center_le (1 - w).2⟩ * p := by
      rw [← h1wM_eq]
      have h1 : g = (1 - wM) * g := by
        calc g = (wM + (1 - wM)) * g := by rw [add_sub_cancel, one_mul]
          _ = wM * g + (1 - wM) * g := add_mul _ _ _
          _ = (1 - wM) * g := by rw [hwg0, zero_add]
      have h2 : (1 - wM) * p - (1 - wM) * g = 0 := by rw [← mul_sub, h1wpg0]
      exact h1.trans (sub_eq_zero.mp h2).symm
    exact hg_nc (1 - w) hg_eq
  have hτf : τ f ≤ (((2 : ℝ)⁻¹ : ℝ) : ℂ) • τ p := by
    have hτf_eq : τ f = w * τ g + (1 - w) * τ (p - g) := by
      dsimp only [f, f₁, f₂]
      rw [map_add, hτ.map_center_mul w g, h1wM_eq, hτ.map_center_mul (1 - w) (p - g)]
    have hτp_eq : τ p = τ g + τ (p - g) := by
      rw [← map_add, add_sub_cancel]
    have hdiff_eq : τ p - (2 : ℂ) • τ f = -(w * a) + (1 - w) * a := by
      rw [hτf_eq, hτp_eq]
      dsimp only [a]
      rw [two_smul]
      have h1 : τ g + τ (p - g) = w * (τ g + τ (p - g)) + (1 - w) * (τ g + τ (p - g)) := by
        rw [← add_mul, add_sub_cancel, one_mul]
      rw [h1]
      noncomm_ring
    have hdiff_nn : 0 ≤ τ p - (2 : ℂ) • τ f := by
      rw [hdiff_eq]
      exact add_nonneg (neg_nonneg.mpr hw_neg) hw_pos
    have hhalf_nn : 0 ≤ (((2 : ℝ)⁻¹ : ℝ) : ℂ) • (τ p - (2 : ℂ) • τ f) :=
      center_nonneg_of_real_smul (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) hdiff_nn
    have hhalf_eq : (((2 : ℝ)⁻¹ : ℝ) : ℂ) • (τ p - (2 : ℂ) • τ f) =
        (((2 : ℝ)⁻¹ : ℝ) : ℂ) • τ p - τ f := by
      rw [smul_sub, smul_smul]
      have hcancel : (((2 : ℝ)⁻¹ : ℝ) : ℂ) * (2 : ℂ) = 1 := by norm_num
      rw [hcancel, one_smul]
    rw [hhalf_eq] at hhalf_nn
    exact sub_nonneg.mp hhalf_nn
  exact ⟨f, hfA, hf_proj, hf0, hfp, hτf⟩

private lemma exists_masa_subproj_trace_le_pow_inv_two
    {M A : VonNeumannAlgebra H} (hM : M.IsTypeII1) (hA : IsMaximalAbelianSubalgebra M A)
    {τ : M →ₗ[ℂ] M.center} (hτ : M.IsCenterValuedTrace τ)
    {p : M} (hpA : (p : H →L[ℂ] H) ∈ A) (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    ∀ k : ℕ, ∃ f : M, (f : H →L[ℂ] H) ∈ A ∧ IsStarProjection f ∧ f ≠ 0 ∧
      StarProjection.ProjLe f p ∧ τ f ≤ ((((2 : ℝ)⁻¹ ^ k : ℝ)) : ℂ) • τ p := by
  intro k
  induction k with
  | zero =>
    refine ⟨p, hpA, hp, hp0, StarProjection.projLe_refl hp, ?_⟩
    simp
  | succ k ih =>
    obtain ⟨f₀, hf₀A, hf₀, hf₀0, hf₀p, hτf₀⟩ := ih
    obtain ⟨f, hfA, hf, hf0, hff₀, hτf⟩ :=
      exists_masa_subprojection_trace_le_half hM hA hτ hf₀A hf₀ hf₀0
    refine ⟨f, hfA, hf, hf0, hff₀.trans hf₀p, ?_⟩
    calc τ f ≤ (((2 : ℝ)⁻¹ : ℝ) : ℂ) • τ f₀ := hτf
      _ ≤ (((2 : ℝ)⁻¹ : ℝ) : ℂ) • ((((2 : ℝ)⁻¹ ^ k : ℝ) : ℂ) • τ p) :=
          center_real_smul_le_smul (by norm_num) hτf₀
      _ = ((((2 : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ)) • τ p := by
          rw [smul_smul, ← Complex.ofReal_mul, pow_succ']

private lemma exists_masa_subproj_trace_le_eps
    {M A : VonNeumannAlgebra H} (hM : M.IsTypeII1) (hA : IsMaximalAbelianSubalgebra M A)
    {τ : M →ₗ[ℂ] M.center} (hτ : M.IsCenterValuedTrace τ)
    {p : M} (hpA : (p : H →L[ℂ] H) ∈ A) (hp : IsStarProjection p) (hp0 : p ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : M, (f : H →L[ℂ] H) ∈ A ∧ IsStarProjection f ∧ f ≠ 0 ∧
      StarProjection.ProjLe f p ∧ τ f ≤ (ε : ℂ) • (1 : M.center) := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  obtain ⟨f, hfA, hf, hf0, hfp, hτf⟩ :=
    exists_masa_subproj_trace_le_pow_inv_two hM hA hτ hpA hp hp0 k
  have hτp_le_one : τ p ≤ (1 : M.center) := by
    rw [← hτ.map_one]
    exact hτ.map_le_of_projLe hp (.one M) (StarProjection.projLe_one_right p)
  have h1_nn : (0 : M.center) ≤ 1 := by
    have h1 : (1 : M.center) = star (1 : M.center) * 1 := by simp
    rw [h1]
    exact star_mul_self_nonneg _
  refine ⟨f, hfA, hf, hf0, hfp, ?_⟩
  calc τ f ≤ (((2 : ℝ)⁻¹ ^ k : ℝ) : ℂ) • τ p := hτf
    _ ≤ (((2 : ℝ)⁻¹ ^ k : ℝ) : ℂ) • (1 : M.center) :=
        center_real_smul_le_smul (by positivity) hτp_le_one
    _ ≤ (ε : ℂ) • (1 : M.center) := by
        have hsub : 0 ≤ ((ε - (2 : ℝ)⁻¹ ^ k : ℝ) : ℂ) • (1 : M.center) :=
          center_nonneg_of_real_smul (sub_nonneg.mpr hk.le) h1_nn
        rw [Complex.ofReal_sub, sub_smul] at hsub
        exact sub_nonneg.mp hsub

/-! ### Section 4: Closure of MASA Projection Suprema and Main Subprojection Theorem -/

private lemma projSupSet_mem_masa {M A : VonNeumannAlgebra H}
    (hA : IsMaximalAbelianSubalgebra M A) {C : Set M}
    (hCA : ∀ q ∈ C, (q : H →L[ℂ] H) ∈ A) (hCproj : ∀ q ∈ C, IsStarProjection q) :
    ((projSupSet C : M) : H →L[ℂ] H) ∈ A := by
  let q₀ : M := projSupSet C
  have hq₀ : IsStarProjection q₀ := isStarProjection_projSupSet C
  have hq₀_comm : (q₀ : H →L[ℂ] H) ∈ A.commutant := by
    refine mem_commutant_of_forall_commute_isStarProjection fun e he ↦ ?_
    let eM : M := ⟨e.1, hA.le e.2⟩
    have heM : IsStarProjection eM := isStarProjection_coe_lift hA.le he
    let u : M := 1 - (2 : ℂ) • eM
    have hu_sa : star u = u := by
      dsimp only [u]
      rw [star_sub, star_one, star_smul, heM.isSelfAdjoint.star_eq]
      simp
    have hu_sq : u * u = 1 := by
      dsimp only [u]
      rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, smul_mul_smul_comm,
        heM.isIdempotentElem.eq]
      norm_num
      module
    have hu_conj_proj : IsStarProjection (u * q₀ * u) := by
      refine ⟨?_, ?_⟩
      · rw [IsIdempotentElem]
        calc (u * q₀ * u) * (u * q₀ * u)
            = u * q₀ * (u * u) * q₀ * u := by simp only [mul_assoc]
          _ = u * (q₀ * q₀) * u := by rw [hu_sq, mul_one]; simp only [mul_assoc]
          _ = u * q₀ * u := by rw [hq₀.isIdempotentElem.eq]
      · rw [IsSelfAdjoint, star_mul, star_mul, hu_sa, hq₀.isSelfAdjoint.star_eq, mul_assoc]
    have hq_le_conj : ∀ q ∈ C, StarProjection.ProjLe q (u * q₀ * u) := by
      intro q hqC
      have heq : eM * q = q * eM := Subtype.ext (hA.isAbelian.comm e.2 (hCA q hqC))
      have huq : u * q = q * u := by
        dsimp only [u]
        rw [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, heq]
      rw [StarProjection.projLe_iff]
      calc q * (u * q₀ * u) = (q * u) * q₀ * u := by simp only [mul_assoc]
        _ = (u * q) * q₀ * u := by rw [← huq]
        _ = u * (q * q₀) * u := by simp only [mul_assoc]
        _ = u * q * u := by
            rw [(projLe_projSupSet hqC (hCproj q hqC)).mul_eq]
        _ = (q * u) * u := by rw [huq]
        _ = q * (u * u) := mul_assoc _ _ _
        _ = q := by rw [hu_sq, mul_one]
    have hle1 : StarProjection.ProjLe q₀ (u * q₀ * u) :=
      projSupSet_projLe hCproj hu_conj_proj hq_le_conj
    have hle2 : StarProjection.ProjLe (u * q₀ * u) q₀ := by
      rw [StarProjection.projLe_iff]
      calc (u * q₀ * u) * q₀
          = (u * q₀ * u) * (u * (u * q₀ * u) * u) := by
              have hid : u * (u * q₀ * u) * u = q₀ := by
                calc u * (u * q₀ * u) * u
                    = (u * u) * q₀ * (u * u) := by simp only [mul_assoc]
                  _ = q₀ := by rw [hu_sq, one_mul, mul_one]
              rw [hid]
        _ = u * (q₀ * (u * q₀ * u)) * u := by
              calc (u * q₀ * u) * (u * (u * q₀ * u) * u)
                  = u * q₀ * (u * u) * (u * q₀ * u) * u := by simp only [mul_assoc]
                _ = u * (q₀ * (u * q₀ * u)) * u := by
                    rw [hu_sq, mul_one]; simp only [mul_assoc]
        _ = u * q₀ * u := by rw [hle1.mul_eq]
    have hconj_eq : q₀ = u * q₀ * u := StarProjection.ProjLe.antisymm hq₀ hu_conj_proj hle1 hle2
    have hcomm_u : q₀ * u = u * q₀ := by
      calc q₀ * u = (u * q₀ * u) * u := by rw [← hconj_eq]
        _ = u * q₀ * (u * u) := mul_assoc _ _ _
        _ = u * q₀ := by rw [hu_sq, mul_one]
    have h2e : (2 : ℂ) • (q₀ * eM) = (2 : ℂ) • (eM * q₀) := by
      dsimp only [u] at hcomm_u
      rw [mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc] at hcomm_u
      exact sub_right_inj.mp hcomm_u
    have hcomm_e : q₀ * eM = eM * q₀ := by
      have hsc := congrArg (((2 : ℂ)⁻¹) • ·) h2e
      rw [smul_smul, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul, one_smul] at hsc
      exact hsc
    exact congrArg Subtype.val hcomm_e
  rw [← (isMaximalAbelianSubalgebra_iff.mp hA).2]
  exact mem_relCommutant_iff.mpr ⟨q₀.2, hq₀_comm⟩

/-- **Kadison's MASA subprojection theorem** (Kadison 1984, Proposition 3.13 and Corollary 3.14):
in a Type $\mathrm{II}_1$ concrete von Neumann algebra `M` with maximal abelian subalgebra `A`
and normal faithful center-valued trace `τ : M →ₗ[ℂ] M.center`, for every $*$-projection `p ∈ A`
and every real scalar `r ∈ [0, 1]`, there exists a $*$-projection `q ∈ A` with `q ≤ p` and
`τ q = (r : ℂ) • τ p`. -/
theorem exists_masa_subprojection_trace_smul
    {M A : VonNeumannAlgebra H} (hM : M.IsTypeII1) (hA : IsMaximalAbelianSubalgebra M A)
    {τ : M →ₗ[ℂ] M.center} (hτ : M.IsCenterValuedTrace τ)
    {p : M} (hpA : (p : H →L[ℂ] H) ∈ A) (hp : IsStarProjection p)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∃ q : M,
      (q : H →L[ℂ] H) ∈ A ∧
      IsStarProjection q ∧
      StarProjection.ProjLe q p ∧
      τ q = (r : ℂ) • τ p := by
  let S : Set M :=
    { q : M | (q : H →L[ℂ] H) ∈ A ∧ IsStarProjection q ∧ StarProjection.ProjLe q p ∧
      τ q ≤ (r : ℂ) • τ p }
  have h0S : (0 : M) ∈ S := by
    refine ⟨zero_mem A, .zero M, StarProjection.projLe_zero_left p, ?_⟩
    rw [map_zero]
    exact center_nonneg_of_real_smul hr0 (hτ.isStarProjection_map_nonneg hp)
  have hchain : ∀ c : Set S,
      IsChain (fun x y : S ↦ StarProjection.ProjLe x.1 y.1) c →
      ∃ ub : S, ∀ x ∈ c, StarProjection.ProjLe x.1 ub.1 := by
    intro c hc
    rcases c.eq_empty_or_nonempty with rfl | hcne
    · exact ⟨⟨0, h0S⟩, fun _ hx ↦ hx.elim⟩
    · let C : Set M := Subtype.val '' c
      have hCne : C.Nonempty := hcne.image Subtype.val
      have hCA : ∀ q ∈ C, (q : H →L[ℂ] H) ∈ A := by
        rintro _ ⟨x, _, rfl⟩; exact x.2.1
      have hCproj : ∀ q ∈ C, IsStarProjection q := by
        rintro _ ⟨x, _, rfl⟩; exact x.2.2.1
      have hCdir : DirectedOn StarProjection.ProjLe C := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        rcases eq_or_ne x y with rfl | hxy_ne
        · exact ⟨x.1, ⟨x, hx, rfl⟩, StarProjection.projLe_refl x.2.2.1,
            StarProjection.projLe_refl x.2.2.1⟩
        · rcases hc hx hy hxy_ne with hxy | hyx
          · exact ⟨y.1, ⟨y, hy, rfl⟩, hxy, StarProjection.projLe_refl y.2.2.1⟩
          · exact ⟨x.1, ⟨x, hx, rfl⟩, StarProjection.projLe_refl x.2.2.1, hyx⟩
      let q₀ : M := projSupSet C
      have hq₀A : (q₀ : H →L[ℂ] H) ∈ A := projSupSet_mem_masa hA hCA hCproj
      have hq₀_proj : IsStarProjection q₀ := isStarProjection_projSupSet C
      have hq₀p : StarProjection.ProjLe q₀ p :=
        projSupSet_projLe hCproj hp (by rintro _ ⟨x, _, rfl⟩; exact x.2.2.2.1)
      have hq₀τ : τ q₀ ≤ (r : ℂ) • τ p :=
        hτ.map_sup_le hCne hCproj hCdir hq₀_proj
          (fun q hqC ↦ projLe_projSupSet hqC (hCproj q hqC))
          (fun t ht hub ↦ projSupSet_projLe hCproj ht hub)
          (by rintro _ ⟨x, _, rfl⟩; exact x.2.2.2.2)
      refine ⟨⟨q₀, hq₀A, hq₀_proj, hq₀p, hq₀τ⟩, fun x hx ↦ ?_⟩
      exact projLe_projSupSet ⟨x, hx, rfl⟩ x.2.2.1
  obtain ⟨qS, hqS_max⟩ := exists_maximal_of_chains_bounded hchain
    (fun {_ _ _} hxy hyz ↦ hxy.trans hyz)
  rcases qS with ⟨q, hqA, hq, hqp, hτq⟩
  refine ⟨q, hqA, hq, hqp, ?_⟩
  let d : M.center := (r : ℂ) • τ p - τ q
  have hd_nn : 0 ≤ d := sub_nonneg.mpr hτq
  by_contra hne
  have hd0 : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  obtain ⟨z, ε, hz_proj, hz0, hε, _, _, hz_cut⟩ := exists_proj_pos_cutoff hd_nn hd0
  let zM : M := ⟨z.1, M.center_le z.2⟩
  have hzA : (zM : H →L[ℂ] H) ∈ A := center_le_of_isMaximalAbelianSubalgebra hA z.2
  have hzM_proj : IsStarProjection zM := center_lift_isStarProjection hz_proj
  have hpq_proj : IsStarProjection (p - q) := hqp.isStarProjection_sub hq hp
  let e₁ : M := zM * (p - q)
  have he₁A : (e₁ : H →L[ℂ] H) ∈ A := mul_mem hzA (sub_mem hpA hqA)
  have he₁_proj : IsStarProjection e₁ :=
    isStarProjection_mul_of_commute hzM_proj hpq_proj (center_lift_comm z (p - q))
  have he₁_pq : StarProjection.ProjLe e₁ (p - q) := by
    rw [StarProjection.projLe_iff]
    dsimp only [e₁]
    rw [mul_assoc, hpq_proj.isIdempotentElem.eq]
  have he₁_z : StarProjection.ProjLe e₁ zM := by
    rw [StarProjection.projLe_iff]
    dsimp only [e₁]
    rw [mul_assoc, ← center_lift_comm z (p - q), ← mul_assoc, hzM_proj.isIdempotentElem.eq]
  have hτe₁_ge : (ε : ℂ) • z ≤ τ e₁ := by
    have hτe₁_eq : τ e₁ = z * (τ p - τ q) := by
      dsimp only [e₁]
      rw [hτ.map_center_mul z (p - q), map_sub]
    have hsub_ge : d ≤ τ p - τ q := by
      have hdiff : (τ p - τ q) - d = ((1 - r : ℝ) : ℂ) • τ p := by
        dsimp only [d]
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
        abel
      exact sub_nonneg.mp (hdiff ▸
        center_nonneg_of_real_smul (sub_nonneg.mpr hr1) (hτ.isStarProjection_map_nonneg hp))
    calc (ε : ℂ) • z ≤ z * d := hz_cut
      _ ≤ z * (τ p - τ q) := center_mul_le_of_isStarProjection hz_proj hsub_ge
      _ = τ e₁ := hτe₁_eq.symm
  have he₁0 : e₁ ≠ 0 := by
    intro he₁zero
    rw [he₁zero, map_zero] at hτe₁_ge
    have hz_le_zero : z ≤ 0 := by
      have hsc := center_real_smul_le_smul (inv_nonneg.mpr hε.le) hτe₁_ge
      rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hε.ne', Complex.ofReal_one,
        one_smul, smul_zero] at hsc
      exact hsc
    have hz_nn : 0 ≤ z := by
      have hzz : z = star z * z := by
        rw [hz_proj.isSelfAdjoint.star_eq, hz_proj.isIdempotentElem.eq]
      rw [hzz]
      exact star_mul_self_nonneg z
    exact hz0 (le_antisymm hz_le_zero hz_nn)
  obtain ⟨f, hfA, hf, hf0, hfe₁, hτf_eps⟩ :=
    exists_masa_subproj_trace_le_eps hM hA hτ he₁A he₁_proj he₁0 hε
  have hfz : zM * f = f := by
    rw [center_lift_comm z f]
    exact (hfe₁.trans he₁_z).mul_eq
  have hτf_le_d : τ f ≤ d := by
    have hτf_eq : τ f = z * τ f := by
      calc τ f = τ (zM * f) := congrArg τ hfz.symm
        _ = z * τ f := hτ.map_center_mul z f
    calc τ f = z * τ f := hτf_eq
      _ ≤ z * ((ε : ℂ) • (1 : M.center)) := center_mul_le_of_isStarProjection hz_proj hτf_eps
      _ = (ε : ℂ) • z := by rw [mul_smul_comm, mul_one]
      _ ≤ z * d := hz_cut
      _ ≤ d := center_mul_le_self_of_isStarProjection hz_proj hd_nn
  have hfpq : StarProjection.ProjLe f (p - q) := hfe₁.trans he₁_pq
  have hqf : q * f = 0 := by
    have hpqf : (p - q) * f = f := hfpq.mul_eq_right hf hpq_proj
    calc q * f = q * ((p - q) * f) := by rw [hpqf]
      _ = (q * (p - q)) * f := (mul_assoc _ _ _).symm
      _ = 0 := by rw [hqp.mul_sub hq, zero_mul]
  have hqf_proj : IsStarProjection (q + f) := isStarProjection_add_of_mul_eq_zero hq hf hqf
  have hqfp : StarProjection.ProjLe (q + f) p := by
    have hpqp : StarProjection.ProjLe (p - q) p := by
      rw [StarProjection.projLe_iff, sub_mul, hp.isIdempotentElem.eq, hqp.mul_eq]
    have hfp : StarProjection.ProjLe f p := hfpq.trans hpqp
    rw [StarProjection.projLe_iff, add_mul, hqp.mul_eq, hfp.mul_eq]
  have hqf_τ : τ (q + f) ≤ (r : ℂ) • τ p := by
    rw [map_add]
    have hadd : τ q + τ f ≤ τ q + d := add_le_add_right hτf_le_d (τ q)
    simpa only [d, add_sub_cancel] using hadd
  have hqfS : q + f ∈ S := ⟨add_mem hqA hfA, hqf_proj, hqfp, hqf_τ⟩
  have hq_le_qf : StarProjection.ProjLe q (q + f) := by
    rw [StarProjection.projLe_iff, mul_add, hq.isIdempotentElem.eq, hqf, add_zero]
  have hqf_le_q : StarProjection.ProjLe (q + f) q :=
    hqS_max ⟨q + f, hqfS⟩ hq_le_qf
  have hqf_eq_q : q + f = q := StarProjection.ProjLe.antisymm hqf_proj hq hqf_le_q hq_le_qf
  exact hf0 (add_left_cancel (by simpa only [add_zero] using hqf_eq_q))

/-- Specialization of `VonNeumannAlgebra.exists_masa_subprojection_trace_smul` to `p = 1`:
in a Type $\mathrm{II}_1$ concrete von Neumann algebra `M` with MASA `A` and normal faithful
center-valued trace `τ`, for every `r ∈ [0, 1]` there exists a $*$-projection `q ∈ A` with
`τ q = (r : ℂ) • 1`. -/
theorem exists_masa_projection_trace_eq
    {M A : VonNeumannAlgebra H} (hM : M.IsTypeII1) (hA : IsMaximalAbelianSubalgebra M A)
    {τ : M →ₗ[ℂ] M.center} (hτ : M.IsCenterValuedTrace τ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∃ q : M, (q : H →L[ℂ] H) ∈ A ∧ IsStarProjection q ∧ τ q = (r : ℂ) • (1 : M.center) := by
  obtain ⟨q, hqA, hq, _, hτq⟩ :=
    exists_masa_subprojection_trace_smul hM hA hτ (one_mem A) (.one M) hr0 hr1
  exact ⟨q, hqA, hq, by rwa [hτ.map_one] at hτq⟩

end

end PaperLib.VonNeumannAlgebra
