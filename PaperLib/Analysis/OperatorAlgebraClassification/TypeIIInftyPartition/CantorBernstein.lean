module

public import PaperLib.Analysis.VonNeumannAlgebra.TracialSubadditivity

import PaperLib.Analysis.OperatorAlgebraClassification.FactorProjection

/-!
# Partial-Isometry Conjugation and the Murray–von Neumann Cantor–Bernstein Theorem

This module develops partial-isometry projection conjugation, countable orthogonal decompositions
of `VonNeumannAlgebra.projSupFamily` into head-and-tail and even-and-odd subfamilies, and the
Murray–von Neumann Cantor–Bernstein (Schröder–Bernstein) equivalence theorem inside any concrete
von Neumann algebra `M : VonNeumannAlgebra H`.

## Main declarations

* `VonNeumannAlgebra.isStarProjection_conj_of_projLe`,
  `VonNeumannAlgebra.projLe_conj_mul_star_self`,
  `VonNeumannAlgebra.murrayVonNeumannEquiv_conj_of_projLe`,
  `VonNeumannAlgebra.conj_mul_conj_of_projLe`,
  `VonNeumannAlgebra.conj_projSupFamily_of_projLe`: partial-isometry projection conjugation
  calculus and countable SOT continuity on `VonNeumannAlgebra.projSupFamily`.
* `VonNeumannAlgebra.projSupFamily_head_add_tail`,
  `VonNeumannAlgebra.mul_projSupFamily_tail_eq_zero`,
  `VonNeumannAlgebra.projSupFamily_eq_head_add_tail`,
  `VonNeumannAlgebra.projSupFamily_even_add_odd`,
  `VonNeumannAlgebra.projSupFamily_even_mul_odd_eq_zero`,
  `VonNeumannAlgebra.projSupFamily_eq_even_add_odd`: countable orthogonal decompositions of
  `VonNeumannAlgebra.projSupFamily` into `d 0 + ⨆ n, d (n + 1)` and even/odd subfamilies.
* `VonNeumannAlgebra.murrayVonNeumannEquiv_of_projLe_of_projLe`,
  `VonNeumannAlgebra.murrayVonNeumannEquiv_one_of_subequiv`,
  `VonNeumannAlgebra.murrayVonNeumannEquiv_one_of_murrayVonNeumannSubequiv`,
  `VonNeumannAlgebra.murrayVonNeumannEquiv_of_subequiv_of_subequiv`: the Murray–von Neumann
  Cantor–Bernstein / Schröder–Bernstein theorem for projections in `M`.
-/

@[expose] public section

open scoped InnerProductSpace
open TauCeti

namespace VonNeumannAlgebra

section ProjectionConjugation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

private lemma clm_eq_of_forall_apply {A B : M}
    (h : ∀ x : H, (A : H →L[ℂ] H) x = (B : H →L[ℂ] H) x) : A = B :=
  Subtype.ext (ContinuousLinearMap.ext h)

private lemma mul_star_mul_self_of_isStarProjection_star_mul_self {w : M}
    (hw : IsStarProjection (star w * w)) : w * star w * w = w := by
  apply clm_eq_of_forall_apply; intro x
  set y : H := ((w * star w * w - w : M) : H →L[ℂ] H) x
  have hy0 : ⟪y, y⟫_ℂ = 0 := by
    have h1 : (star (w * star w * w - w) * (w * star w * w - w) : M) = 0 := by
      have hid := hw.isIdempotentElem.eq
      calc star (w * star w * w - w) * (w * star w * w - w)
          = (star w * w * (star w * w) - star w * w) * (star w * w) -
              (star w * w * (star w * w) - star w * w) := by
            simp only [star_sub, star_mul, star_star, sub_mul, mul_sub, mul_assoc]
        _ = 0 := by rw [hid, sub_self, zero_mul, sub_zero]
    calc ⟪y, y⟫_ℂ
        = ⟪x, ((star (w * star w * w - w) * (w * star w * w - w) : M) : H →L[ℂ] H) x⟫_ℂ := by
          change ⟪((w * star w * w - w : M) : H →L[ℂ] H) x,
            ((w * star w * w - w : M) : H →L[ℂ] H) x⟫_ℂ = _
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            ← mul_apply_eq_comp]
          rfl
      _ = 0 := by rw [h1]; simp
  simpa [y, sub_eq_zero] using inner_self_eq_zero.mp hy0

/-- Conjugating two elements bounded above in `≤_proj` by `star w * w` is multiplicative:
`(w * r₁ * star w) * (w * r₂ * star w) = w * (r₁ * r₂) * star w`. -/
theorem conj_mul_conj_of_projLe {w r₁ r₂ : M} (hr₁ : StarProjection.ProjLe r₁ (star w * w)) :
    (w * r₁ * star w) * (w * r₂ * star w) = w * (r₁ * r₂) * star w := by
  calc (w * r₁ * star w) * (w * r₂ * star w)
      = w * (r₁ * (star w * w)) * r₂ * star w := by simp only [mul_assoc]
    _ = w * (r₁ * r₂) * star w := by rw [hr₁.mul_eq, mul_assoc w r₁ r₂]

/-- If `r ∈ 𝒫(M)` satisfies `r ≤_proj w^* w`, then `w r w^*` is a `$*$-projection` in `M`. -/
theorem isStarProjection_conj_of_projLe {w r : M} (hr : IsStarProjection r)
    (hrw : StarProjection.ProjLe r (star w * w)) :
    IsStarProjection (w * r * star w) where
  isIdempotentElem := by
    rw [IsIdempotentElem, conj_mul_conj_of_projLe hrw, hr.isIdempotentElem.eq]
  isSelfAdjoint := by
    rw [IsSelfAdjoint, star_mul, star_mul, star_star, hr.isSelfAdjoint.star_eq, mul_assoc]

/-- If `w^* w ∈ 𝒫(M)`, then for every `r ∈ M` the conjugate `w r w^*` satisfies
`w r w^* ≤_proj w w^*`. -/
theorem projLe_conj_mul_star_self {w r : M} (hw : IsStarProjection (star w * w)) :
    StarProjection.ProjLe (w * r * star w) (w * star w) := by
  rw [StarProjection.projLe_iff]
  have hpi := mul_star_mul_self_of_isStarProjection_star_mul_self hw
  have hpi_star : star w * (w * star w) = star w := by
    simpa only [star_mul, star_star, mul_assoc] using congrArg star hpi
  calc (w * r * star w) * (w * star w)
      = w * r * (star w * (w * star w)) := by simp only [mul_assoc]
    _ = w * r * star w := by rw [hpi_star]

/-- If `r ∈ 𝒫(M)` satisfies `r ≤_proj w^* w`, then `r ∼_M w r w^*` inside `M`, witnessed by
`w * r`. -/
theorem murrayVonNeumannEquiv_conj_of_projLe {w r : M} (hr : IsStarProjection r)
    (hrw : StarProjection.ProjLe r (star w * w)) :
    StarProjection.MurrayVonNeumannEquiv r (w * r * star w) := by
  refine StarProjection.murrayVonNeumannEquiv_iff.mpr ⟨w * r, ?_, ?_⟩
  · calc star (w * r) * (w * r)
        = (r * (star w * w)) * r := by
          simp only [star_mul, hr.isSelfAdjoint.star_eq, mul_assoc]
      _ = r := by rw [hrw.mul_eq, hr.isIdempotentElem.eq]
  · calc (w * r) * star (w * r)
        = w * (r * r) * star w := by
          simp only [star_mul, hr.isSelfAdjoint.star_eq, mul_assoc]
      _ = w * r * star w := by rw [hr.isIdempotentElem.eq]

/-- Countable SOT continuity of partial-isometry conjugation on pairwise orthogonal projections:
if `p : ℕ → M` is a pairwise orthogonal family of `$*$-projections` with `p n ≤_proj w^* w` for all
`n`, then `w * projSupFamily p * star w = projSupFamily (fun n ↦ w * p n * star w)` and the
conjugated projections sum strongly to `w * projSupFamily p * star w`. -/
theorem conj_projSupFamily_of_projLe {w : M} {p : ℕ → M} (hp : ∀ n, IsStarProjection (p n))
    (horth : ∀ i j, i ≠ j → p i * p j = 0)
    (hle : ∀ n, StarProjection.ProjLe (p n) (star w * w)) :
    w * projSupFamily p * star w = projSupFamily (fun n ↦ w * p n * star w) ∧
      ∀ x : H, HasSum (fun n ↦ ((w * p n * star w : M) : H →L[ℂ] H) x)
        (((w * projSupFamily p * star w : M) : H →L[ℂ] H) x) := by
  have hconj_proj : ∀ n, IsStarProjection (w * p n * star w) := fun n ↦
    isStarProjection_conj_of_projLe (hp n) (hle n)
  have hconj_orth : ∀ i j, i ≠ j → (w * p i * star w) * (w * p j * star w) = 0 :=
    fun i j hij ↦ by rw [conj_mul_conj_of_projLe (hle i), horth i j hij, mul_zero, zero_mul]
  have hhas_lhs : ∀ x : H, HasSum (fun n ↦ ((w * p n * star w : M) : H →L[ℂ] H) x)
      (((w * projSupFamily p * star w : M) : H →L[ℂ] H) x) := fun x ↦ by
    have hp_sum := (hasSum_projSupFamily_apply hp horth (((star w : M) : H →L[ℂ] H) x)).1
    have hmap := hp_sum.map (w : H →L[ℂ] H) (w : H →L[ℂ] H).continuous
    have hfn : (w : H →L[ℂ] H) ∘
        (fun n ↦ (p n : H →L[ℂ] H) (((star w : M) : H →L[ℂ] H) x)) =
        fun n ↦ ((w * p n * star w : M) : H →L[ℂ] H) x := by
      ext n
      change (w : H →L[ℂ] H) ((p n : H →L[ℂ] H) (((star w : M) : H →L[ℂ] H) x)) =
        (((w : H →L[ℂ] H) * (p n : H →L[ℂ] H) * ((star w : M) : H →L[ℂ] H)) x)
      simp only [mul_apply_eq_comp]
    have hlim : (w : H →L[ℂ] H) ((projSupFamily p : H →L[ℂ] H) (((star w : M) : H →L[ℂ] H) x)) =
        (((w * projSupFamily p * star w : M) : H →L[ℂ] H) x) := by
      change (w : H →L[ℂ] H) ((projSupFamily p : H →L[ℂ] H) (((star w : M) : H →L[ℂ] H) x)) =
        (((w : H →L[ℂ] H) * (projSupFamily p : H →L[ℂ] H) * ((star w : M) : H →L[ℂ] H)) x)
      simp only [mul_apply_eq_comp]
    rwa [hfn, hlim] at hmap
  refine ⟨clm_eq_of_forall_apply fun x ↦ ?_, hhas_lhs⟩
  exact (hhas_lhs x).unique (hasSum_projSupFamily_apply hconj_proj hconj_orth x).1

end ProjectionConjugation

/-! ### Countable Orthogonal Decompositions of `projSupFamily` -/

section OrthogonalDecompositions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

/-- Head-and-tail orthogonal decomposition of `projSupFamily`: for pairwise orthogonal
`$*$-projections` `d : ℕ → M`, `d 0` is orthogonal to `projSupFamily (fun n ↦ d (n + 1))` and
`projSupFamily d = d 0 + projSupFamily (fun n ↦ d (n + 1))`. -/
theorem projSupFamily_head_add_tail {d : ℕ → M} (hd : ∀ n, IsStarProjection (d n))
    (horth : ∀ i j, i ≠ j → d i * d j = 0) :
    d 0 * projSupFamily (fun n ↦ d (n + 1)) = 0 ∧
      projSupFamily d = d 0 + projSupFamily (fun n ↦ d (n + 1)) := by
  have htail_proj : ∀ n, IsStarProjection (d (n + 1)) := fun n ↦ hd (n + 1)
  have htail_orth : ∀ i j, i ≠ j → d (i + 1) * d (j + 1) = 0 :=
    fun i j hij ↦ horth (i + 1) (j + 1) (by omega)
  have horth_zero : d 0 * projSupFamily (fun n ↦ d (n + 1)) = 0 :=
    StarProjection.mul_eq_zero_symm_of_isStarProjection
      (isStarProjection_projSupFamily _) (hd 0)
      (projSupFamily_mul_eq_zero htail_proj (hd 0) fun n ↦ horth (n + 1) 0 (Nat.succ_ne_zero n))
  refine ⟨horth_zero, clm_eq_of_forall_apply fun x ↦ ?_⟩
  have hfull := (hasSum_projSupFamily_apply hd horth x).1
  have htail := (hasSum_projSupFamily_apply htail_proj htail_orth x).1
  exact hfull.unique htail.zero_add

/-- Orthogonality of `d 0` and the tail supremum `projSupFamily (fun n ↦ d (n + 1))` for pairwise
orthogonal `$*$-projections` `d : ℕ → M`. -/
theorem mul_projSupFamily_tail_eq_zero {d : ℕ → M} (hd : ∀ n, IsStarProjection (d n))
    (horth : ∀ i j, i ≠ j → d i * d j = 0) :
    d 0 * projSupFamily (fun n ↦ d (n + 1)) = 0 :=
  (projSupFamily_head_add_tail hd horth).1

/-- Additive head-and-tail identity `projSupFamily d = d 0 + projSupFamily (fun n ↦ d (n + 1))`
for pairwise orthogonal `$*$-projections` `d : ℕ → M`. -/
theorem projSupFamily_eq_head_add_tail {d : ℕ → M} (hd : ∀ n, IsStarProjection (d n))
    (horth : ∀ i j, i ≠ j → d i * d j = 0) :
    projSupFamily d = d 0 + projSupFamily (fun n ↦ d (n + 1)) :=
  (projSupFamily_head_add_tail hd horth).2

private def natSumEvenOddEquiv : ℕ ⊕ ℕ ≃ ℕ where
  toFun := Sum.elim (fun k ↦ 2 * k) (fun k ↦ 2 * k + 1)
  invFun n := if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
  left_inv x := by
    rcases x with k | k
    · simp
    · simp; omega
  right_inv n := by
    by_cases h : n % 2 = 0 <;> simp [h] <;> omega

/-- Even-and-odd orthogonal decomposition of `projSupFamily`: for pairwise orthogonal
`$*$-projections` `q : ℕ → M`, the even and odd sub-suprema are orthogonal and sum to
`projSupFamily q`. -/
theorem projSupFamily_even_add_odd {q : ℕ → M} (hq : ∀ n, IsStarProjection (q n))
    (horth : ∀ i j, i ≠ j → q i * q j = 0) :
    (projSupFamily fun k ↦ q (2 * k)) * (projSupFamily fun k ↦ q (2 * k + 1)) = 0 ∧
      projSupFamily q =
        (projSupFamily fun k ↦ q (2 * k)) + (projSupFamily fun k ↦ q (2 * k + 1)) := by
  have heven_proj : ∀ k, IsStarProjection (q (2 * k)) := fun k ↦ hq (2 * k)
  have hodd_proj : ∀ k, IsStarProjection (q (2 * k + 1)) := fun k ↦ hq (2 * k + 1)
  have heven_orth : ∀ i j, i ≠ j → q (2 * i) * q (2 * j) = 0 :=
    fun i j hij ↦ horth (2 * i) (2 * j) (by omega)
  have hodd_orth : ∀ i j, i ≠ j → q (2 * i + 1) * q (2 * j + 1) = 0 :=
    fun i j hij ↦ horth (2 * i + 1) (2 * j + 1) (by omega)
  have heven_odd_orth :
      (projSupFamily fun k ↦ q (2 * k)) * (projSupFamily fun k ↦ q (2 * k + 1)) = 0 :=
    projSupFamily_mul_eq_zero heven_proj (isStarProjection_projSupFamily _) fun k ↦
      StarProjection.mul_eq_zero_symm_of_isStarProjection
        (isStarProjection_projSupFamily _) (heven_proj k)
        (projSupFamily_mul_eq_zero hodd_proj (heven_proj k) fun j ↦
          horth (2 * j + 1) (2 * k) (by omega))
  refine ⟨heven_odd_orth, clm_eq_of_forall_apply fun x ↦ ?_⟩
  have hfull := (hasSum_projSupFamily_apply hq horth x).1
  have heven := (hasSum_projSupFamily_apply heven_proj heven_orth x).1
  have hodd := (hasSum_projSupFamily_apply hodd_proj hodd_orth x).1
  let f : ℕ → H := fun n ↦ (q n : H →L[ℂ] H) x
  have hsum_equiv : HasSum f
      (((projSupFamily fun k ↦ q (2 * k)) : H →L[ℂ] H) x +
        ((projSupFamily fun k ↦ q (2 * k + 1)) : H →L[ℂ] H) x) :=
    natSumEvenOddEquiv.hasSum_iff.mp (HasSum.sum (f := f ∘ natSumEvenOddEquiv) heven hodd)
  exact hfull.unique hsum_equiv

/-- Orthogonality of the even and odd sub-suprema of pairwise orthogonal `$*$-projections`
`q : ℕ → M`. -/
theorem projSupFamily_even_mul_odd_eq_zero {q : ℕ → M} (hq : ∀ n, IsStarProjection (q n))
    (horth : ∀ i j, i ≠ j → q i * q j = 0) :
    (projSupFamily fun k ↦ q (2 * k)) * (projSupFamily fun k ↦ q (2 * k + 1)) = 0 :=
  (projSupFamily_even_add_odd hq horth).1

/-- Additive even-and-odd decomposition of `projSupFamily` for pairwise orthogonal
`$*$-projections` `q : ℕ → M`. -/
theorem projSupFamily_eq_even_add_odd {q : ℕ → M} (hq : ∀ n, IsStarProjection (q n))
    (horth : ∀ i j, i ≠ j → q i * q j = 0) :
    projSupFamily q =
      (projSupFamily fun k ↦ q (2 * k)) + (projSupFamily fun k ↦ q (2 * k + 1)) :=
  (projSupFamily_even_add_odd hq horth).2

end OrthogonalDecompositions

/-! ### Murray–von Neumann Cantor–Bernstein / Schröder–Bernstein Theorem -/

section CantorBernstein

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

/-- **Nested Murray–von Neumann Cantor–Bernstein Theorem**: if projections `E, P, Q ∈ 𝒫(M)`
satisfy `Q ≤_proj P ≤_proj E` and `E ∼_M Q`, then `E ∼_M P`. -/
theorem murrayVonNeumannEquiv_of_projLe_of_projLe
    {E P Q : M} (hE : IsStarProjection E) (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hQP : StarProjection.ProjLe Q P) (hPE : StarProjection.ProjLe P E)
    (hEQ : StarProjection.MurrayVonNeumannEquiv E Q) :
    StarProjection.MurrayVonNeumannEquiv E P := by
  let w : M := hEQ.normalizedWitness
  have hw_init : star w * w = E := hEQ.star_normalizedWitness_mul_self hE hQ
  have hw_fin : w * star w = Q := hEQ.normalizedWitness_mul_star_self hE hQ
  have hw_proj : IsStarProjection (star w * w) := hw_init.symm ▸ hE
  let φ : M → M := fun x ↦ w * x * star w
  have hφ_iter_le : ∀ m {x : M}, StarProjection.ProjLe x E → StarProjection.ProjLe (φ^[m] x) E := by
    rintro (_ | k) x hxE
    · exact hxE
    · rw [Function.iterate_succ_apply']
      have hle_Q : StarProjection.ProjLe (w * φ^[k] x * star w) Q :=
        hw_fin ▸ projLe_conj_mul_star_self hw_proj
      exact (hle_Q.trans hQP).trans hPE
  let d : ℕ → M := fun n ↦ φ^[n] (E - P)
  have hEP_proj : IsStarProjection (E - P) := hPE.isStarProjection_sub hP hE
  have hEP_le : StarProjection.ProjLe (E - P) E := by
    rw [StarProjection.projLe_iff, sub_mul, hE.isIdempotentElem.eq, hPE.mul_eq]
  have hd_step : ∀ n, d (n + 1) = w * d n * star w := fun n ↦ Function.iterate_succ_apply' φ n _
  have hd_le_E : ∀ n, StarProjection.ProjLe (d n) E := fun n ↦ hφ_iter_le n hEP_le
  have hd_proj : ∀ n, IsStarProjection (d n) := by
    intro n
    induction n with
    | zero => exact hEP_proj
    | succ n ih =>
      rw [hd_step]
      exact isStarProjection_conj_of_projLe ih (hw_init.symm ▸ hd_le_E n)
  have hd_succ_le_P : ∀ n, StarProjection.ProjLe (d (n + 1)) P := fun n ↦ by
    rw [hd_step]
    have hle_Q : StarProjection.ProjLe (w * d n * star w) Q :=
      hw_fin ▸ projLe_conj_mul_star_self hw_proj
    exact hle_Q.trans hQP
  have hφ_iter_mul_zero : ∀ m {x y : M}, StarProjection.ProjLe x E → x * y = 0 →
      φ^[m] x * φ^[m] y = 0 := by
    intro m
    induction m with
    | zero => intro _ _ _ hxy; exact hxy
    | succ m ih =>
      intro x y hxE hxy
      have hxm_le : StarProjection.ProjLe (φ^[m] x) (star w * w) :=
        hw_init.symm ▸ hφ_iter_le m hxE
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change (w * φ^[m] x * star w) * (w * φ^[m] y * star w) = 0
      rw [conj_mul_conj_of_projLe hxm_le, ih hxE hxy, mul_zero, zero_mul]
  have hd_orth_lt : ∀ i j, i < j → d i * d j = 0 := by
    intro i j hij
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have hk1 : d 0 * d (k + 1) = 0 := by
      change (E - P) * d (k + 1) = 0
      rw [← (hd_succ_le_P k).mul_eq_right (hd_proj (k + 1)) hP,
        ← mul_assoc, hPE.sub_mul hP hE, zero_mul]
    have h1 : φ^[i] (d 0) * φ^[i] (d (k + 1)) = 0 := hφ_iter_mul_zero i hEP_le hk1
    have h2 : φ^[i] (d (k + 1)) = d (i + k + 1) := by
      change φ^[i] (φ^[k + 1] (E - P)) = φ^[i + k + 1] (E - P)
      rw [← Function.iterate_add_apply, show i + (k + 1) = i + k + 1 by omega]
    rwa [h2] at h1
  have hd_orth : ∀ i j, i ≠ j → d i * d j = 0 := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hd_orth_lt i j hlt
    · exact (hij rfl).elim
    · exact StarProjection.mul_eq_zero_symm_of_isStarProjection (hd_proj j) (hd_proj i)
        (hd_orth_lt j i hgt)
  set D₀ : M := projSupFamily d
  set D₁ : M := projSupFamily (fun n ↦ d (n + 1))
  have hD₀_proj : IsStarProjection D₀ := isStarProjection_projSupFamily d
  have hD₁_proj : IsStarProjection D₁ := isStarProjection_projSupFamily (fun n ↦ d (n + 1))
  have hD₁_le_P : StarProjection.ProjLe D₁ P :=
    projSupFamily_projLe (fun n ↦ hd_proj (n + 1)) hP hd_succ_le_P
  have hD₀_eq : D₀ = (E - P) + D₁ := projSupFamily_eq_head_add_tail hd_proj hd_orth
  have hPD₁_proj : IsStarProjection (P - D₁) := hD₁_le_P.isStarProjection_sub hD₁_proj hP
  have hPD₁_D₁ : (P - D₁) * D₁ = 0 := hD₁_le_P.sub_mul hD₁_proj hP
  have hPD₁_EP : (P - D₁) * (E - P) = 0 := by
    have hle : StarProjection.ProjLe (P - D₁) P := by
      rw [StarProjection.projLe_iff, sub_mul, hP.isIdempotentElem.eq, hD₁_le_P.mul_eq]
    rw [← hle.mul_eq, mul_assoc, hPE.mul_sub hP, mul_zero]
  have hPD₁_D₀ : (P - D₁) * D₀ = 0 := by
    rw [hD₀_eq, mul_add, hPD₁_EP, hPD₁_D₁, add_zero]
  have hsum_E : (P - D₁) + D₀ = E := by
    rw [hD₀_eq]; abel
  have hsum_P : (P - D₁) + D₁ = P := sub_add_cancel P D₁
  have hD₀_equiv_D₁ : StarProjection.MurrayVonNeumannEquiv D₀ D₁ := by
    have hd_le_init : ∀ n, StarProjection.ProjLe (d n) (star w * w) :=
      fun n ↦ hw_init.symm ▸ hd_le_E n
    have hconj_D₀ : w * D₀ * star w = D₁ := by
      have hfn : (fun n ↦ w * d n * star w) = (fun n ↦ d (n + 1)) :=
        funext fun n ↦ (hd_step n).symm
      exact ((conj_projSupFamily_of_projLe hd_proj hd_orth hd_le_init).1).trans
        (congrArg projSupFamily hfn)
    have hD₀_le_init : StarProjection.ProjLe D₀ (star w * w) :=
      hw_init.symm ▸ projSupFamily_projLe hd_proj hE hd_le_E
    rw [← hconj_D₀]
    exact murrayVonNeumannEquiv_conj_of_projLe hD₀_proj hD₀_le_init
  have hadd := StarProjection.MurrayVonNeumannEquiv.add hPD₁_proj hD₀_proj hPD₁_proj hD₁_proj
    hPD₁_D₀ hPD₁_D₁ (StarProjection.murrayVonNeumannEquiv_refl hPD₁_proj) hD₀_equiv_D₁
  rwa [hsum_E, hsum_P] at hadd

/-- **Murray–von Neumann Cantor–Bernstein Theorem at `1`**: if `P, Q ∈ 𝒫(M)` satisfy
`Q ≤_proj P` and `1 ∼_M Q`, then `1 ∼_M P`. -/
theorem murrayVonNeumannEquiv_one_of_subequiv
    {P Q : M} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hQP : StarProjection.ProjLe Q P)
    (h1Q : StarProjection.MurrayVonNeumannEquiv 1 Q) :
    StarProjection.MurrayVonNeumannEquiv 1 P :=
  murrayVonNeumannEquiv_of_projLe_of_projLe (.one M) hP hQ hQP
    (StarProjection.projLe_one_right P) h1Q

/-- If `P ∈ 𝒫(M)` satisfies `1 ≲_M P`, then `1 ∼_M P`. -/
theorem murrayVonNeumannEquiv_one_of_murrayVonNeumannSubequiv
    {P : M} (hP : IsStarProjection P)
    (h1P : StarProjection.MurrayVonNeumannSubequiv 1 P) :
    StarProjection.MurrayVonNeumannEquiv 1 P := by
  obtain ⟨Q, hQ, hQP, h1Q⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp h1P
  exact murrayVonNeumannEquiv_one_of_subequiv hP hQ hQP h1Q

/-- **Murray–von Neumann Schröder–Bernstein Theorem**: for arbitrary projections `E, F ∈ 𝒫(M)`,
if `E ≲_M F` and `F ≲_M E`, then `E ∼_M F`. -/
theorem murrayVonNeumannEquiv_of_subequiv_of_subequiv
    {E F : M} (hE : IsStarProjection E) (hF : IsStarProjection F)
    (hEF : StarProjection.MurrayVonNeumannSubequiv E F)
    (hFE : StarProjection.MurrayVonNeumannSubequiv F E) :
    StarProjection.MurrayVonNeumannEquiv E F := by
  obtain ⟨E₁, hE₁, hE₁F, hEE₁⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp hEF
  obtain ⟨F₁, hF₁, hF₁E, hFF₁⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp hFE
  let v : M := hFF₁.normalizedWitness
  have hv_init : star v * v = F := hFF₁.star_normalizedWitness_mul_self hF hF₁
  have hv_fin : v * star v = F₁ := hFF₁.normalizedWitness_mul_star_self hF hF₁
  have hE₁_le : StarProjection.ProjLe E₁ (star v * v) := hv_init.symm ▸ hE₁F
  set Q : M := v * E₁ * star v
  have hQ_proj : IsStarProjection Q := isStarProjection_conj_of_projLe hE₁ hE₁_le
  have hQF₁ : StarProjection.ProjLe Q F₁ :=
    hv_fin ▸ projLe_conj_mul_star_self (hv_init.symm ▸ hF)
  have hE₁Q : StarProjection.MurrayVonNeumannEquiv E₁ Q :=
    murrayVonNeumannEquiv_conj_of_projLe hE₁ hE₁_le
  have hEQ : StarProjection.MurrayVonNeumannEquiv E Q :=
    hEE₁.trans hE hE₁ hQ_proj hE₁Q
  have hEF₁ : StarProjection.MurrayVonNeumannEquiv E F₁ :=
    murrayVonNeumannEquiv_of_projLe_of_projLe hE hF₁ hQ_proj hQF₁ hF₁E hEQ
  exact hEF₁.trans hE hF₁ hF hFF₁.symm

end CantorBernstein

end VonNeumannAlgebra
