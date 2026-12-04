module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Real.Pi.Irrational

/-!
# The Dehn Invariant

This module develops the classical Dehn invariant of finite weighted edge-angle families in the
`ℚ`-tensor product `ℝ ⊗[ℚ] (ℝ ⧸ ℚ ∙ π)`, together with linear-functional evaluation, pure-tensor
non-vanishing, the Chebyshev mod-3 proof that `arccos (1 / 3) / π ∉ ℚ`, and concrete vanishing
and non-vanishing polyhedral witnesses (cube, unit-radian edge, and regular tetrahedron).

## Main declarations

* `EuclideanGeometry.AngleModPiSpace`, `EuclideanGeometry.angleModPi`,
  `EuclideanGeometry.DehnSpace`: the angle quotient `ℝ ⧸ Submodule.span ℚ {Real.pi}`, its
  projection, and the Dehn tensor space `ℝ ⊗[ℚ] AngleModPiSpace`.
* `EuclideanGeometry.dehnInvariant`: the Dehn invariant
  `∑ i ∈ s, len i ⊗ₜ[ℚ] angleModPi (angle i)` and its algebraic/subdivision API
  (`dehnInvariant_empty`, `dehnInvariant_singleton`, `dehnInvariant_union_disjoint`,
  `dehnInvariant_smul_rat_len`, `dehnInvariant_add_rat_mul_pi_angle`,
  `dehnInvariant_eq_zero_of_rational_mul_pi`, `dehnInvariant_reindex`, `dehnInvariant_add_len`,
  `dehnInvariant_split_len`, `dehnInvariant_split_angle`).
* `EuclideanGeometry.dehnEval`, `EuclideanGeometry.tmul_angleModPi_ne_zero`: `ℚ`-linear functional
  evaluation on `DehnSpace` and the non-vanishing criterion for pure tensors.
* `EuclideanGeometry.not_exists_rat_mul_pi_eq_arccos_one_third`: irrationality of
  `Real.arccos (1 / 3) / Real.pi`.
* `EuclideanGeometry.dehnInvariant_cube_eq_zero`,
  `EuclideanGeometry.dehnInvariant_singleton_one_one_ne_zero`,
  `EuclideanGeometry.dehnInvariant_regularTetrahedron_ne_zero`: vanishing and non-vanishing
  witnesses separating the cube from the regular tetrahedron.
-/

@[expose] public section

open scoped TensorProduct

namespace EuclideanGeometry

/-! ### Angle quotient space and Dehn tensor space -/

/-- The `ℚ`-vector space of real angles modulo rational multiples of `π`. -/
abbrev AngleModPiSpace : Type :=
  ℝ ⧸ Submodule.span ℚ ({Real.pi} : Set ℝ)

/-- Canonical quotient projection sending an angle `θ : ℝ` to its class modulo `ℚ ∙ π`. -/
noncomputable def angleModPi (θ : ℝ) : AngleModPiSpace :=
  Submodule.Quotient.mk θ

/-- The Dehn tensor space `ℝ ⊗[ℚ] (ℝ ⧸ ℚ ∙ π)`. -/
abbrev DehnSpace : Type :=
  TensorProduct ℚ ℝ AngleModPiSpace

lemma angleModPi_def (θ : ℝ) : angleModPi θ = Submodule.Quotient.mk θ :=
  rfl

@[simp]
lemma angleModPi_zero : angleModPi 0 = 0 :=
  rfl

@[simp]
lemma angleModPi_add (θ₁ θ₂ : ℝ) :
    angleModPi (θ₁ + θ₂) = angleModPi θ₁ + angleModPi θ₂ :=
  rfl

@[simp]
lemma angleModPi_neg (θ : ℝ) : angleModPi (-θ) = -angleModPi θ :=
  rfl

@[simp]
lemma angleModPi_sub (θ₁ θ₂ : ℝ) :
    angleModPi (θ₁ - θ₂) = angleModPi θ₁ - angleModPi θ₂ :=
  rfl

@[simp]
lemma angleModPi_smul (q : ℚ) (θ : ℝ) :
    angleModPi (q • θ) = q • angleModPi θ :=
  rfl

@[simp]
lemma angleModPi_rat_mul (q : ℚ) (θ : ℝ) :
    angleModPi ((q : ℝ) * θ) = q • angleModPi θ := by
  rw [← Rat.smul_def, angleModPi_smul]

@[simp]
lemma angleModPi_pi : angleModPi Real.pi = 0 := by
  rw [angleModPi_def, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Set.mem_singleton Real.pi)

lemma angleModPi_rat_mul_pi (q : ℚ) : angleModPi ((q : ℝ) * Real.pi) = 0 := by
  rw [angleModPi_rat_mul, angleModPi_pi, smul_zero]

/-- An angle vanishes in `AngleModPiSpace` if and only if it is a rational multiple of `π`. -/
@[simp]
theorem angleModPi_eq_zero_iff (θ : ℝ) :
    angleModPi θ = 0 ↔ ∃ q : ℚ, (q : ℝ) * Real.pi = θ := by
  rw [angleModPi_def, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
  simp only [Rat.smul_def]

/-! ### The Dehn invariant and its algebraic API -/

/-- The classical Dehn invariant of a finite edge-angle family `(s, len, angle)` in `DehnSpace`. -/
noncomputable def dehnInvariant {ι : Type*} (s : Finset ι) (len angle : ι → ℝ) : DehnSpace :=
  ∑ i ∈ s, (len i) ⊗ₜ[ℚ] angleModPi (angle i)

lemma dehnInvariant_def {ι : Type*} (s : Finset ι) (len angle : ι → ℝ) :
    dehnInvariant s len angle = ∑ i ∈ s, (len i) ⊗ₜ[ℚ] angleModPi (angle i) :=
  rfl

@[simp]
lemma dehnInvariant_empty {ι : Type*} (len angle : ι → ℝ) :
    dehnInvariant (∅ : Finset ι) len angle = 0 := by
  simp [dehnInvariant_def]

@[simp]
lemma dehnInvariant_singleton {ι : Type*} (i : ι) (len angle : ι → ℝ) :
    dehnInvariant ({i} : Finset ι) len angle = (len i) ⊗ₜ[ℚ] angleModPi (angle i) := by
  simp [dehnInvariant_def]

/-- The Dehn invariant is additive over disjoint unions of edge sets. -/
theorem dehnInvariant_union_disjoint {ι : Type*} [DecidableEq ι]
    {s t : Finset ι} (hst : Disjoint s t) (len angle : ι → ℝ) :
    dehnInvariant (s ∪ t) len angle =
      dehnInvariant s len angle + dehnInvariant t len angle := by
  simp only [dehnInvariant_def, Finset.sum_union hst]

/-- Rational scaling of all edge lengths scales the Dehn invariant by the same rational scalar. -/
theorem dehnInvariant_smul_rat_len {ι : Type*} (s : Finset ι) (q : ℚ) (len angle : ι → ℝ) :
    dehnInvariant s (fun i ↦ (q : ℝ) * len i) angle =
      q • dehnInvariant s len angle := by
  simp only [dehnInvariant_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Rat.smul_def, TensorProduct.smul_tmul']

/-- Shifting each edge angle by a rational multiple of `π` leaves the Dehn invariant unchanged. -/
theorem dehnInvariant_add_rat_mul_pi_angle {ι : Type*} (s : Finset ι)
    (len angle : ι → ℝ) (r : ι → ℚ) :
    dehnInvariant s len (fun i ↦ angle i + (r i : ℝ) * Real.pi) =
      dehnInvariant s len angle := by
  simp only [dehnInvariant_def, angleModPi_add, angleModPi_rat_mul_pi, add_zero]

/-- If every edge angle in `s` is a rational multiple of `π`, then the Dehn invariant vanishes. -/
theorem dehnInvariant_eq_zero_of_rational_mul_pi {ι : Type*} {s : Finset ι}
    (len angle : ι → ℝ) (h : ∀ i ∈ s, ∃ q : ℚ, (q : ℝ) * Real.pi = angle i) :
    dehnInvariant s len angle = 0 := by
  rw [dehnInvariant_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  obtain ⟨q, hq⟩ := h i hi
  rw [← hq, angleModPi_rat_mul_pi, TensorProduct.tmul_zero]

/-- Reindexing an edge-angle family along a bijection preserves its Dehn invariant. -/
theorem dehnInvariant_reindex {ι κ : Type*} (e : ι ≃ κ) (s : Finset ι)
    (len angle : κ → ℝ) :
    dehnInvariant (s.map e.toEmbedding) len angle =
      dehnInvariant s (len ∘ e) (angle ∘ e) := by
  simp only [dehnInvariant_def, Finset.sum_map, Equiv.coe_toEmbedding, Function.comp_apply]

/-- The Dehn invariant is additive in the edge-length function for fixed angles. -/
theorem dehnInvariant_add_len {ι : Type*} (s : Finset ι)
    (len₁ len₂ angle : ι → ℝ) :
    dehnInvariant s (fun i ↦ len₁ i + len₂ i) angle =
      dehnInvariant s len₁ angle + dehnInvariant s len₂ angle := by
  simp only [dehnInvariant_def, TensorProduct.add_tmul, Finset.sum_add_distrib]

/-- Splitting a single edge of length `a + b` and angle `θ` into two edges of lengths `a` and `b`
with angle `θ` preserves the Dehn invariant. -/
theorem dehnInvariant_split_len (a b θ : ℝ) :
    dehnInvariant (Finset.univ : Finset (Fin 1)) (fun _ ↦ a + b) (fun _ ↦ θ) =
      dehnInvariant (Finset.univ : Finset (Fin 2)) ![a, b] (fun _ ↦ θ) := by
  simp only [dehnInvariant_def, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, TensorProduct.add_tmul]

/-- Splitting a single edge of length `a` and angle `θ₁ + θ₂` into two edges of length `a`
with angles `θ₁` and `θ₂` preserves the Dehn invariant. -/
theorem dehnInvariant_split_angle (a θ₁ θ₂ : ℝ) :
    dehnInvariant (Finset.univ : Finset (Fin 1)) (fun _ ↦ a) (fun _ ↦ θ₁ + θ₂) =
      dehnInvariant (Finset.univ : Finset (Fin 2)) (fun _ ↦ a) ![θ₁, θ₂] := by
  simp only [dehnInvariant_def, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, angleModPi_add, TensorProduct.tmul_add]

/-! ### Linear-functional evaluation and pure-tensor non-vanishing -/

/-- Given `ℚ`-linear maps `f, g : ℝ →ₗ[ℚ] ℝ` with `g π = 0`, `dehnEval f g hg` is the
induced `ℚ`-linear functional `DehnSpace →ₗ[ℚ] ℝ` sending
`l ⊗ₜ[ℚ] angleModPi θ ↦ f l * g θ`. -/
noncomputable def dehnEval (f g : ℝ →ₗ[ℚ] ℝ) (hg : g Real.pi = 0) :
    DehnSpace →ₗ[ℚ] ℝ :=
  let gbar : AngleModPiSpace →ₗ[ℚ] ℝ :=
    Submodule.liftQ (Submodule.span ℚ ({Real.pi} : Set ℝ)) g <| by
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      exact hg
  TensorProduct.lift <|
    LinearMap.mk₂ ℚ (fun l u ↦ f l * gbar u)
      (fun l₁ l₂ u ↦ by simp [add_mul])
      (fun q l u ↦ by
        rw [map_smul, Rat.smul_def, Rat.smul_def, mul_assoc])
      (fun l u₁ u₂ ↦ by simp [mul_add])
      (fun q l u ↦ by
        rw [map_smul, Rat.smul_def, Rat.smul_def, mul_left_comm])

/-- Definitional characterization of `dehnEval` on pure tensors. -/
theorem dehnEval_def (f g : ℝ →ₗ[ℚ] ℝ) (hg : g Real.pi = 0) (l θ : ℝ) :
    dehnEval f g hg (l ⊗ₜ[ℚ] angleModPi θ) = f l * g θ := by
  simp [dehnEval, angleModPi_def]

@[simp]
lemma dehnEval_tmul (f g : ℝ →ₗ[ℚ] ℝ) (hg : g Real.pi = 0) (l θ : ℝ) :
    dehnEval f g hg (l ⊗ₜ[ℚ] angleModPi θ) = f l * g θ :=
  dehnEval_def f g hg l θ

/-- Evaluation of `dehnEval` on a finite edge-angle family Dehn invariant. -/
theorem dehnEval_dehnInvariant {ι : Type*} (f g : ℝ →ₗ[ℚ] ℝ) (hg : g Real.pi = 0)
    (s : Finset ι) (len angle : ι → ℝ) :
    dehnEval f g hg (dehnInvariant s len angle) = ∑ i ∈ s, f (len i) * g (angle i) := by
  simp only [dehnInvariant_def, map_sum, dehnEval_tmul]

/-- A pure tensor `l ⊗ₜ[ℚ] angleModPi θ` in `DehnSpace` is nonzero whenever `l ≠ 0` and
`θ` is not a rational multiple of `π`. -/
theorem tmul_angleModPi_ne_zero {l θ : ℝ} (hl : l ≠ 0)
    (hθ : ∀ q : ℚ, (q : ℝ) * Real.pi ≠ θ) :
    l ⊗ₜ[ℚ] angleModPi θ ≠ 0 := by
  have hl_notMem : l ∉ (⊥ : Submodule ℚ ℝ) := by
    simp only [Submodule.mem_bot]
    exact hl
  obtain ⟨f₀, hf₀, _⟩ := Submodule.exists_le_ker_of_notMem hl_notMem
  have hθ_notMem : θ ∉ Submodule.span ℚ ({Real.pi} : Set ℝ) := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨q, hq⟩
    rw [Rat.smul_def] at hq
    exact hθ q hq
  obtain ⟨g₀, hg₀, hg₀_ker⟩ := Submodule.exists_le_ker_of_notMem hθ_notMem
  let incl : ℚ →ₗ[ℚ] ℝ := Algebra.linearMap ℚ ℝ
  let f : ℝ →ₗ[ℚ] ℝ := incl.comp f₀
  let g : ℝ →ₗ[ℚ] ℝ := incl.comp g₀
  have hg_pi : g Real.pi = 0 := by
    have hmem : Real.pi ∈ LinearMap.ker g₀ :=
      hg₀_ker (Submodule.subset_span (Set.mem_singleton Real.pi))
    simp only [g, LinearMap.comp_apply, LinearMap.mem_ker.mp hmem, map_zero]
  intro hzero
  have heval := congrArg (dehnEval f g hg_pi) hzero
  rw [dehnEval_tmul, map_zero] at heval
  have hfl : f l ≠ 0 := by
    simp only [f, incl, LinearMap.comp_apply, Algebra.linearMap_apply, ne_eq,
      map_eq_zero_iff _ (RingHom.injective (algebraMap ℚ ℝ))]
    exact hf₀
  have hgθ : g θ ≠ 0 := by
    simp only [g, incl, LinearMap.comp_apply, Algebra.linearMap_apply, ne_eq,
      map_eq_zero_iff _ (RingHom.injective (algebraMap ℚ ℝ))]
    exact hg₀
  exact mul_ne_zero hfl hgθ heval

/-! ### Hilbert's Third Problem irrationality and polyhedral witnesses -/

private def chebyshevThreeSeq : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | n + 2 => 2 * chebyshevThreeSeq (n + 1) - 9 * chebyshevThreeSeq n

private lemma chebyshevThreeSeq_eq_three_pow_mul_cos (n : ℕ) :
    (chebyshevThreeSeq n : ℝ) = (3 : ℝ) ^ n * Real.cos (n * Real.arccos (1 / 3)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      simp [chebyshevThreeSeq]
    | 1 =>
      simp only [chebyshevThreeSeq, Int.cast_one, pow_one, Nat.cast_one, one_mul]
      rw [Real.cos_arccos (by norm_num) (by norm_num)]
      norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      have hcos : Real.cos (Real.arccos (1 / 3)) = 1 / 3 :=
        Real.cos_arccos (by norm_num) (by norm_num)
      set α : ℝ := Real.arccos (1 / 3)
      have hsum :
          Real.cos (((m + 2 : ℕ) : ℝ) * α) + Real.cos ((m : ℝ) * α) =
            2 * Real.cos (((m + 1 : ℕ) : ℝ) * α) * Real.cos α := by
        have hadd : ((m + 2 : ℕ) : ℝ) * α = ((m + 1 : ℕ) : ℝ) * α + α := by
          push_cast; ring
        have hsub : (m : ℝ) * α = ((m + 1 : ℕ) : ℝ) * α - α := by
          push_cast; ring
        rw [hadd, hsub, Real.cos_add, Real.cos_sub]
        ring
      have hrec :
          Real.cos (((m + 2 : ℕ) : ℝ) * α) =
            2 * Real.cos (((m + 1 : ℕ) : ℝ) * α) * (1 / 3) - Real.cos ((m : ℝ) * α) := by
        rw [hcos] at hsum
        linarith
      simp only [chebyshevThreeSeq, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      rw [h1, h0, hrec]
      ring

private lemma chebyshevThreeSeq_mod_three (m : ℕ) :
    chebyshevThreeSeq (m + 1) % 3 = (2 : ℤ) ^ m % 3 := by
  induction m with
  | zero =>
    rfl
  | succ k ih =>
    change (2 * chebyshevThreeSeq (k + 1) - 9 * chebyshevThreeSeq k) % 3 = (2 : ℤ) ^ (k + 1) % 3
    have hpow : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by ring
    rw [hpow]
    omega

private lemma not_three_dvd_chebyshevThreeSeq {n : ℕ} (hn : 0 < n) :
    ¬ ((3 : ℤ) ∣ chebyshevThreeSeq n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  intro hdvd
  have hmod : chebyshevThreeSeq (m + 1) % 3 = 0 := Int.emod_eq_zero_of_dvd hdvd
  rw [chebyshevThreeSeq_mod_three] at hmod
  have h3dvd : (3 : ℤ) ∣ (2 : ℤ) ^ m := Int.dvd_of_emod_eq_zero hmod
  have h3dvdNat : 3 ∣ 2 ^ m := by
    rw [← Int.natCast_dvd_natCast]
    push_cast
    exact h3dvd
  have hcop : Nat.Coprime 3 (2 ^ m) := (by decide : Nat.Coprime 3 2).pow_right m
  have h3dvd1 : 3 ∣ 1 := hcop.dvd_of_dvd_mul_right (by simpa using h3dvdNat)
  omega

/-- `arccos (1 / 3)` is not a rational multiple of `π` (the arithmetic core of Hilbert's Third
Problem). -/
theorem not_exists_rat_mul_pi_eq_arccos_one_third :
    ∀ q : ℚ, (q : ℝ) * Real.pi ≠ Real.arccos (1 / 3) := by
  intro q hq
  have hden_pos : 0 < q.den := q.pos
  have hmul : (q.den : ℝ) * Real.arccos (1 / 3) = (q.num : ℝ) * Real.pi := by
    rw [← hq, ← mul_assoc]
    have hq_eq : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
      have h1 : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
        exact_mod_cast (Rat.num_div_den q).symm
      rw [h1]
      have hne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden_pos)
      field_simp [hne]
    rw [hq_eq]
  have hcos : Real.cos ((q.den : ℝ) * Real.arccos (1 / 3)) = (-1 : ℝ) ^ q.num := by
    rw [hmul, Real.cos_int_mul_pi]
  have hseq_real : (chebyshevThreeSeq q.den : ℝ) = (3 : ℝ) ^ q.den * (-1 : ℝ) ^ q.num := by
    rw [chebyshevThreeSeq_eq_three_pow_mul_cos, hcos]
  have hdvd_pow : (3 : ℤ) ∣ (3 : ℤ) ^ q.den := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hden_pos)
    rw [hm, pow_succ']
    exact dvd_mul_right 3 _
  have hdvd : (3 : ℤ) ∣ chebyshevThreeSeq q.den := by
    rcases Int.even_or_odd q.num with ⟨k, hk⟩ | ⟨k, hk⟩
    · have h2 : (-1 : ℝ) ^ q.num = 1 := by
        rw [hk]
        exact Even.neg_one_zpow ⟨k, rfl⟩
      rw [h2, mul_one] at hseq_real
      have hint : chebyshevThreeSeq q.den = (3 : ℤ) ^ q.den := by
        exact_mod_cast hseq_real
      rw [hint]
      exact hdvd_pow
    · have h2 : (-1 : ℝ) ^ q.num = -1 := by
        rw [hk]
        exact Odd.neg_one_zpow ⟨k, rfl⟩
      rw [h2, mul_neg_one] at hseq_real
      have hint : chebyshevThreeSeq q.den = -((3 : ℤ) ^ q.den) := by
        exact_mod_cast hseq_real
      rw [hint]
      exact dvd_neg.mpr hdvd_pow
  exact not_three_dvd_chebyshevThreeSeq hden_pos hdvd

/-- A cube of side length `a` (12 edges of length `a` and dihedral angle `π / 2`) has Dehn
invariant `0`. -/
theorem dehnInvariant_cube_eq_zero (a : ℝ) :
    dehnInvariant (Finset.univ : Finset (Fin 12)) (fun _ ↦ a) (fun _ ↦ Real.pi / 2) = 0 := by
  refine dehnInvariant_eq_zero_of_rational_mul_pi _ _ fun _ _ ↦ ⟨1 / 2, ?_⟩
  push_cast
  ring

/-- A single edge of length `1` and angle `1` radian has nonzero Dehn invariant. -/
theorem dehnInvariant_singleton_one_one_ne_zero :
    dehnInvariant ({(0 : Fin 1)} : Finset (Fin 1)) (fun _ ↦ 1) (fun _ ↦ 1) ≠ 0 := by
  rw [dehnInvariant_singleton]
  refine tmul_angleModPi_ne_zero one_ne_zero fun q hq ↦ ?_
  have hq_ne : q ≠ 0 := by
    intro h0
    subst h0
    norm_num at hq
  have hpi : ((q⁻¹ : ℚ) : ℝ) = Real.pi := by
    rw [Rat.cast_inv]
    have hqR : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq_ne
    field_simp [hqR]
    linarith
  exact irrational_pi ⟨q⁻¹, hpi⟩

/-- A regular tetrahedron of edge length `a > 0` (6 edges of length `a` and dihedral angle
`arccos (1 / 3)`) has nonzero Dehn invariant. -/
theorem dehnInvariant_regularTetrahedron_ne_zero {a : ℝ} (ha : 0 < a) :
    dehnInvariant (Finset.univ : Finset (Fin 6)) (fun _ ↦ a)
      (fun _ ↦ Real.arccos (1 / 3)) ≠ 0 := by
  rw [dehnInvariant_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hsmul : (6 : ℕ) • (a ⊗ₜ[ℚ] angleModPi (Real.arccos (1 / 3))) =
      ((6 : ℝ) * a) ⊗ₜ[ℚ] angleModPi (Real.arccos (1 / 3)) := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, TensorProduct.smul_tmul' ((6 : ℕ) : ℚ) a, Rat.smul_def]
    norm_num
  rw [hsmul]
  exact tmul_angleModPi_ne_zero (by positivity) not_exists_rat_mul_pi_eq_arccos_one_third

end EuclideanGeometry
