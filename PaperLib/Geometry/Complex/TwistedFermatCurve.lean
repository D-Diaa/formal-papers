module

public import PaperLib.Geometry.Complex.FermatCurve
public import TauCeti.AlgebraicTopology.ThricePuncturedSphere.Basic

/-!
# Group Relations, Fixed Points, and Quotient Maps of Twisted Fermat Curves

Automorphism group relations, involutivity, exact orders, distinguished fixed points, and
continuous `k²`-fold and `3k²`-fold quotient maps to the Riemann sphere `OnePoint ℂ` for the
symmetric cube-root-twisted Fermat curve `x^k + ζ y^k + ζ^2 z^k = 0`. All results are proved under
standard Lean axioms.

## Main declarations

- `ComplexFermatCurve.phi1_iterate_eq_self`, `ComplexFermatCurve.phi2_iterate_eq_self`,
  `ComplexFermatCurve.sigma_iterate_three`, `ComplexFermatCurve.phi1_phi2_comm`,
  `ComplexFermatCurve.sigma_conj_phi2`, `ComplexFermatCurve.sigma_conj_phi1`,
  `ComplexFermatCurve.delta_involutive`, `ComplexFermatCurve.mu_involutive`,
  `ComplexFermatCurve.kappa_involutive`.
- `ComplexFermatCurve.orderOf_phi1`, `ComplexFermatCurve.orderOf_phi2`,
  `ComplexFermatCurve.orderOf_sigma`.
- `ComplexFermatCurve.p11`, `ComplexFermatCurve.p12`, `ComplexFermatCurve.p13`,
  `ComplexFermatCurve.q11`, together with their fixed-point identities (`ComplexFermatCurve.mu_p11`,
  `ComplexFermatCurve.mu_p13`, `ComplexFermatCurve.mu_p12`, `ComplexFermatCurve.phi1_mu_p12`,
  `ComplexFermatCurve.kappa_p11`, `ComplexFermatCurve.kappa_p12`,
  `ComplexFermatCurve.kappa_p13`, `ComplexFermatCurve.delta_p11`,
  `ComplexFermatCurve.kappa_q11`, `ComplexFermatCurve.sigma_q11`).
- `ComplexFermatCurve.thricePuncturedSphere`, `ComplexFermatCurve.abelianQuotientMap`,
  `ComplexFermatCurve.fullQuotientMap`, their continuity, and their automorphism invariance.
-/

public section

noncomputable section

open Filter Metric Set TauCeti Topology
open scoped OnePoint Topology

namespace ComplexFermatCurve

/-! ### 1. Coordinate Helpers and Action Lemmas -/

private def vec3 (x y z : ℂ) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

private lemma vec3_apply_zero (x y z : ℂ) : vec3 x y z 0 = x := rfl

private lemma vec3_apply_one (x y z : ℂ) : vec3 x y z 1 = y := rfl

private lemma vec3_apply_two (x y z : ℂ) : vec3 x y z 2 = z := rfl

private lemma vec3_ext {u v : EuclideanSpace ℂ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i
  fin_cases i <;> assumption

private lemma exp_two_pi_I_div_pow (k : ℕ) :
    (Complex.exp (2 * Real.pi * Complex.I / (k : ℂ))) ^ k = 1 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [← Complex.exp_nat_mul]
    have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
    have h : (k : ℂ) * (2 * Real.pi * Complex.I / (k : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [hkC]
    rw [h]
    exact Complex.exp_two_pi_mul_I

private lemma exp_neg_two_pi_I_div_pow (k : ℕ) :
    (Complex.exp (-(2 * Real.pi * Complex.I / (k : ℂ)))) ^ k = 1 := by
  rw [Complex.exp_neg, inv_pow, exp_two_pi_I_div_pow, inv_one]

private lemma exp_two_pi_I_div_three_k_pow {k : ℕ} (hk : 1 ≤ k) :
    (Complex.exp (2 * Real.pi * Complex.I / (3 * (k : ℂ)))) ^ k = cubeRootUnity := by
  rw [← Complex.exp_nat_mul, cubeRootUnity_def]
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  congr 1
  field_simp [hkC]

private lemma exp_neg_two_pi_I_div_three_k_pow {k : ℕ} (hk : 1 ≤ k) :
    (Complex.exp (-(2 * Real.pi * Complex.I / (3 * (k : ℂ))))) ^ k = cubeRootUnity ^ 2 := by
  rw [Complex.exp_neg, inv_pow, exp_two_pi_I_div_three_k_pow hk]
  apply inv_eq_of_mul_eq_one_right
  calc cubeRootUnity * cubeRootUnity ^ 2 = cubeRootUnity ^ 3 := by ring
    _ = 1 := cubeRootUnity_pow_three

private lemma exp_four_pi_I_div_three_k_pow {k : ℕ} (hk : 1 ≤ k) :
    (Complex.exp (4 * Real.pi * Complex.I / (3 * (k : ℂ)))) ^ k = cubeRootUnity ^ 2 := by
  have h : 4 * (Real.pi : ℂ) * Complex.I / (3 * (k : ℂ)) =
      ((2 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (3 * (k : ℂ))) := by
    push_cast
    ring
  rw [h, Complex.exp_nat_mul, pow_right_comm, exp_two_pi_I_div_three_k_pow hk]

private lemma phi1_mkVec (k : ℕ) {v : EuclideanSpace ℂ (Fin 3)} (hv : v ≠ 0)
    (hf : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k v = 0) :
    ∃ (hv' : vec3 (Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) * v 0) (v 1) (v 2) ≠ 0)
      (hf' : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k
        (vec3 (Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) * v 0) (v 1) (v 2)) = 0),
      phi1 k (mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k v hv hf) = mkVec 1 cubeRootUnity
        (cubeRootUnity ^ 2) k
        (vec3 (Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) * v 0) (v 1) (v 2)) hv' hf' := by
  refine ⟨fun h0 ↦ hv <| vec3_ext
    (by simpa [vec3_apply_zero, Complex.exp_ne_zero] using
      congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 0) h0)
    (by simpa [vec3_apply_one] using congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 1) h0)
    (by simpa [vec3_apply_two] using congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 2) h0), ?_, ?_⟩
  · simpa only [fermatForm_apply, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
      mul_pow, exp_two_pi_I_div_pow, one_mul] using hf
  · exact phi1_apply_mkVec k v hv hf _ _

private lemma phi1_symm_mkVec (k : ℕ) {v : EuclideanSpace ℂ (Fin 3)} (hv : v ≠ 0)
    (hf : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k v = 0) :
    ∃ (hv' : vec3 (Complex.exp (-(2 * Real.pi * Complex.I / (k : ℂ))) * v 0) (v 1) (v 2) ≠ 0)
      (hf' : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k
        (vec3 (Complex.exp (-(2 * Real.pi * Complex.I / (k : ℂ))) * v 0) (v 1) (v 2)) = 0),
      (phi1 k).symm (mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k v hv hf) = mkVec 1 cubeRootUnity
        (cubeRootUnity ^ 2) k
        (vec3 (Complex.exp (-(2 * Real.pi * Complex.I / (k : ℂ))) * v 0) (v 1) (v 2))
        hv' hf' := by
  refine ⟨fun h0 ↦ hv <| vec3_ext
    (by simpa [vec3_apply_zero, Complex.exp_ne_zero] using
      congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 0) h0)
    (by simpa [vec3_apply_one] using congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 1) h0)
    (by simpa [vec3_apply_two] using congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 2) h0), ?_, ?_⟩
  · simpa only [fermatForm_apply, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
      mul_pow, exp_neg_two_pi_I_div_pow, one_mul] using hf
  · exact phi1_symm_apply_mkVec k v hv hf _ _

private lemma phi2_mkVec (k : ℕ) {v : EuclideanSpace ℂ (Fin 3)} (hv : v ≠ 0)
    (hf : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k v = 0) :
    ∃ (hv' : vec3 (v 0) (Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) * v 1) (v 2) ≠ 0)
      (hf' : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k
        (vec3 (v 0) (Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) * v 1) (v 2)) = 0),
      phi2 k (mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k v hv hf) = mkVec 1 cubeRootUnity
        (cubeRootUnity ^ 2) k
        (vec3 (v 0) (Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) * v 1) (v 2)) hv' hf' := by
  refine ⟨fun h0 ↦ hv <| vec3_ext
    (by simpa [vec3_apply_zero] using congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 0) h0)
    (by simpa [vec3_apply_one, Complex.exp_ne_zero] using
      congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 1) h0)
    (by simpa [vec3_apply_two] using congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 2) h0), ?_, ?_⟩
  · simpa only [fermatForm_apply, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
      mul_pow, exp_two_pi_I_div_pow, one_mul] using hf
  · exact phi2_apply_mkVec k v hv hf _ _

private lemma phi2_symm_mkVec (k : ℕ) {v : EuclideanSpace ℂ (Fin 3)} (hv : v ≠ 0)
    (hf : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k v = 0) :
    ∃ (hv' : vec3 (v 0) (Complex.exp (-(2 * Real.pi * Complex.I / (k : ℂ))) * v 1) (v 2) ≠ 0)
      (hf' : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k
        (vec3 (v 0) (Complex.exp (-(2 * Real.pi * Complex.I / (k : ℂ))) * v 1) (v 2)) = 0),
      (phi2 k).symm (mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k v hv hf) = mkVec 1 cubeRootUnity
        (cubeRootUnity ^ 2) k
        (vec3 (v 0) (Complex.exp (-(2 * Real.pi * Complex.I / (k : ℂ))) * v 1) (v 2))
        hv' hf' := by
  refine ⟨fun h0 ↦ hv <| vec3_ext
    (by simpa [vec3_apply_zero] using congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 0) h0)
    (by simpa [vec3_apply_one, Complex.exp_ne_zero] using
      congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 1) h0)
    (by simpa [vec3_apply_two] using congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 2) h0), ?_, ?_⟩
  · simpa only [fermatForm_apply, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
      mul_pow, exp_neg_two_pi_I_div_pow, one_mul] using hf
  · exact phi2_symm_apply_mkVec k v hv hf _ _

private lemma sigma_mkVec {k : ℕ} {v : EuclideanSpace ℂ (Fin 3)} (hv : v ≠ 0)
    (hf : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k v = 0) :
    ∃ (hv' : vec3 (v 1) (v 2) (v 0) ≠ 0)
      (hf' : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k (vec3 (v 1) (v 2) (v 0)) = 0),
      sigma k (mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k v hv hf) =
        mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k (vec3 (v 1) (v 2) (v 0)) hv' hf' := by
  have hv' : vec3 (v 1) (v 2) (v 0) ≠ 0 := by
    intro h0
    apply hv
    refine vec3_ext ?_ ?_ ?_
    · have h := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 2) h0
      simpa [vec3_apply_two] using h
    · have h := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 0) h0
      simpa [vec3_apply_zero] using h
    · have h := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 1) h0
      simpa [vec3_apply_one] using h
  have hf' : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k (vec3 (v 1) (v 2) (v 0)) = 0 := by
    simp only [fermatForm_apply, vec3_apply_zero, vec3_apply_one, vec3_apply_two] at hf ⊢
    have h3 := cubeRootUnity_pow_three
    calc 1 * v 1 ^ k + cubeRootUnity * v 2 ^ k + cubeRootUnity ^ 2 * v 0 ^ k
        = cubeRootUnity ^ 2 * (1 * v 0 ^ k + cubeRootUnity * v 1 ^ k +
            cubeRootUnity ^ 2 * v 2 ^ k) := by
          linear_combination -v 1 ^ k * h3 - cubeRootUnity * v 2 ^ k * h3
      _ = 0 := by rw [hf, mul_zero]
  exact ⟨hv', hf', sigma_apply_mkVec k v hv hf hv' hf'⟩

private lemma sigma_symm_mkVec {k : ℕ} {v : EuclideanSpace ℂ (Fin 3)} (hv : v ≠ 0)
    (hf : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k v = 0) :
    ∃ (hv' : vec3 (v 2) (v 0) (v 1) ≠ 0)
      (hf' : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k (vec3 (v 2) (v 0) (v 1)) = 0),
      (sigma k).symm (mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k v hv hf) =
        mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k (vec3 (v 2) (v 0) (v 1)) hv' hf' := by
  have hv' : vec3 (v 2) (v 0) (v 1) ≠ 0 := by
    intro h0
    apply hv
    refine vec3_ext ?_ ?_ ?_
    · have h := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 1) h0
      simpa [vec3_apply_one] using h
    · have h := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 2) h0
      simpa [vec3_apply_two] using h
    · have h := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 0) h0
      simpa [vec3_apply_zero] using h
  have hf' : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k (vec3 (v 2) (v 0) (v 1)) = 0 := by
    simp only [fermatForm_apply, vec3_apply_zero, vec3_apply_one, vec3_apply_two] at hf ⊢
    have h3 := cubeRootUnity_pow_three
    calc 1 * v 2 ^ k + cubeRootUnity * v 0 ^ k + cubeRootUnity ^ 2 * v 1 ^ k
        = cubeRootUnity * (1 * v 0 ^ k + cubeRootUnity * v 1 ^ k +
            cubeRootUnity ^ 2 * v 2 ^ k) := by
          linear_combination -v 2 ^ k * h3
      _ = 0 := by rw [hf, mul_zero]
  exact ⟨hv', hf', sigma_symm_apply_mkVec k v hv hf hv' hf'⟩

/-! ### 2. Group Relations, Involutivity, and Exact Orders -/

private lemma phi1_iterate_mkVec (k : ℕ) (v : EuclideanSpace ℂ (Fin 3)) (hv : v ≠ 0)
    (hf : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k v = 0) (m : ℕ)
    (hv' : vec3 (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)) * v 0)
      (v 1) (v 2) ≠ 0)
    (hf' : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k
      (vec3 (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)) * v 0)
        (v 1) (v 2)) = 0) :
    (phi1 k)^[m] (mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k v hv hf) =
      mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k
        (vec3 (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)) * v 0)
          (v 1) (v 2)) hv' hf' := by
  induction m with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    rw [mkVec_eq_mkVec_iff]
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]
    refine vec3_ext ?_ ?_ ?_ <;> simp [vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  | succ m ih =>
    have hvm : vec3 (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)) * v 0)
        (v 1) (v 2) ≠ 0 := by
      intro h0
      apply hv
      refine vec3_ext ?_ ?_ ?_
      · have h := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 0) h0
        simpa [vec3_apply_zero, Complex.exp_ne_zero] using h
      · have h := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 1) h0
        simpa [vec3_apply_one] using h
      · have h := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 2) h0
        simpa [vec3_apply_two] using h
    have hfm : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k
        (vec3 (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)) * v 0)
          (v 1) (v 2)) = 0 := by
      simp only [fermatForm_apply, vec3_apply_zero, vec3_apply_one, vec3_apply_two, mul_pow]
      have hexp : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)) ^ k = 1 := by
        have h : 2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ) =
            (m : ℕ) * (2 * Real.pi * Complex.I / (k : ℂ)) := by ring
        rw [h, Complex.exp_nat_mul, pow_right_comm, exp_two_pi_I_div_pow, one_pow]
      rw [hexp, one_mul, ← fermatForm_apply]
      exact hf
    obtain ⟨hv_step, hf_step, hstep⟩ := phi1_mkVec k hvm hfm
    rw [Function.iterate_succ_apply', ih hvm hfm, hstep, mkVec_eq_mkVec_iff]
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]
    refine vec3_ext ?_ ?_ ?_
    · simp only [vec3_apply_zero]
      change Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) / (k : ℂ)) * v 0 =
        Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) *
          (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)) * v 0)
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · simp [vec3_apply_one]
    · simp [vec3_apply_two]

private lemma phi2_iterate_mkVec (k : ℕ) (v : EuclideanSpace ℂ (Fin 3)) (hv : v ≠ 0)
    (hf : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k v = 0) (m : ℕ)
    (hv' : vec3 (v 0) (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)) * v 1)
      (v 2) ≠ 0)
    (hf' : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k
      (vec3 (v 0) (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)) * v 1)
        (v 2)) = 0) :
    (phi2 k)^[m] (mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k v hv hf) =
      mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k
        (vec3 (v 0) (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)) * v 1)
          (v 2)) hv' hf' := by
  induction m with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    rw [mkVec_eq_mkVec_iff]
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]
    refine vec3_ext ?_ ?_ ?_ <;> simp [vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  | succ m ih =>
    have hvm : vec3 (v 0)
        (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)) * v 1) (v 2) ≠ 0 := by
      intro h0
      apply hv
      refine vec3_ext ?_ ?_ ?_
      · have h := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 0) h0
        simpa [vec3_apply_zero] using h
      · have h := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 1) h0
        simpa [vec3_apply_one, Complex.exp_ne_zero] using h
      · have h := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 2) h0
        simpa [vec3_apply_two] using h
    have hfm : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k
        (vec3 (v 0) (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)) * v 1)
          (v 2)) = 0 := by
      simp only [fermatForm_apply, vec3_apply_zero, vec3_apply_one, vec3_apply_two, mul_pow]
      have hexp : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)) ^ k = 1 := by
        have h : 2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ) =
            (m : ℕ) * (2 * Real.pi * Complex.I / (k : ℂ)) := by ring
        rw [h, Complex.exp_nat_mul, pow_right_comm, exp_two_pi_I_div_pow, one_pow]
      rw [hexp, one_mul]
      rw [fermatForm_apply] at hf
      linear_combination hf
    obtain ⟨hv_step, hf_step, hstep⟩ := phi2_mkVec k hvm hfm
    rw [Function.iterate_succ_apply', ih hvm hfm, hstep, mkVec_eq_mkVec_iff]
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]
    refine vec3_ext ?_ ?_ ?_
    · simp [vec3_apply_zero]
    · simp only [vec3_apply_one]
      change Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) / (k : ℂ)) * v 1 =
        Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) *
          (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)) * v 1)
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · simp [vec3_apply_two]

/-- `(phi1 k)^[k] = id`. -/
theorem phi1_iterate_eq_self (k : ℕ) (p : twistedFermatCurve k) :
    (phi1 k)^[k] p = p := by
  obtain ⟨v, hv, hf, rfl⟩ := mkVec_surjective 1 cubeRootUnity (cubeRootUnity ^ 2) k p
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (k : ℂ)) = 1 := by
    by_cases hk : k = 0
    · subst hk; simp
    · have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
      rw [mul_div_cancel_right₀ _ hkC]
      exact Complex.exp_two_pi_mul_I
  have hvec : vec3 (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (k : ℂ)) * v 0)
      (v 1) (v 2) = v := by
    rw [hexp, one_mul]
    exact vec3_ext rfl rfl rfl
  rw [phi1_iterate_mkVec k v hv hf k (by rw [hvec]; exact hv) (by rw [hvec]; exact hf)]
  rw [mkVec_eq_mkVec_iff]
  exact ⟨1, one_ne_zero, by rw [one_smul, hvec]⟩

/-- `(phi2 k)^[k] = id`. -/
theorem phi2_iterate_eq_self (k : ℕ) (p : twistedFermatCurve k) :
    (phi2 k)^[k] p = p := by
  obtain ⟨v, hv, hf, rfl⟩ := mkVec_surjective 1 cubeRootUnity (cubeRootUnity ^ 2) k p
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (k : ℂ)) = 1 := by
    by_cases hk : k = 0
    · subst hk; simp
    · have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
      rw [mul_div_cancel_right₀ _ hkC]
      exact Complex.exp_two_pi_mul_I
  have hvec : vec3 (v 0)
      (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (k : ℂ)) * v 1) (v 2) = v := by
    rw [hexp, one_mul]
    exact vec3_ext rfl rfl rfl
  rw [phi2_iterate_mkVec k v hv hf k (by rw [hvec]; exact hv) (by rw [hvec]; exact hf)]
  rw [mkVec_eq_mkVec_iff]
  exact ⟨1, one_ne_zero, by rw [one_smul, hvec]⟩

private lemma mkVec_eq_self_of_vec3_eq {k : ℕ} {v : EuclideanSpace ℂ (Fin 3)}
    {x y z : ℂ} {hv' : vec3 x y z ≠ 0}
    {hf' : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k (vec3 x y z) = 0}
    {hv : v ≠ 0} {hf : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k v = 0}
    (h0 : x = v 0) (h1 : y = v 1) (h2 : z = v 2) :
    mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k (vec3 x y z) hv' hf' =
      mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k v hv hf := by
  rw [mkVec_eq_mkVec_iff]
  refine ⟨1, one_ne_zero, ?_⟩
  rw [one_smul]
  exact vec3_ext (by simp only [vec3_apply_zero, h0])
    (by simp only [vec3_apply_one, h1])
    (by simp only [vec3_apply_two, h2])

/-- `(sigma k)^[3] = id`. -/
theorem sigma_iterate_three (k : ℕ) (p : twistedFermatCurve k) :
    (sigma k)^[3] p = p := by
  obtain ⟨v, hv, hf, rfl⟩ := mkVec_surjective 1 cubeRootUnity (cubeRootUnity ^ 2) k p
  obtain ⟨hv1, hf1, h1⟩ := sigma_mkVec hv hf
  obtain ⟨hv2, hf2, h2⟩ := sigma_mkVec hv1 hf1
  obtain ⟨hv3, hf3, h3⟩ := sigma_mkVec hv2 hf2
  change sigma k (sigma k (sigma k _)) = _
  rw [h1, h2, h3]
  exact mkVec_eq_self_of_vec3_eq rfl rfl rfl

/-- Commutativity of `phi1 k` and `phi2 k`. -/
theorem phi1_phi2_comm (k : ℕ) (p : twistedFermatCurve k) :
    phi1 k (phi2 k p) = phi2 k (phi1 k p) := by
  obtain ⟨v, hv, hf, rfl⟩ := mkVec_surjective 1 cubeRootUnity (cubeRootUnity ^ 2) k p
  obtain ⟨hv2, hf2, h2⟩ := phi2_mkVec k hv hf
  obtain ⟨hv21, hf21, h21⟩ := phi1_mkVec k hv2 hf2
  obtain ⟨hv1, hf1, h1⟩ := phi1_mkVec k hv hf
  obtain ⟨hv12, hf12, h12⟩ := phi2_mkVec k hv1 hf1
  rw [h2, h21, h1, h12]
  exact mkVec_eq_self_of_vec3_eq rfl rfl rfl

/-- Semidirect conjugation relation `σ ∘ φ₂ ∘ σ⁻¹ = φ₁`. -/
theorem sigma_conj_phi2 (k : ℕ) (p : twistedFermatCurve k) :
    sigma k (phi2 k ((sigma k).symm p)) = phi1 k p := by
  obtain ⟨v, hv, hf, rfl⟩ := mkVec_surjective 1 cubeRootUnity (cubeRootUnity ^ 2) k p
  obtain ⟨hv1, hf1, h1⟩ := sigma_symm_mkVec hv hf
  obtain ⟨hv2, hf2, h2⟩ := phi2_mkVec k hv1 hf1
  obtain ⟨hv3, hf3, h3⟩ := sigma_mkVec hv2 hf2
  obtain ⟨hv4, hf4, h4⟩ := phi1_mkVec k hv hf
  rw [h1, h2, h3, h4]
  exact mkVec_eq_self_of_vec3_eq rfl rfl rfl

/-- Semidirect conjugation relation `σ ∘ φ₁ ∘ σ⁻¹ = φ₁⁻¹ ∘ φ₂⁻¹`. -/
theorem sigma_conj_phi1 (k : ℕ) (p : twistedFermatCurve k) :
    sigma k (phi1 k ((sigma k).symm p)) = (phi1 k).symm ((phi2 k).symm p) := by
  obtain ⟨v, hv, hf, rfl⟩ := mkVec_surjective 1 cubeRootUnity (cubeRootUnity ^ 2) k p
  obtain ⟨hv1, hf1, h1⟩ := sigma_symm_mkVec hv hf
  obtain ⟨hv2, hf2, h2⟩ := phi1_mkVec k hv1 hf1
  obtain ⟨hv3, hf3, h3⟩ := sigma_mkVec hv2 hf2
  obtain ⟨hv4, hf4, h4⟩ := phi2_symm_mkVec k hv hf
  obtain ⟨hv5, hf5, h5⟩ := phi1_symm_mkVec k hv4 hf4
  rw [h1, h2, h3, h4, h5, mkVec_eq_mkVec_iff]
  refine ⟨Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)), Complex.exp_ne_zero _,
    vec3_ext ?_ ?_ ?_⟩
  · simp only [PiLp.smul_apply, smul_eq_mul, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  · simp only [PiLp.smul_apply, smul_eq_mul, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  · simp only [PiLp.smul_apply, smul_eq_mul, vec3_apply_zero, vec3_apply_one, vec3_apply_two]

/-- `delta k` is an involution (`δ ∘ δ = id`). -/
theorem delta_involutive (k : ℕ) : Function.Involutive (delta k) := by
  intro p
  obtain ⟨v, hv, hf, rfl⟩ := mkVec_surjective 1 cubeRootUnity (cubeRootUnity ^ 2) k p
  let w : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2
    ![Complex.exp (-(2 * Real.pi * Complex.I / (3 * (k : ℂ)))) * v 2, v 1,
      Complex.exp (2 * Real.pi * Complex.I / (3 * (k : ℂ))) * v 0]
  have hw_eq : WithLp.toLp 2
      ![Complex.exp (-(2 * Real.pi * Complex.I / (3 * (k : ℂ)))) * w 2, w 1,
        Complex.exp (2 * Real.pi * Complex.I / (3 * (k : ℂ))) * w 0] = v := by
    ext i
    fin_cases i <;> simp [w, ← mul_assoc, ← Complex.exp_add]
  have hv1 : WithLp.toLp 2
      ![Complex.exp (-(2 * Real.pi * Complex.I / (3 * (k : ℂ)))) * v 2, v 1,
        Complex.exp (2 * Real.pi * Complex.I / (3 * (k : ℂ))) * v 0] ≠ 0 := fun h0 ↦ hv <| by
    ext i
    fin_cases i
    · simpa [Complex.exp_ne_zero] using congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 2) h0
    · simpa using congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 1) h0
    · simpa [Complex.exp_ne_zero] using congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 0) h0
  have hf1 : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k (WithLp.toLp 2
      ![Complex.exp (-(2 * Real.pi * Complex.I / (3 * (k : ℂ)))) * v 2, v 1,
        Complex.exp (2 * Real.pi * Complex.I / (3 * (k : ℂ))) * v 0]) = 0 := by
    by_cases hk : k = 0
    · subst hk; simp [fermatForm_apply, one_add_cubeRootUnity_add_sq]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
      simp [fermatForm_apply, mul_pow, exp_neg_two_pi_I_div_three_k_pow hk1,
        exp_two_pi_I_div_three_k_pow hk1]
      rw [fermatForm_apply] at hf
      linear_combination hf + v 0 ^ k * cubeRootUnity_pow_three
  have hv2 : WithLp.toLp 2
      ![Complex.exp (-(2 * Real.pi * Complex.I / (3 * (k : ℂ)))) * w 2, w 1,
        Complex.exp (2 * Real.pi * Complex.I / (3 * (k : ℂ))) * w 0] ≠ 0 := by
    rw [hw_eq]; exact hv
  have hf2 : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k (WithLp.toLp 2
      ![Complex.exp (-(2 * Real.pi * Complex.I / (3 * (k : ℂ)))) * w 2, w 1,
        Complex.exp (2 * Real.pi * Complex.I / (3 * (k : ℂ))) * w 0]) = 0 := by
    rw [hw_eq]; exact hf
  rw [delta_apply_mkVec k v hv hf hv1 hf1, delta_apply_mkVec k w hv1 hf1 hv2 hf2]
  congr 1

/-- `mu k` is an involution (`μ ∘ μ = id`). -/
theorem mu_involutive (k : ℕ) : Function.Involutive (mu k) := by
  intro p
  obtain ⟨v, hv, hf, rfl⟩ := mkVec_surjective 1 cubeRootUnity (cubeRootUnity ^ 2) k p
  let w : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![starRingEnd ℂ (v 0),
    Complex.exp (2 * Real.pi * Complex.I / (3 * (k : ℂ))) * starRingEnd ℂ (v 1),
    Complex.exp (4 * Real.pi * Complex.I / (3 * (k : ℂ))) * starRingEnd ℂ (v 2)]
  have hw_eq : WithLp.toLp 2 ![starRingEnd ℂ (w 0),
      Complex.exp (2 * Real.pi * Complex.I / (3 * (k : ℂ))) * starRingEnd ℂ (w 1),
      Complex.exp (4 * Real.pi * Complex.I / (3 * (k : ℂ))) * starRingEnd ℂ (w 2)] = v := by
    have hc1 : starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I / (3 * (k : ℂ))) =
        -(2 * Real.pi * Complex.I / (3 * (k : ℂ))) := by
      simp only [map_div₀, map_mul, map_natCast, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hc2 : starRingEnd ℂ (4 * (Real.pi : ℂ) * Complex.I / (3 * (k : ℂ))) =
        -(4 * Real.pi * Complex.I / (3 * (k : ℂ))) := by
      simp only [map_div₀, map_mul, map_natCast, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    ext i
    fin_cases i
    · simp [w]
    · simp [w, ← Complex.exp_conj, hc1, ← mul_assoc, ← Complex.exp_add]
    · simp [w, ← Complex.exp_conj, hc2, ← mul_assoc, ← Complex.exp_add]
  have hv1 : WithLp.toLp 2 ![starRingEnd ℂ (v 0),
      Complex.exp (2 * Real.pi * Complex.I / (3 * (k : ℂ))) * starRingEnd ℂ (v 1),
      Complex.exp (4 * Real.pi * Complex.I / (3 * (k : ℂ))) * starRingEnd ℂ (v 2)] ≠ 0 :=
    fun h0 ↦ hv <| by
      ext i
      fin_cases i
      · simpa using congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 0) h0
      · simpa [Complex.exp_ne_zero] using congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 1) h0
      · simpa [Complex.exp_ne_zero] using congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 2) h0
  have hf1 : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k (WithLp.toLp 2 ![starRingEnd ℂ (v 0),
      Complex.exp (2 * Real.pi * Complex.I / (3 * (k : ℂ))) * starRingEnd ℂ (v 1),
      Complex.exp (4 * Real.pi * Complex.I / (3 * (k : ℂ))) * starRingEnd ℂ (v 2)]) = 0 := by
    by_cases hk : k = 0
    · subst hk; simp [fermatForm_apply, one_add_cubeRootUnity_add_sq]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
      have hconj := congrArg (starRingEnd ℂ) hf
      rw [fermatForm_apply] at hconj
      simp only [map_add, map_mul, map_one, map_pow, map_zero, starRingEnd_cubeRootUnity] at hconj
      simp [fermatForm_apply, mul_pow, exp_two_pi_I_div_three_k_pow hk1,
        exp_four_pi_I_div_three_k_pow hk1]
      linear_combination hconj
  have hv2 : WithLp.toLp 2 ![starRingEnd ℂ (w 0),
      Complex.exp (2 * Real.pi * Complex.I / (3 * (k : ℂ))) * starRingEnd ℂ (w 1),
      Complex.exp (4 * Real.pi * Complex.I / (3 * (k : ℂ))) * starRingEnd ℂ (w 2)] ≠ 0 := by
    rw [hw_eq]; exact hv
  have hf2 : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k (WithLp.toLp 2 ![starRingEnd ℂ (w 0),
      Complex.exp (2 * Real.pi * Complex.I / (3 * (k : ℂ))) * starRingEnd ℂ (w 1),
      Complex.exp (4 * Real.pi * Complex.I / (3 * (k : ℂ))) * starRingEnd ℂ (w 2)]) = 0 := by
    rw [hw_eq]; exact hf
  rw [mu_apply_mkVec k v hv hf hv1 hf1, mu_apply_mkVec k w hv1 hf1 hv2 hf2]
  congr 1

/-- `kappa k` is an involution (`κ ∘ κ = id`). -/
theorem kappa_involutive (k : ℕ) : Function.Involutive (kappa k) := by
  intro p
  obtain ⟨v, hv, hf, rfl⟩ := mkVec_surjective 1 cubeRootUnity (cubeRootUnity ^ 2) k p
  let w : EuclideanSpace ℂ (Fin 3) :=
    WithLp.toLp 2 ![starRingEnd ℂ (v 0), starRingEnd ℂ (v 2), starRingEnd ℂ (v 1)]
  have hw_eq : WithLp.toLp 2
      ![starRingEnd ℂ (w 0), starRingEnd ℂ (w 2), starRingEnd ℂ (w 1)] = v := by
    ext i; fin_cases i <;> simp [w]
  have hv1 : WithLp.toLp 2
      ![starRingEnd ℂ (v 0), starRingEnd ℂ (v 2), starRingEnd ℂ (v 1)] ≠ 0 := fun h0 ↦ hv <| by
    ext i
    fin_cases i
    · simpa using congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 0) h0
    · simpa using congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 2) h0
    · simpa using congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 1) h0
  have hf1 : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k (WithLp.toLp 2
      ![starRingEnd ℂ (v 0), starRingEnd ℂ (v 2), starRingEnd ℂ (v 1)]) = 0 := by
    have hconj := congrArg (starRingEnd ℂ) hf
    rw [fermatForm_apply] at hconj
    simp only [map_add, map_mul, map_one, map_pow, map_zero, starRingEnd_cubeRootUnity] at hconj
    simp [fermatForm_apply]
    linear_combination
      hconj - cubeRootUnity * (starRingEnd ℂ (v 2)) ^ k * cubeRootUnity_pow_three
  have hv2 : WithLp.toLp 2
      ![starRingEnd ℂ (w 0), starRingEnd ℂ (w 2), starRingEnd ℂ (w 1)] ≠ 0 := by
    rw [hw_eq]; exact hv
  have hf2 : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k (WithLp.toLp 2
      ![starRingEnd ℂ (w 0), starRingEnd ℂ (w 2), starRingEnd ℂ (w 1)]) = 0 := by
    rw [hw_eq]; exact hf
  rw [kappa_apply_mkVec k v hv hf hv1 hf1, kappa_apply_mkVec k w hv1 hf1 hv2 hf2]
  congr 1

/-! ### 3. Distinguished Points, Fixed-Point Properties, and Exact Orders -/

private lemma exp_pi_I_div_three_k_pow {k : ℕ} (hk : 1 ≤ k) :
    (Complex.exp (Real.pi * Complex.I / (3 * (k : ℂ)))) ^ k =
      Complex.exp (Real.pi * Complex.I / 3) := by
  rw [← Complex.exp_nat_mul]
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  congr 1
  field_simp [hkC]

private lemma cubeRootUnity_sq_mul_exp_pi_I_div_three :
    cubeRootUnity ^ 2 * Complex.exp (Real.pi * Complex.I / 3) = -cubeRootUnity := by
  rw [cubeRootUnity_def, ← Complex.exp_nat_mul, ← Complex.exp_add]
  have h : (2 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 3) + Real.pi * Complex.I / 3 =
      2 * Real.pi * Complex.I / 3 + Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

private lemma cubeRootUnity_mul_exp_pi_I_div_three :
    cubeRootUnity * Complex.exp (Real.pi * Complex.I / 3) = -1 := by
  rw [cubeRootUnity_def, ← Complex.exp_add]
  have h : 2 * (Real.pi : ℂ) * Complex.I / 3 + Real.pi * Complex.I / 3 = Real.pi * Complex.I := by
    ring
  rw [h, Complex.exp_pi_mul_I]

private lemma fermatForm_p11Vec {k : ℕ} (hk : 1 ≤ k) :
    fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k
      (vec3 0 1 (Complex.exp (Real.pi * Complex.I / (3 * (k : ℂ))))) = 0 := by
  have hk0 : k ≠ 0 := by omega
  simp only [fermatForm_apply, vec3_apply_zero, vec3_apply_one, vec3_apply_two, zero_pow hk0,
    mul_zero, zero_add, one_pow, mul_one, exp_pi_I_div_three_k_pow hk,
    cubeRootUnity_sq_mul_exp_pi_I_div_three, add_neg_cancel]

private lemma p11Vec_ne_zero (k : ℕ) :
    vec3 0 1 (Complex.exp (Real.pi * Complex.I / (3 * (k : ℂ)))) ≠ 0 := by
  intro h
  have h1 := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 1) h
  simp [vec3_apply_one] at h1

/-- The distinguished point `p₁₁ = [0 : 1 : exp(πi/(3k))]` on `twistedFermatCurve k`. -/
def p11 (k : ℕ) (hk : 1 ≤ k) : twistedFermatCurve k :=
  mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k
    (vec3 0 1 (Complex.exp (Real.pi * Complex.I / (3 * (k : ℂ)))))
    (p11Vec_ne_zero k) (fermatForm_p11Vec hk)

/-- Definitional unfolding of `p11`. -/
theorem p11_def (k : ℕ) (hk : 1 ≤ k)
    (hv : WithLp.toLp 2 ![0, 1, Complex.exp (Real.pi * Complex.I / (3 * (k : ℂ)))] ≠ 0)
    (hf : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k
      (WithLp.toLp 2 ![0, 1, Complex.exp (Real.pi * Complex.I / (3 * (k : ℂ)))]) = 0) :
    p11 k hk = mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k
      (WithLp.toLp 2 ![0, 1, Complex.exp (Real.pi * Complex.I / (3 * (k : ℂ)))]) hv hf := by
  rfl

private lemma p11_eq_mkVec (k : ℕ) (hk : 1 ≤ k) :
    p11 k hk = mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k
      (vec3 0 1 (Complex.exp (Real.pi * Complex.I / (3 * (k : ℂ)))))
      (p11Vec_ne_zero k) (fermatForm_p11Vec hk) := by
  rfl

/-- The distinguished point `p₁₂ = σ⁻¹(p₁₁) = [exp(πi/(3k)) : 0 : 1]` on
`twistedFermatCurve k`. -/
def p12 (k : ℕ) (hk : 1 ≤ k) : twistedFermatCurve k :=
  (sigma k).symm (p11 k hk)

/-- Definitional unfolding of `p12`. -/
theorem p12_def (k : ℕ) (hk : 1 ≤ k) : p12 k hk = (sigma k).symm (p11 k hk) := by rfl

/-- The distinguished point `p₁₃ = σ(p₁₁) = [1 : exp(πi/(3k)) : 0]` on
`twistedFermatCurve k`. -/
def p13 (k : ℕ) (hk : 1 ≤ k) : twistedFermatCurve k :=
  sigma k (p11 k hk)

/-- Definitional unfolding of `p₁₃`. -/
theorem p13_def (k : ℕ) (hk : 1 ≤ k) : p13 k hk = sigma k (p11 k hk) := by rfl

private lemma q11Vec_ne_zero : vec3 1 1 1 ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 0) h
  simp [vec3_apply_zero] at h0

private lemma fermatForm_q11Vec (k : ℕ) :
    fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k (vec3 1 1 1) = 0 := by
  simp [fermatForm_apply, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
    one_add_cubeRootUnity_add_sq]

/-- The symmetric diagonal point `q₁₁ = [1 : 1 : 1]` on `twistedFermatCurve k`. -/
def q11 (k : ℕ) : twistedFermatCurve k :=
  mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k (vec3 1 1 1) q11Vec_ne_zero (fermatForm_q11Vec k)

/-- Definitional unfolding of `q11`. -/
theorem q11_def (k : ℕ) (hv : WithLp.toLp 2 ![1, 1, 1] ≠ 0)
    (hf : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k (WithLp.toLp 2 ![1, 1, 1]) = 0) :
    q11 k = mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k (WithLp.toLp 2 ![1, 1, 1]) hv hf := by
  rfl

private lemma q11_eq_mkVec (k : ℕ) : q11 k = mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k
    (vec3 1 1 1) q11Vec_ne_zero (fermatForm_q11Vec k) := rfl

private lemma conj_exp_pi_I_div_three_k (k : ℕ) :
    starRingEnd ℂ (Complex.exp (Real.pi * Complex.I / (3 * (k : ℂ)))) =
      Complex.exp (-(Real.pi * Complex.I / (3 * (k : ℂ)))) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_natCast, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma p12_eq_mkVec (k : ℕ) (hk : 1 ≤ k) :
    ∃ (hv : vec3 (Complex.exp (Real.pi * Complex.I / (3 * (k : ℂ)))) 0 1 ≠ 0)
      (hf : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k
        (vec3 (Complex.exp (Real.pi * Complex.I / (3 * (k : ℂ)))) 0 1) = 0),
      p12 k hk = mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k
        (vec3 (Complex.exp (Real.pi * Complex.I / (3 * (k : ℂ)))) 0 1) hv hf :=
  let ⟨hv, hf, h⟩ := sigma_symm_mkVec (p11Vec_ne_zero k) (fermatForm_p11Vec hk)
  ⟨hv, hf, by rw [p12_def, p11_eq_mkVec, h]; rfl⟩

private lemma p13_eq_mkVec (k : ℕ) (hk : 1 ≤ k) :
    ∃ (hv : vec3 1 (Complex.exp (Real.pi * Complex.I / (3 * (k : ℂ)))) 0 ≠ 0)
      (hf : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k
        (vec3 1 (Complex.exp (Real.pi * Complex.I / (3 * (k : ℂ)))) 0) = 0),
      p13 k hk = mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k
        (vec3 1 (Complex.exp (Real.pi * Complex.I / (3 * (k : ℂ)))) 0) hv hf :=
  let ⟨hv, hf, h⟩ := sigma_mkVec (p11Vec_ne_zero k) (fermatForm_p11Vec hk)
  ⟨hv, hf, by rw [p13_def, p11_eq_mkVec, h]; rfl⟩

/-- The point `p₁₁` is fixed by the anti-holomorphic involution `μ`. -/
theorem mu_p11 (k : ℕ) (hk : 1 ≤ k) : mu k (p11 k hk) = p11 k hk := by
  rw [p11_eq_mkVec k hk]
  rw [mu_apply_mkVec k _ (p11Vec_ne_zero k) (fermatForm_p11Vec hk) _ _]
  · rw [mkVec_eq_mkVec_iff]
    refine ⟨Complex.exp (2 * Real.pi * Complex.I / (3 * (k : ℂ))), Complex.exp_ne_zero _,
      vec3_ext ?_ ?_ ?_⟩
    · simp [vec3_apply_zero]
    · simp [vec3_apply_one]
    · simp only [PiLp.smul_apply, smul_eq_mul, vec3_apply_two, conj_exp_pi_I_div_three_k]
      change Complex.exp (2 * Real.pi * Complex.I / (3 * (k : ℂ))) *
          Complex.exp (Real.pi * Complex.I / (3 * (k : ℂ))) =
        Complex.exp (4 * Real.pi * Complex.I / (3 * (k : ℂ))) *
          Complex.exp (-(Real.pi * Complex.I / (3 * (k : ℂ))))
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
  · intro h
    have h1 := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 1) h
    simp [vec3, Complex.exp_ne_zero] at h1
  · have hk0 : k ≠ 0 := by omega
    have hconj := congrArg (starRingEnd ℂ) (fermatForm_p11Vec hk)
    simp only [fermatForm_apply, vec3_apply_zero, vec3_apply_one, vec3_apply_two, map_add,
      map_mul, map_one, map_pow, map_zero, starRingEnd_cubeRootUnity] at hconj
    rw [fermatForm_apply]
    change 1 * (starRingEnd ℂ (0 : ℂ)) ^ k +
        cubeRootUnity * (Complex.exp (2 * Real.pi * Complex.I / (3 * (k : ℂ))) *
          starRingEnd ℂ (1 : ℂ)) ^ k +
        cubeRootUnity ^ 2 * (Complex.exp (4 * Real.pi * Complex.I / (3 * (k : ℂ))) *
          starRingEnd ℂ (Complex.exp (Real.pi * Complex.I / (3 * (k : ℂ))))) ^ k = 0
    simp only [zero_pow hk0, mul_zero, zero_add] at hconj
    simp only [map_zero, map_one, mul_one, zero_pow hk0, mul_zero, zero_add, mul_pow,
      exp_two_pi_I_div_three_k_pow hk, exp_four_pi_I_div_three_k_pow hk]
    linear_combination hconj

/-- The point `p₁₃ = σ(p₁₁)` is fixed by the anti-holomorphic involution `μ`. -/
theorem mu_p13 (k : ℕ) (hk : 1 ≤ k) : mu k (p13 k hk) = p13 k hk := by
  obtain ⟨hv, hf, hp⟩ := p13_eq_mkVec k hk
  rw [hp, mu_apply_mkVec k _ hv hf _ _]
  · rw [mkVec_eq_mkVec_iff]
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]
    refine vec3_ext ?_ ?_ ?_
    · simp [vec3_apply_zero]
    · simp only [vec3_apply_one, conj_exp_pi_I_div_three_k]
      change Complex.exp (Real.pi * Complex.I / (3 * (k : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I / (3 * (k : ℂ))) *
          Complex.exp (-(Real.pi * Complex.I / (3 * (k : ℂ))))
      rw [← Complex.exp_add]
      congr 1
      ring
    · simp [vec3_apply_two]
  · intro h
    have h0 := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 0) h
    simp [vec3_apply_zero] at h0
  · have hk0 : k ≠ 0 := by omega
    rw [fermatForm_apply]
    change 1 * (starRingEnd ℂ (1 : ℂ)) ^ k +
        cubeRootUnity * (Complex.exp (2 * Real.pi * Complex.I / (3 * (k : ℂ))) *
          starRingEnd ℂ (Complex.exp (Real.pi * Complex.I / (3 * (k : ℂ))))) ^ k +
        cubeRootUnity ^ 2 * (Complex.exp (4 * Real.pi * Complex.I / (3 * (k : ℂ))) *
          starRingEnd ℂ (0 : ℂ)) ^ k = 0
    simp only [map_one, map_zero, conj_exp_pi_I_div_three_k]
    rw [← Complex.exp_add, show 2 * Real.pi * Complex.I / (3 * (k : ℂ)) +
        -(Real.pi * Complex.I / (3 * (k : ℂ))) = Real.pi * Complex.I / (3 * (k : ℂ)) by ring,
      exp_pi_I_div_three_k_pow hk, one_pow, mul_one, mul_zero, zero_pow hk0, mul_zero, add_zero,
      cubeRootUnity_mul_exp_pi_I_div_three, add_neg_cancel]

/-- Action of `μ` on `p₁₂`: `μ(p₁₂) = φ₁⁻¹(p₁₂)`. -/
theorem mu_p12 (k : ℕ) (hk : 1 ≤ k) : mu k (p12 k hk) = (phi1 k).symm (p12 k hk) := by
  obtain ⟨hv, hf, hp⟩ := p12_eq_mkVec k hk
  obtain ⟨hv1, hf1, hphi⟩ := phi1_symm_mkVec k hv hf
  rw [hp, hphi, mu_apply_mkVec k _ hv hf _ _]
  · rw [mkVec_eq_mkVec_iff]
    refine ⟨Complex.exp (4 * Real.pi * Complex.I / (3 * (k : ℂ))), Complex.exp_ne_zero _,
      vec3_ext ?_ ?_ ?_⟩
    · simp only [PiLp.smul_apply, smul_eq_mul, vec3_apply_zero, conj_exp_pi_I_div_three_k]
      change Complex.exp (4 * Real.pi * Complex.I / (3 * (k : ℂ))) *
          (Complex.exp (-(2 * Real.pi * Complex.I / (k : ℂ))) *
            Complex.exp (Real.pi * Complex.I / (3 * (k : ℂ)))) =
        Complex.exp (-(Real.pi * Complex.I / (3 * (k : ℂ))))
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    · simp [vec3_apply_one]
    · simp [vec3_apply_two]
  · intro h
    have h2 := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 2) h
    simp [vec3_apply_two, Complex.exp_ne_zero] at h2
  · have hk0 : k ≠ 0 := by omega
    rw [fermatForm_apply]
    change 1 * (starRingEnd ℂ (Complex.exp (Real.pi * Complex.I / (3 * (k : ℂ))))) ^ k +
        cubeRootUnity * (Complex.exp (2 * Real.pi * Complex.I / (3 * (k : ℂ))) *
          starRingEnd ℂ (0 : ℂ)) ^ k +
        cubeRootUnity ^ 2 * (Complex.exp (4 * Real.pi * Complex.I / (3 * (k : ℂ))) *
          starRingEnd ℂ (1 : ℂ)) ^ k = 0
    simp only [map_zero, map_one, conj_exp_pi_I_div_three_k]
    rw [mul_zero, zero_pow hk0, mul_zero, add_zero, mul_one, exp_four_pi_I_div_three_k_pow hk]
    have hexp : Complex.exp (-(Real.pi * Complex.I / (3 * (k : ℂ)))) ^ k =
        Complex.exp (-(Real.pi * Complex.I / 3)) := by
      rw [← Complex.exp_nat_mul]
      have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk0
      congr 1
      field_simp [hkC]
    rw [hexp, one_mul]
    have hprod : cubeRootUnity ^ 2 * cubeRootUnity ^ 2 = cubeRootUnity := by
      linear_combination cubeRootUnity * cubeRootUnity_pow_three
    have hneg : Complex.exp (-(Real.pi * Complex.I / 3)) = -cubeRootUnity := by
      calc Complex.exp (-(Real.pi * Complex.I / 3))
          = Complex.exp (2 * Real.pi * Complex.I / 3 - Real.pi * Complex.I) := by
            congr 1; ring
        _ = cubeRootUnity / Complex.exp (Real.pi * Complex.I) := by
            rw [Complex.exp_sub, cubeRootUnity_def]
        _ = -cubeRootUnity := by rw [Complex.exp_pi_mul_I]; ring
    rw [hprod, hneg, neg_add_cancel]

/-- Consequently, `p₁₂` is fixed by the anti-holomorphic involution `φ₁ ∘ μ`. -/
theorem phi1_mu_p12 (k : ℕ) (hk : 1 ≤ k) : phi1 k (mu k (p12 k hk)) = p12 k hk := by
  rw [mu_p12 k hk, (phi1 k).apply_symm_apply]

/-- The point `p₁₁` is fixed by `κ`. -/
theorem kappa_p11 (k : ℕ) (hk : 1 ≤ k) : kappa k (p11 k hk) = p11 k hk := by
  rw [p11_eq_mkVec k hk]
  rw [kappa_apply_mkVec k _ (p11Vec_ne_zero k) (fermatForm_p11Vec hk) _ _]
  · rw [mkVec_eq_mkVec_iff]
    refine ⟨Complex.exp (-(Real.pi * Complex.I / (3 * (k : ℂ)))), Complex.exp_ne_zero _, ?_⟩
    ext i
    fin_cases i
    · simp [vec3]
    · simp [vec3, conj_exp_pi_I_div_three_k]
    · change Complex.exp (-(Real.pi * Complex.I / (3 * (k : ℂ)))) *
          Complex.exp (Real.pi * Complex.I / (3 * (k : ℂ))) = starRingEnd ℂ (1 : ℂ)
      rw [map_one, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  · intro h
    have h2 := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 2) h
    simp [vec3] at h2
  · have hconj := congrArg (starRingEnd ℂ) (fermatForm_p11Vec hk)
    simp only [fermatForm_apply, vec3_apply_zero, vec3_apply_one, vec3_apply_two, map_add,
      map_mul, map_one, map_pow, map_zero, starRingEnd_cubeRootUnity] at hconj
    rw [fermatForm_apply]
    change 1 * (starRingEnd ℂ (0 : ℂ)) ^ k +
        cubeRootUnity * (starRingEnd ℂ (Complex.exp (Real.pi * Complex.I / (3 * (k : ℂ))))) ^ k +
        cubeRootUnity ^ 2 * (starRingEnd ℂ (1 : ℂ)) ^ k = 0
    simp only [map_zero, map_one]
    linear_combination hconj - cubeRootUnity *
      (starRingEnd ℂ (Complex.exp (Real.pi * Complex.I / (3 * (k : ℂ))))) ^ k *
      cubeRootUnity_pow_three

/-- The anti-holomorphic involution `κ` sends `p₁₂` to `p₁₃`. -/
theorem kappa_p12 (k : ℕ) (hk : 1 ≤ k) : kappa k (p12 k hk) = p13 k hk := by
  obtain ⟨hv2, hf2, hp2⟩ := p12_eq_mkVec k hk
  obtain ⟨hv3, hf3, hp3⟩ := p13_eq_mkVec k hk
  rw [hp2, hp3, kappa_apply_mkVec k _ hv2 hf2 _ _]
  · rw [mkVec_eq_mkVec_iff]
    refine ⟨Complex.exp (-(Real.pi * Complex.I / (3 * (k : ℂ)))), Complex.exp_ne_zero _, ?_⟩
    ext i
    fin_cases i
    · simp [vec3, conj_exp_pi_I_div_three_k]
    · change Complex.exp (-(Real.pi * Complex.I / (3 * (k : ℂ)))) *
          Complex.exp (Real.pi * Complex.I / (3 * (k : ℂ))) = starRingEnd ℂ (1 : ℂ)
      rw [map_one, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    · simp [vec3]
  · intro h
    have h1 := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 1) h
    simp [vec3] at h1
  · have hk0 : k ≠ 0 := by omega
    rw [fermatForm_apply]
    change 1 * (starRingEnd ℂ (Complex.exp (Real.pi * Complex.I / (3 * (k : ℂ))))) ^ k +
        cubeRootUnity * (starRingEnd ℂ (1 : ℂ)) ^ k +
        cubeRootUnity ^ 2 * (starRingEnd ℂ (0 : ℂ)) ^ k = 0
    simp only [map_one, map_zero, conj_exp_pi_I_div_three_k]
    have hexp : Complex.exp (-(Real.pi * Complex.I / (3 * (k : ℂ)))) ^ k =
        Complex.exp (-(Real.pi * Complex.I / 3)) := by
      rw [← Complex.exp_nat_mul]
      have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk0
      congr 1
      field_simp [hkC]
    rw [hexp, zero_pow hk0, mul_zero, add_zero, one_pow, mul_one, one_mul]
    have hneg : Complex.exp (-(Real.pi * Complex.I / 3)) = -cubeRootUnity := by
      calc Complex.exp (-(Real.pi * Complex.I / 3))
          = Complex.exp (2 * Real.pi * Complex.I / 3 - Real.pi * Complex.I) := by
            congr 1; ring
        _ = cubeRootUnity / Complex.exp (Real.pi * Complex.I) := by
            rw [Complex.exp_sub, cubeRootUnity_def]
        _ = -cubeRootUnity := by rw [Complex.exp_pi_mul_I]; ring
    rw [hneg, neg_add_cancel]

/-- The anti-holomorphic involution `κ` sends `p₁₃` to `p₁₂`. -/
theorem kappa_p13 (k : ℕ) (hk : 1 ≤ k) : kappa k (p13 k hk) = p12 k hk := by
  rw [← kappa_p12 k hk, kappa_involutive k]

/-- The holomorphic involution `δ` swaps `p₁₁` and `p₁₃`. -/
theorem delta_p11 (k : ℕ) (hk : 1 ≤ k) : delta k (p11 k hk) = p13 k hk := by
  obtain ⟨hv3, hf3, hp3⟩ := p13_eq_mkVec k hk
  rw [p11_eq_mkVec k hk, hp3]
  rw [delta_apply_mkVec k _ (p11Vec_ne_zero k) (fermatForm_p11Vec hk) _ _]
  · rw [mkVec_eq_mkVec_iff]
    refine ⟨Complex.exp (-(Real.pi * Complex.I / (3 * (k : ℂ)))), Complex.exp_ne_zero _, ?_⟩
    ext i
    fin_cases i
    · change Complex.exp (-(Real.pi * Complex.I / (3 * (k : ℂ)))) * (1 : ℂ) =
        Complex.exp (-(2 * Real.pi * Complex.I / (3 * (k : ℂ)))) *
          Complex.exp (Real.pi * Complex.I / (3 * (k : ℂ)))
      rw [mul_one, ← Complex.exp_add]
      congr 1
      ring
    · change Complex.exp (-(Real.pi * Complex.I / (3 * (k : ℂ)))) *
          Complex.exp (Real.pi * Complex.I / (3 * (k : ℂ))) = (1 : ℂ)
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    · simp [vec3]
  · intro h
    have h1 := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 1) h
    simp [vec3] at h1
  · have hk0 : k ≠ 0 := by omega
    rw [fermatForm_apply]
    change 1 * (Complex.exp (-(2 * Real.pi * Complex.I / (3 * (k : ℂ)))) *
          Complex.exp (Real.pi * Complex.I / (3 * (k : ℂ)))) ^ k +
        cubeRootUnity * (1 : ℂ) ^ k +
        cubeRootUnity ^ 2 *
          (Complex.exp (2 * Real.pi * Complex.I / (3 * (k : ℂ))) * (0 : ℂ)) ^ k = 0
    rw [mul_zero, zero_pow hk0, mul_zero, add_zero, one_pow, mul_one, mul_pow,
      exp_neg_two_pi_I_div_three_k_pow hk, exp_pi_I_div_three_k_pow hk,
      cubeRootUnity_sq_mul_exp_pi_I_div_three]
    ring

/-- The point `q₁₁ = [1 : 1 : 1]` is fixed by `κ`. -/
theorem kappa_q11 (k : ℕ) : kappa k (q11 k) = q11 k := by
  rw [q11_eq_mkVec k]
  rw [kappa_apply_mkVec k _ q11Vec_ne_zero (fermatForm_q11Vec k) _ _]
  · rw [mkVec_eq_mkVec_iff]
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]
    ext i
    fin_cases i <;> simp [vec3]
  · intro h
    have h0 := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 0) h
    simp [vec3_apply_zero] at h0
  · simp [fermatForm_apply, vec3, one_add_cubeRootUnity_add_sq]

/-- The point `q₁₁ = [1 : 1 : 1]` is fixed by `σ`. -/
theorem sigma_q11 (k : ℕ) : sigma k (q11 k) = q11 k := by
  rw [q11_eq_mkVec k]
  exact sigma_apply_mkVec k _ q11Vec_ne_zero (fermatForm_q11Vec k) q11Vec_ne_zero
    (fermatForm_q11Vec k)

private lemma exp_two_pi_I_mul_div_ne_one {k m : ℕ} (hm0 : 0 < m) (hmk : m < k) :
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)) ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1 : ((m : ℂ) / (k : ℂ)) * (2 * Real.pi * Complex.I) =
      (n : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [← hn]
    ring
  have h2 : (m : ℂ) / (k : ℂ) = (n : ℂ) := mul_right_cancel₀ hpi h1
  have h3 : (m : ℂ) = (n : ℂ) * (k : ℂ) := by
    calc (m : ℂ) = (m : ℂ) / (k : ℂ) * (k : ℂ) := (div_mul_cancel₀ _ hkC).symm
      _ = (n : ℂ) * (k : ℂ) := by rw [h2]
  have h4 : (m : ℤ) = n * (k : ℤ) := by exact_mod_cast h3
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm0
  have hmkZ : (m : ℤ) < (k : ℤ) := by exact_mod_cast hmk
  rcases le_or_gt n 0 with hn0 | hn1
  · nlinarith
  · nlinarith

/-- For every `k ≥ 1`, `phi1 k` has exact order `k`. -/
theorem orderOf_phi1 {k : ℕ} (hk : 1 ≤ k) : orderOf (phi1 k).toEquiv = k := by
  rw [orderOf_eq_iff (by omega : 0 < k)]
  refine ⟨?_, fun m hmk hm0 hpow ↦ ?_⟩
  · refine Equiv.Perm.ext fun p ↦ ?_
    rw [Equiv.Perm.coe_pow]
    exact phi1_iterate_eq_self k p
  · have hq : (phi1 k)^[m] (q11 k) = q11 k := by
      have h := Equiv.congr_fun hpow (q11 k)
      simpa [Equiv.Perm.coe_pow] using h
    rw [q11_eq_mkVec k] at hq
    let v₀ := vec3 1 1 1
    have hv' : vec3 (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)) * v₀ 0)
        (v₀ 1) (v₀ 2) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 1) h0
      simp [v₀, vec3_apply_one] at h1
    have hf' : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k
        (vec3 (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)) * v₀ 0)
          (v₀ 1) (v₀ 2)) = 0 := by
      simp only [fermatForm_apply, v₀, vec3_apply_zero, vec3_apply_one, vec3_apply_two, mul_one,
        one_pow]
      have hexp : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)) ^ k = 1 := by
        have h : 2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ) =
            (m : ℕ) * (2 * Real.pi * Complex.I / (k : ℂ)) := by ring
        rw [h, Complex.exp_nat_mul, pow_right_comm, exp_two_pi_I_div_pow, one_pow]
      rw [hexp, mul_one, one_add_cubeRootUnity_add_sq]
    rw [phi1_iterate_mkVec k v₀ q11Vec_ne_zero (fermatForm_q11Vec k) m hv' hf',
      mkVec_eq_mkVec_iff] at hq
    obtain ⟨t, _, ht⟩ := hq
    have ht1 : t = 1 := by
      have h1 := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 1) ht
      simp only [PiLp.smul_apply, smul_eq_mul, mul_one, v₀, vec3_apply_one] at h1
      exact h1
    have ht0 := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 0) ht
    simp only [PiLp.smul_apply, smul_eq_mul, ht1, mul_one, v₀, vec3_apply_zero] at ht0
    exact exp_two_pi_I_mul_div_ne_one hm0 hmk ht0.symm

/-- For every `k ≥ 1`, `phi2 k` has exact order `k`. -/
theorem orderOf_phi2 {k : ℕ} (hk : 1 ≤ k) : orderOf (phi2 k).toEquiv = k := by
  rw [orderOf_eq_iff (by omega : 0 < k)]
  refine ⟨?_, fun m hmk hm0 hpow ↦ ?_⟩
  · refine Equiv.Perm.ext fun p ↦ ?_
    rw [Equiv.Perm.coe_pow]
    exact phi2_iterate_eq_self k p
  · have hq : (phi2 k)^[m] (q11 k) = q11 k := by
      have h := Equiv.congr_fun hpow (q11 k)
      simpa [Equiv.Perm.coe_pow] using h
    rw [q11_eq_mkVec k] at hq
    let v₀ := vec3 1 1 1
    have hv' : vec3 (v₀ 0)
        (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)) * v₀ 1) (v₀ 2) ≠ 0 := by
      intro h0
      have h0' := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 0) h0
      simp [v₀, vec3_apply_zero] at h0'
    have hf' : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k
        (vec3 (v₀ 0) (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)) * v₀ 1)
          (v₀ 2)) = 0 := by
      simp only [fermatForm_apply, v₀, vec3_apply_zero, vec3_apply_one, vec3_apply_two, mul_one,
        one_pow]
      have hexp : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)) ^ k = 1 := by
        have h : 2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ) =
            (m : ℕ) * (2 * Real.pi * Complex.I / (k : ℂ)) := by ring
        rw [h, Complex.exp_nat_mul, pow_right_comm, exp_two_pi_I_div_pow, one_pow]
      rw [hexp, mul_one, one_add_cubeRootUnity_add_sq]
    rw [phi2_iterate_mkVec k v₀ q11Vec_ne_zero (fermatForm_q11Vec k) m hv' hf',
      mkVec_eq_mkVec_iff] at hq
    obtain ⟨t, _, ht⟩ := hq
    have ht0 : t = 1 := by
      have h0 := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 0) ht
      simp only [PiLp.smul_apply, smul_eq_mul, mul_one, v₀, vec3_apply_zero] at h0
      exact h0
    have ht1 := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 1) ht
    simp only [PiLp.smul_apply, smul_eq_mul, ht0, mul_one, v₀, vec3_apply_one] at ht1
    exact exp_two_pi_I_mul_div_ne_one hm0 hmk ht1.symm

/-- For every `k ≥ 1`, `sigma k` has exact order `3`. -/
theorem orderOf_sigma {k : ℕ} (hk : 1 ≤ k) : orderOf (sigma k).toEquiv = 3 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 3)]
  refine ⟨?_, fun m hm3 hm0 hpow ↦ ?_⟩
  · refine Equiv.Perm.ext fun p ↦ ?_
    rw [Equiv.Perm.coe_pow]
    exact sigma_iterate_three k p
  · have hp : (sigma k)^[m] (p11 k hk) = p11 k hk := by
      have h := Equiv.congr_fun hpow (p11 k hk)
      simpa [Equiv.Perm.coe_pow] using h
    interval_cases m
    · change p13 k hk = p11 k hk at hp
      obtain ⟨hv3, hf3, hp3⟩ := p13_eq_mkVec k hk
      rw [hp3, p11_eq_mkVec k hk, mkVec_eq_mkVec_iff] at hp
      obtain ⟨t, _, ht⟩ := hp
      have h0 := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 0) ht
      simp [vec3_apply_zero] at h0
    · have h2 : (sigma k)^[2] (p11 k hk) = p12 k hk := by
        rw [p12_def]
        apply (sigma k).injective
        rw [(sigma k).apply_symm_apply]
        exact sigma_iterate_three k (p11 k hk)
      obtain ⟨hv2, hf2, hp2⟩ := p12_eq_mkVec k hk
      rw [h2, hp2, p11_eq_mkVec k hk, mkVec_eq_mkVec_iff] at hp
      obtain ⟨t, _, ht⟩ := hp
      have h0 := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 0) ht
      simp only [PiLp.smul_apply, smul_eq_mul, vec3_apply_zero, mul_zero] at h0
      exact Complex.exp_ne_zero _ h0.symm

/-! ### 4. Quotient Maps to the Riemann Sphere and the Thrice-Punctured Sphere -/

/-- The thrice-punctured Riemann sphere `ℂ̂ \ {∞, 0, 1}` as a subset of `OnePoint ℂ`. -/
def thricePuncturedSphere : Set (OnePoint ℂ) :=
  ({∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ))ᶜ

/-- Definitional unfolding of `thricePuncturedSphere`. -/
theorem thricePuncturedSphere_def :
    thricePuncturedSphere =
      ({∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ))ᶜ := by rfl

/-- Membership characterization for `thricePuncturedSphere`. -/
@[simp, grind =]
theorem mem_thricePuncturedSphere_iff {w : OnePoint ℂ} :
    w ∈ thricePuncturedSphere ↔
      w ≠ ∞ ∧ w ≠ ((0 : ℂ) : OnePoint ℂ) ∧ w ≠ ((1 : ℂ) : OnePoint ℂ) := by
  rw [thricePuncturedSphere_def]
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]

/-- Identification of `thricePuncturedSphere` with the complement of
`TauCeti.ThricePuncturedSphere.marked`. -/
theorem thricePuncturedSphere_eq_compl_marked :
    thricePuncturedSphere = TauCeti.ThricePuncturedSphere.markedᶜ := by
  ext w
  rw [mem_thricePuncturedSphere_iff, mem_compl_iff, TauCeti.ThricePuncturedSphere.mem_marked]
  tauto

/-- `thricePuncturedSphere` is open in `OnePoint ℂ`. -/
theorem isOpen_thricePuncturedSphere : IsOpen thricePuncturedSphere := by
  rw [thricePuncturedSphere_eq_compl_marked]
  exact TauCeti.ThricePuncturedSphere.finite_marked.isClosed.isOpen_compl

private lemma continuous_ratio_toOnePoint {X : Type*} [TopologicalSpace X]
    {f g : X → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ x, g x = 0 → f x ≠ 0) :
    Continuous (fun x ↦ if g x = 0 then (∞ : OnePoint ℂ) else ((f x / g x : ℂ) : OnePoint ℂ)) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hgx : g x = 0
  · have hfx : f x ≠ 0 := hfg x hgx
    have hfx_pos : 0 < ‖f x‖ := norm_pos_iff.2 hfx
    simp only [ContinuousAt, hgx, ↓reduceIte, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro s ⟨_, hs_compact⟩
    obtain ⟨R, hR⟩ := hs_compact.isBounded.subset_closedBall (0 : ℂ)
    let M : ℝ := max R 0 + 1
    have hM_pos : 0 < M := by positivity
    have h1 : ∀ᶠ y in 𝓝 x, ‖f x‖ / 2 < ‖f y‖ :=
      (continuous_norm.comp hf).continuousAt.eventually
        (isOpen_Ioi.mem_nhds (by linarith : ‖f x‖ / 2 < ‖f x‖))
    have h2 : ∀ᶠ y in 𝓝 x, ‖g y‖ < (‖f x‖ / 2) / M := by
      have hpos : 0 < (‖f x‖ / 2) / M := div_pos (by linarith) hM_pos
      have hmem : Metric.ball (0 : ℂ) ((‖f x‖ / 2) / M) ∈ 𝓝 (g x) := by
        rw [hgx]
        exact Metric.ball_mem_nhds 0 hpos
      filter_upwards [hg.continuousAt.preimage_mem_nhds hmem] with y hy
      simpa [Metric.mem_ball, dist_zero_right] using hy
    filter_upwards [h1, h2] with y hy1 hy2
    by_cases hgy : g y = 0
    · simp only [hgy, ↓reduceIte]
      exact Or.inr rfl
    · simp only [hgy, ↓reduceIte]
      refine Or.inl ⟨f y / g y, ?_, rfl⟩
      intro hmem
      have hle : ‖f y / g y‖ ≤ R := by
        have h := hR hmem
        simpa [Metric.mem_closedBall, dist_zero_right] using h
      have hgy_pos : 0 < ‖g y‖ := norm_pos_iff.2 hgy
      have hgt : M < ‖f y / g y‖ := by
        rw [norm_div, lt_div_iff₀ hgy_pos]
        have h2' : M * ‖g y‖ < ‖f x‖ / 2 := by
          have := mul_lt_mul_of_pos_left hy2 hM_pos
          rwa [mul_div_cancel₀ _ hM_pos.ne'] at this
        linarith
      have hRM : R < M := by
        have : R ≤ max R 0 := le_max_left R 0
        linarith
      linarith
  · have hopen : ∀ᶠ y in 𝓝 x, g y ≠ 0 :=
      hg.continuousAt.eventually (isOpen_ne.mem_nhds hgx)
    have hcont : ContinuousAt (fun y ↦ ((f y / g y : ℂ) : OnePoint ℂ)) x :=
      OnePoint.continuous_coe.continuousAt.comp (hf.continuousAt.div hg.continuousAt hgx)
    refine hcont.congr ?_
    filter_upwards [hopen] with y hy
    simp only [hy, ↓reduceIte]

private def projToCurve (k : ℕ) :
    { z : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1 //
        fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k z.1 = 0 } →
      twistedFermatCurve k :=
  fun z ↦ mk 1 cubeRootUnity (cubeRootUnity ^ 2) k z.1 z.2

private lemma isOpenQuotientMap_projToCurve (k : ℕ) :
    IsOpenQuotientMap (projToCurve k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    obtain ⟨z, hz, rfl⟩ := mk_surjective 1 cubeRootUnity (cubeRootUnity ^ 2) k p
    exact ⟨⟨z, hz⟩, rfl⟩
  · have hfn : (Subtype.val ∘ projToCurve k :
        { z : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1 //
          fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k z.1 = 0 } →
        ComplexProjectiveSpace 2) = ComplexProjectiveSpace.mk 2 ∘ Subtype.val :=
      funext fun z ↦ val_mk 1 cubeRootUnity (cubeRootUnity ^ 2) k z.1 z.2
    rw [continuous_induced_rng, hfn]
    exact (ComplexProjectiveSpace.continuous_mk 2).comp continuous_subtype_val
  · intro U hU
    rw [isOpen_induced_iff] at hU
    obtain ⟨V, hV_open, rfl⟩ := hU
    have hEq : projToCurve k '' (Subtype.val ⁻¹' V) =
        Subtype.val ⁻¹' (ComplexProjectiveSpace.mk 2 '' V) := by
      ext p
      constructor
      · rintro ⟨⟨z, hz⟩, hzV, rfl⟩
        exact ⟨z, hzV, (val_mk 1 cubeRootUnity (cubeRootUnity ^ 2) k z hz).symm⟩
      · rintro ⟨z, hzV, hzp⟩
        have hz : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k z.1 = 0 :=
          (mk_mem_fermatCurveSet_iff 1 cubeRootUnity (cubeRootUnity ^ 2) k z).1 (hzp ▸ p.2)
        exact ⟨⟨z, hz⟩, hzV,
          Subtype.ext ((val_mk 1 cubeRootUnity (cubeRootUnity ^ 2) k z hz).trans hzp)⟩
    rw [hEq]
    exact ((ComplexProjectiveSpace.isOpenQuotientMap_mk 2).isOpenMap V hV_open).preimage
      continuous_subtype_val

private def abelianQuotientFun (k : ℕ) (v : EuclideanSpace ℂ (Fin 3)) : OnePoint ℂ :=
  if v 0 = 0 then ∞ else ((-cubeRootUnity * (v 1) ^ k / (v 0) ^ k : ℂ) : OnePoint ℂ)

private lemma abelianQuotientFun_smul (k : ℕ) (t : ℂ) (ht : t ≠ 0)
    (v : EuclideanSpace ℂ (Fin 3)) :
    abelianQuotientFun k (t • v) = abelianQuotientFun k v := by
  unfold abelianQuotientFun
  simp only [PiLp.smul_apply, smul_eq_mul, mul_eq_zero, ht, false_or]
  split_ifs with h0
  · rfl
  · congr 1
    rw [mul_pow, mul_pow]
    have htk : t ^ k ≠ 0 := pow_ne_zero k ht
    field_simp [htk, pow_ne_zero k h0]

/-- The `k²`-fold abelian quotient map `[x : y : z] ↦ -ζ (y/x)^k` from `twistedFermatCurve k` to
the Riemann sphere `OnePoint ℂ`. -/
def abelianQuotientMap (k : ℕ) : twistedFermatCurve k → OnePoint ℂ :=
  fun p ↦ ComplexProjectiveSpace.lift 2 (fun z ↦ abelianQuotientFun k z.1)
    (fun t z ↦ abelianQuotientFun_smul k t.1 (by
      intro h0
      have h1 : ‖(t : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 t.2
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1) z.1) p.1

/-- Evaluation of `abelianQuotientMap k` on homogeneous coordinates `[x : y : z]`. -/
@[simp]
theorem abelianQuotientMap_mkVec (k : ℕ) (v : EuclideanSpace ℂ (Fin 3)) (hv : v ≠ 0)
    (hf : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k v = 0) :
    abelianQuotientMap k (mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k v hv hf) =
      if v 0 = 0 then ∞ else ((-cubeRootUnity * (v 1) ^ k / (v 0) ^ k : ℂ) : OnePoint ℂ) := by
  unfold abelianQuotientMap
  rw [val_mkVec, ComplexProjectiveSpace.lift_mk]
  exact abelianQuotientFun_smul k ((‖v‖⁻¹ : ℝ) : ℂ)
    (Complex.ofReal_ne_zero.2 (inv_ne_zero (norm_ne_zero_iff.2 hv))) v

/-- For every `k ≥ 1`, `abelianQuotientMap k` is continuous. -/
theorem continuous_abelianQuotientMap {k : ℕ} (hk : 1 ≤ k) :
    Continuous (abelianQuotientMap k) := by
  have hk0 : k ≠ 0 := by omega
  rw [(isOpenQuotientMap_projToCurve k).isQuotientMap.continuous_iff]
  have hcomp : abelianQuotientMap k ∘ projToCurve k =
      fun z ↦ if (z.1.1 0) ^ k = 0 then (∞ : OnePoint ℂ)
        else ((-cubeRootUnity * (z.1.1 1) ^ k / (z.1.1 0) ^ k : ℂ) : OnePoint ℂ) := by
    ext z
    simp only [Function.comp_apply, abelianQuotientMap, projToCurve, val_mk,
      ComplexProjectiveSpace.lift_mk]
    unfold abelianQuotientFun
    simp [pow_eq_zero_iff hk0]
  rw [hcomp]
  have hp : ∀ i : Fin 3, Continuous
      (fun z : { z : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1 //
          fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k z.1 = 0 } ↦ z.1.1 i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)
  refine continuous_ratio_toOnePoint (by fun_prop) (by fun_prop) ?_
  intro z hz0 hnum
  have h0 : z.1.1 0 = 0 := eq_zero_of_pow_eq_zero hz0
  have h1k : (z.1.1 1) ^ k = 0 := by
    rcases mul_eq_zero.1 hnum with hneg | h1
    · exact absurd (neg_eq_zero.1 hneg) cubeRootUnity_ne_zero
    · exact h1
  have h1 : z.1.1 1 = 0 := eq_zero_of_pow_eq_zero h1k
  have hz2 := z.2
  simp only [fermatForm_apply, h0, h1, zero_pow hk0, mul_zero, add_zero, zero_add] at hz2
  have h2k : (z.1.1 2) ^ k = 0 :=
    (mul_eq_zero.1 hz2).resolve_left (pow_ne_zero 2 cubeRootUnity_ne_zero)
  have h2 : z.1.1 2 = 0 := eq_zero_of_pow_eq_zero h2k
  have hvec : z.1.1 = 0 := vec3_ext h0 h1 h2
  have hnorm : ‖z.1.1‖ = 1 := mem_sphere_zero_iff_norm.1 z.1.2
  rw [hvec, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- `abelianQuotientMap k` is invariant under `phi1 k`. -/
theorem abelianQuotientMap_phi1 (k : ℕ) (p : twistedFermatCurve k) :
    abelianQuotientMap k (phi1 k p) = abelianQuotientMap k p := by
  obtain ⟨v, hv, hf, rfl⟩ := mkVec_surjective 1 cubeRootUnity (cubeRootUnity ^ 2) k p
  obtain ⟨hv1, hf1, h1⟩ := phi1_mkVec k hv hf
  rw [h1, abelianQuotientMap_mkVec, abelianQuotientMap_mkVec]
  simp [vec3_apply_zero, vec3_apply_one, Complex.exp_ne_zero, mul_pow, exp_two_pi_I_div_pow]

/-- `abelianQuotientMap k` is invariant under `phi2 k`. -/
theorem abelianQuotientMap_phi2 (k : ℕ) (p : twistedFermatCurve k) :
    abelianQuotientMap k (phi2 k p) = abelianQuotientMap k p := by
  obtain ⟨v, hv, hf, rfl⟩ := mkVec_surjective 1 cubeRootUnity (cubeRootUnity ^ 2) k p
  obtain ⟨hv1, hf1, h1⟩ := phi2_mkVec k hv hf
  rw [h1, abelianQuotientMap_mkVec, abelianQuotientMap_mkVec]
  simp [vec3_apply_zero, vec3_apply_one, mul_pow, exp_two_pi_I_div_pow]

private def fullQuotientFun (k : ℕ) (v : EuclideanSpace ℂ (Fin 3)) : OnePoint ℂ :=
  if v 0 * v 1 * v 2 = 0 then ∞
  else ((((v 0) ^ k + (v 1) ^ k + (v 2) ^ k) ^ 3 /
    (27 * (v 0) ^ k * (v 1) ^ k * (v 2) ^ k) : ℂ) : OnePoint ℂ)

private lemma fullQuotientFun_smul (k : ℕ) (t : ℂ) (ht : t ≠ 0)
    (v : EuclideanSpace ℂ (Fin 3)) :
    fullQuotientFun k (t • v) = fullQuotientFun k v := by
  unfold fullQuotientFun
  have hcond : (t * v 0) * (t * v 1) * (t * v 2) = 0 ↔ v 0 * v 1 * v 2 = 0 := by
    have h : (t * v 0) * (t * v 1) * (t * v 2) = t ^ 3 * (v 0 * v 1 * v 2) := by ring
    rw [h, mul_eq_zero, or_iff_right (pow_ne_zero 3 ht)]
  simp only [PiLp.smul_apply, smul_eq_mul, hcond]
  split_ifs with h0
  · rfl
  · congr 1
    rw [mul_pow, mul_pow, mul_pow]
    have hnum : (t ^ k * v 0 ^ k + t ^ k * v 1 ^ k + t ^ k * v 2 ^ k) ^ 3 =
        (t ^ k) ^ 3 * (v 0 ^ k + v 1 ^ k + v 2 ^ k) ^ 3 := by ring
    have hden : 27 * (t ^ k * v 0 ^ k) * (t ^ k * v 1 ^ k) * (t ^ k * v 2 ^ k) =
        (t ^ k) ^ 3 * (27 * v 0 ^ k * v 1 ^ k * v 2 ^ k) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 3 (pow_ne_zero k ht))]

/-- The `3k²`-fold full quotient map `[x : y : z] ↦ (x^k + y^k + z^k)³ / (27 x^k y^k z^k)` from
`twistedFermatCurve k` to the Riemann sphere `OnePoint ℂ`. -/
def fullQuotientMap (k : ℕ) : twistedFermatCurve k → OnePoint ℂ :=
  fun p ↦ ComplexProjectiveSpace.lift 2 (fun z ↦ fullQuotientFun k z.1)
    (fun t z ↦ fullQuotientFun_smul k t.1 (by
      intro h0
      have h1 : ‖(t : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 t.2
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1) z.1) p.1

/-- Evaluation of `fullQuotientMap k` on homogeneous coordinates `[x : y : z]`. -/
@[simp]
theorem fullQuotientMap_mkVec (k : ℕ) (v : EuclideanSpace ℂ (Fin 3)) (hv : v ≠ 0)
    (hf : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k v = 0) :
    fullQuotientMap k (mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k v hv hf) =
      if v 0 * v 1 * v 2 = 0 then ∞
      else ((((v 0) ^ k + (v 1) ^ k + (v 2) ^ k) ^ 3 /
        (27 * (v 0) ^ k * (v 1) ^ k * (v 2) ^ k) : ℂ) : OnePoint ℂ) := by
  unfold fullQuotientMap
  rw [val_mkVec, ComplexProjectiveSpace.lift_mk]
  exact fullQuotientFun_smul k ((‖v‖⁻¹ : ℝ) : ℂ)
    (Complex.ofReal_ne_zero.2 (inv_ne_zero (norm_ne_zero_iff.2 hv))) v

/-- For every `k ≥ 1`, `fullQuotientMap k` is continuous. -/
theorem continuous_fullQuotientMap {k : ℕ} (hk : 1 ≤ k) :
    Continuous (fullQuotientMap k) := by
  have hk0 : k ≠ 0 := by omega
  rw [(isOpenQuotientMap_projToCurve k).isQuotientMap.continuous_iff]
  have hcomp : fullQuotientMap k ∘ projToCurve k =
      fun z ↦ if 27 * (z.1.1 0) ^ k * (z.1.1 1) ^ k * (z.1.1 2) ^ k = 0 then (∞ : OnePoint ℂ)
        else ((((z.1.1 0) ^ k + (z.1.1 1) ^ k + (z.1.1 2) ^ k) ^ 3 /
          (27 * (z.1.1 0) ^ k * (z.1.1 1) ^ k * (z.1.1 2) ^ k) : ℂ) : OnePoint ℂ) := by
    ext z
    simp only [Function.comp_apply, fullQuotientMap, projToCurve, val_mk,
      ComplexProjectiveSpace.lift_mk]
    unfold fullQuotientFun
    have hiff : 27 * (z.1.1 0) ^ k * (z.1.1 1) ^ k * (z.1.1 2) ^ k = 0 ↔
        z.1.1 0 * z.1.1 1 * z.1.1 2 = 0 := by
      have hmul : 27 * (z.1.1 0) ^ k * (z.1.1 1) ^ k * (z.1.1 2) ^ k =
          27 * (z.1.1 0 * z.1.1 1 * z.1.1 2) ^ k := by
        rw [mul_pow, mul_pow]
        ring
      rw [hmul, mul_eq_zero, or_iff_right (by norm_num : (27 : ℂ) ≠ 0), pow_eq_zero_iff hk0]
    simp [hiff]
  rw [hcomp]
  have hp : ∀ i : Fin 3, Continuous
      (fun z : { z : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1 //
          fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k z.1 = 0 } ↦ z.1.1 i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)
  refine continuous_ratio_toOnePoint (by fun_prop) (by fun_prop) ?_
  intro z hden hnum
  have hsum : (z.1.1 0) ^ k + (z.1.1 1) ^ k + (z.1.1 2) ^ k = 0 := eq_zero_of_pow_eq_zero hnum
  have hcurv : (z.1.1 0) ^ k + cubeRootUnity * (z.1.1 1) ^ k +
      cubeRootUnity ^ 2 * (z.1.1 2) ^ k = 0 := by
    simpa [fermatForm_apply] using z.2
  have hprod : (z.1.1 0) ^ k * (z.1.1 1) ^ k * (z.1.1 2) ^ k = 0 := by
    have h : 27 * ((z.1.1 0) ^ k * (z.1.1 1) ^ k * (z.1.1 2) ^ k) = 0 := by
      linear_combination hden
    exact (mul_eq_zero.1 h).resolve_left (by norm_num)
  have hζ_ne1 : 1 - cubeRootUnity ≠ 0 := sub_ne_zero.2 cubeRootUnity_ne_one.symm
  have hζ_ne2 : 1 - cubeRootUnity ^ 2 ≠ 0 := by
    intro h
    have hsq : cubeRootUnity ^ 2 = 1 := (sub_eq_zero.1 h).symm
    have h1 : cubeRootUnity = 1 := by
      calc cubeRootUnity = cubeRootUnity * cubeRootUnity ^ 2 := by rw [hsq, mul_one]
        _ = cubeRootUnity ^ 3 := by ring
        _ = 1 := cubeRootUnity_pow_three
    exact cubeRootUnity_ne_one h1
  have hζ_diff : cubeRootUnity - cubeRootUnity ^ 2 ≠ 0 := by
    have hfac : cubeRootUnity - cubeRootUnity ^ 2 = cubeRootUnity * (1 - cubeRootUnity) := by ring
    rw [hfac]
    exact mul_ne_zero cubeRootUnity_ne_zero hζ_ne1
  have hall : (z.1.1 0) ^ k = 0 ∧ (z.1.1 1) ^ k = 0 ∧ (z.1.1 2) ^ k = 0 := by
    rcases mul_eq_zero.1 hprod with h01 | h2
    · rcases mul_eq_zero.1 h01 with h0 | h1
      · simp only [h0, zero_add] at hsum hcurv
        have hB : (cubeRootUnity - cubeRootUnity ^ 2) * (z.1.1 1) ^ k = 0 := by
          linear_combination hcurv - cubeRootUnity ^ 2 * hsum
        have h1' : (z.1.1 1) ^ k = 0 := (mul_eq_zero.1 hB).resolve_left hζ_diff
        exact ⟨h0, h1', by linear_combination hsum - h1'⟩
      · simp only [h1, add_zero, mul_zero] at hsum hcurv
        have hC : (1 - cubeRootUnity ^ 2) * (z.1.1 2) ^ k = 0 := by
          linear_combination hsum - hcurv
        have h2' : (z.1.1 2) ^ k = 0 := (mul_eq_zero.1 hC).resolve_left hζ_ne2
        exact ⟨by linear_combination hsum - h2', h1, h2'⟩
    · simp only [h2, add_zero, mul_zero] at hsum hcurv
      have hB : (1 - cubeRootUnity) * (z.1.1 1) ^ k = 0 := by
        linear_combination hsum - hcurv
      have h1' : (z.1.1 1) ^ k = 0 := (mul_eq_zero.1 hB).resolve_left hζ_ne1
      exact ⟨by linear_combination hsum - h1', h1', h2⟩
  have hvec : z.1.1 = 0 :=
    vec3_ext (eq_zero_of_pow_eq_zero hall.1) (eq_zero_of_pow_eq_zero hall.2.1)
      (eq_zero_of_pow_eq_zero hall.2.2)
  have hnorm : ‖z.1.1‖ = 1 := mem_sphere_zero_iff_norm.1 z.1.2
  rw [hvec, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- `fullQuotientMap k` is invariant under `phi1 k`. -/
theorem fullQuotientMap_phi1 (k : ℕ) (p : twistedFermatCurve k) :
    fullQuotientMap k (phi1 k p) = fullQuotientMap k p := by
  obtain ⟨v, hv, hf, rfl⟩ := mkVec_surjective 1 cubeRootUnity (cubeRootUnity ^ 2) k p
  obtain ⟨hv1, hf1, h1⟩ := phi1_mkVec k hv hf
  rw [h1, fullQuotientMap_mkVec, fullQuotientMap_mkVec]
  simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  have hcond : Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) * v 0 * v 1 * v 2 = 0 ↔
      v 0 * v 1 * v 2 = 0 := by
    rw [show Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) * v 0 * v 1 * v 2 =
      Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) * (v 0 * v 1 * v 2) from by ring,
      mul_eq_zero, or_iff_right (Complex.exp_ne_zero _)]
  simp [hcond, mul_pow, exp_two_pi_I_div_pow]

/-- `fullQuotientMap k` is invariant under `phi2 k`. -/
theorem fullQuotientMap_phi2 (k : ℕ) (p : twistedFermatCurve k) :
    fullQuotientMap k (phi2 k p) = fullQuotientMap k p := by
  obtain ⟨v, hv, hf, rfl⟩ := mkVec_surjective 1 cubeRootUnity (cubeRootUnity ^ 2) k p
  obtain ⟨hv1, hf1, h1⟩ := phi2_mkVec k hv hf
  rw [h1, fullQuotientMap_mkVec, fullQuotientMap_mkVec]
  simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  have hcond : v 0 * (Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) * v 1) * v 2 = 0 ↔
      v 0 * v 1 * v 2 = 0 := by
    rw [show v 0 * (Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) * v 1) * v 2 =
      Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) * (v 0 * v 1 * v 2) from by ring,
      mul_eq_zero, or_iff_right (Complex.exp_ne_zero _)]
  simp [hcond, mul_pow, exp_two_pi_I_div_pow]

/-- `fullQuotientMap k` is invariant under `sigma k`. -/
theorem fullQuotientMap_sigma (k : ℕ) (p : twistedFermatCurve k) :
    fullQuotientMap k (sigma k p) = fullQuotientMap k p := by
  obtain ⟨v, hv, hf, rfl⟩ := mkVec_surjective 1 cubeRootUnity (cubeRootUnity ^ 2) k p
  obtain ⟨hv1, hf1, h1⟩ := sigma_mkVec hv hf
  rw [h1, fullQuotientMap_mkVec, fullQuotientMap_mkVec]
  simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two,
    show v 1 * v 2 * v 0 = v 0 * v 1 * v 2 from by ring]
  split_ifs
  · rfl
  · congr 1; ring

/-- `fullQuotientMap k` sends `p₁₁` to `∞`. -/
@[simp]
theorem fullQuotientMap_p11 {k : ℕ} (hk : 1 ≤ k) : fullQuotientMap k (p11 k hk) = ∞ := by
  rw [p11_eq_mkVec k hk, fullQuotientMap_mkVec]; simp [vec3_apply_zero]

/-- `fullQuotientMap k` sends `q₁₁ = [1 : 1 : 1]` to `1`. -/
@[simp]
theorem fullQuotientMap_q11 (k : ℕ) : fullQuotientMap k (q11 k) = ((1 : ℂ) : OnePoint ℂ) := by
  rw [q11_eq_mkVec k, fullQuotientMap_mkVec]
  simp [vec3_apply_zero, vec3_apply_one, vec3_apply_two]; norm_num

end ComplexFermatCurve
