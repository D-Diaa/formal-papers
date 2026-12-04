/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import PaperLib.AlgebraicGeometry.AbelianVariety.HondaTate
public import PaperLib.NumberTheory.AlgebraicIntegers.WeilPolynomial

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Algebraic Consequences of the Honda–Tate Isogeny Theorem

Building on `PaperLib.AlgebraicGeometry.AbelianVariety.HondaTate`,
`PaperLib.NumberTheory.AlgebraicIntegers.WeilPolynomial`, and
`PaperLib.LinearAlgebra.Matrix.CompanionMatrix`, this module develops (under standard Lean axioms)
structural properties of Weil `q`-numbers, Frobenius root-power base-change polynomials, and
Tate–Waterhouse commutativity for product matrix endomorphism algebras:

1. **Weil `q`-number closure and Weil-polynomial bridge (standard Lean axioms)**: characterizes
   `IsWeilNumber q π` via all ring embeddings `AlgebraicClosure ℚ →+* ℂ`
   (`isWeilNumber_iff_forall_ringHom_norm`), establishes nonvanishing (`IsWeilNumber.ne_zero`),
   multiplicative and power closure (`IsWeilNumber.mul`, `IsWeilNumber.pow`), Galois conjugacy and
   closure under Verschiebung `π ↦ q / π` (`IsWeilNumber.areGaloisConjugate_verschiebung`,
   `IsWeilNumber.verschiebung`), and shows that every algebraic root of a `q`-Weil polynomial is a
   Weil `q`-number (`isWeilNumber_of_isWeilPolynomial_root`).
2. **Frobenius base-change polynomials and Tate–Waterhouse commutativity (standard Lean axioms)**:
   defines the `n`-th Frobenius root-power base-change polynomial `frobeniusBaseChangePoly f n` via
   `Matrix.companion`, proves monicity, degree preservation, base-change compatibility, root-power
   factorization over algebraically closed fields, characteristic-polynomial universality
   `(F ^ n).charpoly = frobeniusBaseChangePoly F.charpoly n`, multiplicativity, the exponent
   composition law, positivity of `P(1)` for `q > 1` (with a sharpness witness at `q = 1`),
   closure of `q`-reciprocal and `q`-Weil polynomials under base change, and the Tate–Waterhouse
   commutativity characterization `isMulCommutative_pi_matrix_fin_iff_eq_one` for product matrix
   algebras.

## Main declarations

* Weil `q`-number closure and bridge (standard Lean axioms):
  `PaperLib.AlgebraicGeometry.AbelianVariety.isWeilNumber_iff_forall_ringHom_norm`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.IsWeilNumber.ne_zero`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.IsWeilNumber.mul`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.IsWeilNumber.pow`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.IsWeilNumber.areGaloisConjugate_verschiebung`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.IsWeilNumber.verschiebung`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.isWeilNumber_of_isWeilPolynomial_root`.
* Frobenius base-change polynomials and Tate–Waterhouse commutativity (standard Lean axioms):
  `PaperLib.AlgebraicGeometry.AbelianVariety.frobeniusBaseChangePoly`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.frobeniusBaseChangePoly_def`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.frobeniusBaseChangePoly_monic`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.natDegree_frobeniusBaseChangePoly`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.frobeniusBaseChangePoly_one`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.frobeniusBaseChangePoly_zero`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.map_frobeniusBaseChangePoly`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.frobeniusBaseChangePoly_map_eq_prod_aroots`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.charpoly_pow_eq_frobeniusBaseChangePoly`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.frobeniusBaseChangePoly_mul`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.frobeniusBaseChangePoly_frobeniusBaseChangePoly`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.isWeilPolynomial_eval_one_pos`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.exists_isWeilPolynomial_one_eval_one_eq_zero`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.isQReciprocalPoly_frobeniusBaseChangePoly`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.isWeilPolynomial_frobeniusBaseChangePoly`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.isMulCommutative_pi_matrix_fin_iff_eq_one`.
* Minimal-polynomial and supersingular bridges (standard Lean axioms):
  `PaperLib.AlgebraicGeometry.AbelianVariety.minpoly_properties_of_isWeilNumber`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.exists_isWeilNumber_minpoly_dvd_of_isWeilPolynomial`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.exists_isWeilNumber_minpoly_eq_X_sq_add`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.frobeniusMinpoly_eq_X_sq_add_prime_iff`.

## References

* J. Tate, *Endomorphisms of abelian varieties over finite fields*, Invent. Math. 2 (1966),
  134–144, doi:10.1007/bf01404549.
* T. Honda, *Isogeny classes of abelian varieties over finite fields*, J. Math. Soc. Japan 20
  (1968), 83–95, doi:10.2969/jmsj/02010083.
* J. Tate, *Classes d'isogénie des variétés abéliennes sur un corps fini (d'après T. Honda)*,
  Séminaire Bourbaki, Exp. 352, Lecture Notes in Math. 179, Springer (1971),
  doi:10.1007/bfb0058807.
* W. C. Waterhouse, *Abelian varieties over finite fields*, Ann. Sci. École Norm. Sup. (4) 2
  (1969), 521–560, doi:10.24033/asens.1183.
* J. S. Milne, *Abelian Varieties*, in *Arithmetic Geometry* (G. Cornell and J. H. Silverman,
  eds.), Springer (1986), 103–150, doi:10.1007/978-1-4613-8655-1_5.
-/

public section


open PaperLib TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
namespace PaperLib.AlgebraicGeometry.AbelianVariety

universe u

noncomputable section

/-! ### Weil number closure and bridge to `Polynomial.IsWeilPolynomial` (standard Lean axioms) -/

section WeilNumberClosure

/-- An algebraic number `π : AlgebraicClosure ℚ` is a Weil `q`-number if and only if `0 < q`,
`π` is an algebraic integer, and `‖emb π‖ = Real.sqrt (q : ℝ)` for every ring embedding
`emb : AlgebraicClosure ℚ →+* ℂ`. -/
theorem isWeilNumber_iff_forall_ringHom_norm (q : ℕ) (π : AlgebraicClosure ℚ) :
    IsWeilNumber q π ↔
      0 < q ∧ IsIntegral ℤ π ∧
        ∀ emb : AlgebraicClosure ℚ →+* ℂ, ‖emb π‖ = Real.sqrt (q : ℝ) := by
  constructor
  · intro h
    obtain ⟨hq, hint, _⟩ := (isWeilNumber_iff q π).mp h
    exact ⟨hq, hint, fun emb ↦ h.norm_emb_eq_sqrt emb⟩
  · rintro ⟨hq, hint, hemb⟩
    rw [isWeilNumber_iff]
    refine ⟨hq, hint, fun z hz ↦ ?_⟩
    have hπ_int : IsIntegral ℚ π := Algebra.IsIntegral.isIntegral π
    let K := IntermediateField.adjoin ℚ ({π} : Set (AlgebraicClosure ℚ))
    let pb := IntermediateField.adjoin.powerBasis hπ_int
    have hz' : Polynomial.aeval z (minpoly ℚ pb.gen) = 0 := by
      rwa [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen]
    let φ : K →ₐ[ℚ] ℂ := pb.lift z hz'
    let _ : Algebra K ℂ := φ.toAlgebra
    have _ : Algebra.IsAlgebraic K (AlgebraicClosure ℚ) :=
      Algebra.IsAlgebraic.tower_top (K := ℚ) K
    let emb : AlgebraicClosure ℚ →ₐ[K] ℂ := IsAlgClosed.lift
    have hemb_π : emb π = z := by
      have hgen : algebraMap K (AlgebraicClosure ℚ) pb.gen = π := by
        rw [IntermediateField.adjoin.powerBasis_gen]
        rfl
      calc
        emb π = emb (algebraMap K (AlgebraicClosure ℚ) pb.gen) := by rw [hgen]
        _ = algebraMap K ℂ pb.gen := emb.commutes pb.gen
        _ = φ pb.gen := rfl
        _ = z := pb.lift_gen z hz'
    simpa [hemb_π] using hemb emb.toRingHom

/-- Every Weil `q`-number in `AlgebraicClosure ℚ` is nonzero. -/
theorem IsWeilNumber.ne_zero {q : ℕ} {π : AlgebraicClosure ℚ} (h : IsWeilNumber q π) :
    π ≠ 0 := by
  intro h0
  subst h0
  obtain ⟨hq, _, hroot⟩ := (isWeilNumber_iff q 0).mp h
  have hnorm : ‖(0 : ℂ)‖ = Real.sqrt (q : ℝ) :=
    hroot 0 (by simp [minpoly.zero])
  have hpos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)
  rw [norm_zero] at hnorm
  linarith

/-- Multiplicative closure of Weil numbers: if `π₁` is a Weil `q₁`-number and `π₂` is a Weil
`q₂`-number, then `π₁ * π₂` is a Weil `(q₁ * q₂)`-number. -/
theorem IsWeilNumber.mul {q₁ q₂ : ℕ} {π₁ π₂ : AlgebraicClosure ℚ}
    (h₁ : IsWeilNumber q₁ π₁) (h₂ : IsWeilNumber q₂ π₂) :
    IsWeilNumber (q₁ * q₂) (π₁ * π₂) := by
  obtain ⟨hq₁, hint₁, _⟩ := (isWeilNumber_iff q₁ π₁).mp h₁
  obtain ⟨hq₂, hint₂, _⟩ := (isWeilNumber_iff q₂ π₂).mp h₂
  rw [isWeilNumber_iff_forall_ringHom_norm]
  refine ⟨Nat.mul_pos hq₁ hq₂, hint₁.mul hint₂, fun emb ↦ ?_⟩
  rw [map_mul, norm_mul, h₁.norm_emb_eq_sqrt emb, h₂.norm_emb_eq_sqrt emb,
    ← Real.sqrt_mul (Nat.cast_nonneg q₁), Nat.cast_mul]

/-- Power closure of Weil numbers: if `π` is a Weil `q`-number, then `π ^ n` is a Weil
`(q ^ n)`-number for every `n : ℕ`. -/
theorem IsWeilNumber.pow {q : ℕ} {π : AlgebraicClosure ℚ} (h : IsWeilNumber q π) (n : ℕ) :
    IsWeilNumber (q ^ n) (π ^ n) := by
  obtain ⟨hq, hint, _⟩ := (isWeilNumber_iff q π).mp h
  rw [isWeilNumber_iff_forall_ringHom_norm]
  refine ⟨Nat.pow_pos hq, hint.pow n, fun emb ↦ ?_⟩
  rw [map_pow, norm_pow, h.norm_emb_eq_sqrt emb, Nat.cast_pow]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ih, ← Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg q) k)]

/-- Every Weil `q`-number `π` is Galois conjugate over `ℚ` to its Verschiebung partner `q / π`. -/
theorem IsWeilNumber.areGaloisConjugate_verschiebung {q : ℕ} {π : AlgebraicClosure ℚ}
    (h : IsWeilNumber q π) :
    AreGaloisConjugate π ((q : AlgebraicClosure ℚ) / π) := by
  rw [areGaloisConjugate_iff]
  let emb : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hz : ‖emb π‖ = Real.sqrt (q : ℝ) := h.norm_emb_eq_sqrt emb.toRingHom
  have hmul : emb π * star (emb π) = (q : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz,
      Real.sq_sqrt (Nat.cast_nonneg q)]
    norm_cast
  have hπ_ne : emb π ≠ 0 := (map_ne_zero emb).mpr h.ne_zero
  have hdiv : emb ((q : AlgebraicClosure ℚ) / π) = star (emb π) := by
    rw [map_div₀, map_natCast, ← hmul, mul_div_cancel_left₀ _ hπ_ne]
  let conjℚ : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ
  have hconj_apply : conjℚ (emb π) = star (emb π) := rfl
  calc
    minpoly ℚ π = minpoly ℚ (emb π) := (minpoly.algHom_eq emb emb.injective π).symm
    _ = minpoly ℚ (conjℚ (emb π)) := (minpoly.algEquiv_eq conjℚ (emb π)).symm
    _ = minpoly ℚ (emb ((q : AlgebraicClosure ℚ) / π)) := by rw [hconj_apply, hdiv]
    _ = minpoly ℚ ((q : AlgebraicClosure ℚ) / π) :=
      minpoly.algHom_eq emb emb.injective ((q : AlgebraicClosure ℚ) / π)

/-- Closure of Weil `q`-numbers under Verschiebung `π ↦ q / π`. -/
theorem IsWeilNumber.verschiebung {q : ℕ} {π : AlgebraicClosure ℚ} (h : IsWeilNumber q π) :
    IsWeilNumber q ((q : AlgebraicClosure ℚ) / π) :=
  h.of_areGaloisConjugate h.areGaloisConjugate_verschiebung

/-- Every algebraic root `π : AlgebraicClosure ℚ` of a `q`-Weil polynomial `P : Polynomial ℤ` is a
Weil `q`-number. -/
theorem isWeilNumber_of_isWeilPolynomial_root {q g : ℕ} {P : Polynomial ℤ}
    (hP : P.IsWeilPolynomial q g) {π : AlgebraicClosure ℚ}
    (hroot : Polynomial.aeval π P = 0) :
    IsWeilNumber q π := by
  have hint : IsIntegral ℤ π :=
    ⟨P, hP.isQReciprocalPoly.monic, by simpa [Polynomial.aeval_def] using hroot⟩
  rw [isWeilNumber_iff]
  refine ⟨hP.pos, hint, fun z hz ↦ ?_⟩
  have hPπ : Polynomial.aeval π (P.map (algebraMap ℤ ℚ)) = 0 := by
    rwa [Polynomial.aeval_map_algebraMap]
  obtain ⟨r, hr⟩ := minpoly.dvd ℚ π hPπ
  have hPz : Polynomial.aeval z P = 0 := by
    rw [← Polynomial.aeval_map_algebraMap ℚ, hr, map_mul, hz, zero_mul]
  exact hP.norm_eq_sqrt hPz

end WeilNumberClosure

/-! ### Frobenius base-change polynomials and Tate–Waterhouse commutativity -/

section FrobeniusBaseChangePoly

open _root_.Polynomial _root_.Module

private lemma charpoly_pow_of_nilpotent_sub_smul {Ω E : Type*} [Field Ω]
    [AddCommGroup E] [Module Ω E] [FiniteDimensional Ω E]
    (F : Module.End Ω E) (μ : Ω) (hF : ∀ m : E, ∃ k : ℕ, ((F - μ • 1) ^ k) m = 0) (n : ℕ) :
    (F ^ n).charpoly = (X - C (μ ^ n)) ^ finrank Ω E := by
  have hFn_nil : ∀ m : E, ∃ k : ℕ, ((F ^ n - (μ ^ n) • 1) ^ k) m = 0 := by
    intro m
    obtain ⟨k, hk⟩ := hF m
    let p : Polynomial Ω := ∑ i ∈ Finset.range n, C (μ ^ (n - 1 - i)) * X ^ i
    have hp : p * (X - C μ) = X ^ n - C (μ ^ n) := by
      have hg : (∑ i ∈ Finset.range n, X ^ i * C μ ^ (n - 1 - i)) * (X - C μ) =
          X ^ n - C μ ^ n := geom_sum₂_mul X (C μ) n
      have hsum_eq : (∑ i ∈ Finset.range n, X ^ i * C μ ^ (n - 1 - i)) = p :=
        Finset.sum_congr rfl fun i _ ↦ by rw [map_pow, mul_comm]
      rwa [hsum_eq, ← map_pow] at hg
    have hae : aeval F p * (F - μ • 1) = F ^ n - (μ ^ n) • 1 := by
      have h1 := congr_arg (aeval F) hp
      simp only [map_mul, map_sub, map_pow, aeval_X, aeval_C,
        Algebra.algebraMap_eq_smul_one, smul_pow, one_pow] at h1
      exact h1
    have hcomm : Commute (aeval F p) (F - μ • 1) := by
      have hcp : aeval F (p * (X - C μ)) = aeval F ((X - C μ) * p) := by rw [mul_comm]
      simp only [map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at hcp
      exact hcp
    refine ⟨k, ?_⟩
    rw [← hae, hcomm.mul_pow k, mul_apply_eq_comp, hk, map_zero]
  have h0 : (F ^ n - (μ ^ n) • 1).charpoly = X ^ finrank Ω E :=
    (LinearMap.charpoly_eq_X_pow_iff _).mpr hFn_nil
  have hcomp : ((F ^ n - (μ ^ n) • 1).charpoly).comp (X - C (μ ^ n)) = (F ^ n).charpoly := by
    rw [LinearMap.charpoly_sub_smul, Polynomial.comp_assoc]
    simp
  rw [← hcomp, h0, pow_comp, X_comp]

private lemma charpoly_pow_eq_prod_roots {Ω V : Type*} [Field Ω] [IsAlgClosed Ω]
    [AddCommGroup V] [Module Ω V] [FiniteDimensional Ω V]
    (T : Module.End Ω V) (n : ℕ) :
    (T ^ n).charpoly = ((T.charpoly.roots.map (· ^ n)).map fun z ↦ X - C z).prod := by
  suffices ∀ d, finrank Ω V = d →
      (T ^ n).charpoly = ((T.charpoly.roots.map (· ^ n)).map fun z ↦ X - C z).prod from
    this _ rfl
  intro d hd
  induction d using Nat.strong_induction_on generalizing V with
  | ind d ih =>
    rcases d with _ | d
    · have : Subsingleton V := finrank_zero_iff.mp hd
      have hT1 : T.charpoly = 1 :=
        eq_one_of_monic_natDegree_zero T.charpoly_monic (by rw [T.charpoly_natDegree, hd])
      have hTn1 : (T ^ n).charpoly = 1 :=
        eq_one_of_monic_natDegree_zero (T ^ n).charpoly_monic
          (by rw [(T ^ n).charpoly_natDegree, hd])
      rw [hT1, hTn1]
      simp
    · have : Nontrivial V := (finrank_pos_iff (R := Ω) (M := V)).mp (by omega)
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
      let S : Module.End Ω V := T - algebraMap Ω (Module.End Ω V) μ
      let E := ⨆ k : ℕ, LinearMap.ker (S ^ k)
      let W := ⨅ k : ℕ, LinearMap.range (S ^ k)
      have hEW : IsCompl E W := LinearMap.isCompl_iSup_ker_pow_iInf_range_pow S
      have hcomm : Commute T S := Commute.sub_right rfl (Algebra.commute_algebraMap_right μ T)
      have hTE : ∀ x ∈ E, T x ∈ E := fun x hx ↦
        Submodule.iSup_induction _ (motive := fun y ↦ T y ∈ E) hx
          (fun k y hy ↦ Submodule.mem_iSup_of_mem k <| by
            rw [LinearMap.mem_ker] at hy ⊢
            rw [← mul_apply_eq_comp, ← (hcomm.pow_right k).eq, mul_apply_eq_comp, hy,
              map_zero])
          (by simp) (fun _ _ hy hz ↦ by rw [map_add]; exact E.add_mem hy hz)
      have hTW : ∀ x ∈ W, T x ∈ W := fun x hx ↦ by
        rw [Submodule.mem_iInf] at hx ⊢
        intro k
        obtain ⟨y, rfl⟩ := hx k
        exact ⟨T y, by rw [← mul_apply_eq_comp, ← (hcomm.pow_right k).eq, mul_apply_eq_comp]⟩
      let F : Module.End Ω E := T.restrict hTE
      let G : Module.End Ω W := T.restrict hTW
      let e := Submodule.prodEquivOfIsCompl E W hEW
      have hconj : F.prodMap G = e.symm.conj T := by
        apply LinearMap.ext
        rintro ⟨x, y⟩
        apply e.injective
        change (F x : V) + (G y : V) = e (e.symm (T (x.1 + y.1)))
        rw [e.apply_symm_apply, map_add]
        rfl
      have hpow_prod : ∀ m : ℕ, (F.prodMap G) ^ m = (F ^ m).prodMap (G ^ m) := fun m ↦ by
        induction m with
        | zero => apply LinearMap.ext; rintro ⟨x, y⟩; rfl
        | succ k ihk =>
          rw [pow_succ', pow_succ', pow_succ', ihk]
          apply LinearMap.ext; rintro ⟨x, y⟩; rfl
      have hpow_conj : ∀ m : ℕ, (e.symm.conj T) ^ m = e.symm.conj (T ^ m) := fun m ↦ by
        induction m with
        | zero => apply LinearMap.ext; rintro ⟨x, y⟩; simp [LinearEquiv.conj_apply]
        | succ k ihk =>
          rw [pow_succ', pow_succ', ihk]
          apply LinearMap.ext; rintro ⟨x, y⟩; simp [LinearEquiv.conj_apply]
      have hT_char : T.charpoly = F.charpoly * G.charpoly := by
        rw [← e.symm.charpoly_conj T, ← hconj, LinearMap.charpoly_prodMap]
      have hTn_char : (T ^ n).charpoly = (F ^ n).charpoly * (G ^ n).charpoly := by
        rw [← e.symm.charpoly_conj (T ^ n), ← hpow_conj n, ← hconj, hpow_prod n,
          LinearMap.charpoly_prodMap]
      have hF_nil : ∀ m : E, ∃ k : ℕ, ((F - μ • 1) ^ k) m = 0 := by
        have hE_eq : E = T.maxGenEigenspace μ := by
          ext x
          simp [E, S, ← Module.End.iSup_genEigenspace_eq, Module.End.genEigenspace_nat,
            Algebra.algebraMap_eq_smul_one]
        rintro ⟨x, hx⟩
        rw [hE_eq, Module.End.mem_maxGenEigenspace] at hx
        obtain ⟨k, hk⟩ := hx
        refine ⟨k, Subtype.ext ?_⟩
        have hcoe : ∀ r : ℕ, ∀ y : E, (((F - μ • 1) ^ r) y : V) = ((T - μ • 1) ^ r) y.1 := by
          intro r
          induction r with
          | zero => intro y; rfl
          | succ r ihr =>
            intro y
            rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
            change (F (((F - μ • 1) ^ r) y) : V) - μ • (((F - μ • 1) ^ r) y : V) = _
            rw [LinearMap.coe_restrict_apply, ihr y]
            rfl
        rw [ZeroMemClass.coe_zero, hcoe k ⟨x, _⟩]
        exact hk
      have hF_char : F.charpoly = (X - C μ) ^ finrank Ω E := by
        simpa using charpoly_pow_of_nilpotent_sub_smul F μ hF_nil 1
      have hFn_char : (F ^ n).charpoly = (X - C (μ ^ n)) ^ finrank Ω E :=
        charpoly_pow_of_nilpotent_sub_smul F μ hF_nil n
      have hE_pos : 0 < finrank Ω E := by
        have hsub : T.eigenspace μ ≤ E := fun x hx ↦
          Submodule.mem_iSup_of_mem 1 (by
            rw [pow_one, LinearMap.mem_ker]
            rw [Module.End.mem_eigenspace_iff] at hx
            simp [S, Algebra.algebraMap_eq_smul_one, hx])
        exact lt_of_lt_of_le (finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hμ))
          (Submodule.finrank_mono hsub)
      have hW_lt : finrank Ω W < d + 1 := by
        have hsum : finrank Ω E + finrank Ω W = finrank Ω V := by
          rw [← Module.finrank_prod, LinearEquiv.finrank_eq e]
        omega
      have hG_ih := ih (finrank Ω W) hW_lt G rfl
      rw [hTn_char, hT_char, hFn_char, hG_ih, hF_char,
        roots_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero μ)) G.charpoly_monic.ne_zero),
        roots_pow, roots_X_sub_C, Multiset.map_add, Multiset.map_add, Multiset.prod_add,
        Multiset.map_nsmul, Multiset.map_nsmul, Multiset.prod_nsmul]
      simp

private lemma matrix_toLin'_pow {R : Type*} [CommSemiring R] {m : ℕ}
    (B : Matrix (Fin m) (Fin m) R) (n : ℕ) :
    Matrix.toLin' (B ^ n) = (Matrix.toLin' B) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Matrix.toLin'_one]; rfl
  | succ k ih => rw [pow_succ', pow_succ', Matrix.toLin'_mul, ih]; rfl

/-- The `n`-th Frobenius base-change polynomial `f^{(n)}(X) ∈ R[X]` of a polynomial `f ∈ R[X]`:
for monic `f`, it is the characteristic polynomial of the `n`-th power of the Frobenius companion
matrix `Matrix.companion f.natDegree f` (so over an algebraically closed field its roots with
multiplicity are the `n`-th powers of the roots of `f`); for non-monic `f`, it returns `0`. -/
def frobeniusBaseChangePoly {R : Type*} [CommRing R] (f : Polynomial R) (n : ℕ) : Polynomial R := by
  classical exact if f.Monic then (Matrix.companion f.natDegree f ^ n).charpoly else 0

/-- Definitional unfolding of `frobeniusBaseChangePoly`. -/
theorem frobeniusBaseChangePoly_def {R : Type*} [CommRing R] (f : Polynomial R) (n : ℕ)
    [Decidable f.Monic] :
    frobeniusBaseChangePoly f n =
      if f.Monic then (Matrix.companion f.natDegree f ^ n).charpoly else 0 := by
  simp only [frobeniusBaseChangePoly]
  split_ifs <;> rfl

/-- For monic `f`, `frobeniusBaseChangePoly f n` equals
`(Matrix.companion f.natDegree f ^ n).charpoly`. -/
theorem frobeniusBaseChangePoly_of_monic {R : Type*} [CommRing R] {f : Polynomial R}
    (hf : f.Monic) (n : ℕ) :
    frobeniusBaseChangePoly f n = (Matrix.companion f.natDegree f ^ n).charpoly := by
  classical
  rw [frobeniusBaseChangePoly_def, ite_eq_left_iff.mpr fun h ↦ (h hf).elim]

/-- For non-monic `f`, `frobeniusBaseChangePoly f n = 0`. -/
@[simp, grind =]
theorem frobeniusBaseChangePoly_of_not_monic {R : Type*} [CommRing R] {f : Polynomial R}
    (hf : ¬ f.Monic) (n : ℕ) :
    frobeniusBaseChangePoly f n = 0 := by
  classical
  rw [frobeniusBaseChangePoly_def, ite_eq_right_iff.mpr fun h ↦ (hf h).elim]

/-- Every Frobenius base-change polynomial of a monic polynomial `f` is monic. -/
theorem frobeniusBaseChangePoly_monic {R : Type*} [CommRing R] {f : Polynomial R}
    (hf : f.Monic) (n : ℕ) : (frobeniusBaseChangePoly f n).Monic := by
  rw [frobeniusBaseChangePoly_of_monic hf]
  exact Matrix.charpoly_monic _

/-- Degree preservation: for monic `f ∈ R[X]` over a nontrivial commutative ring `R`,
`(frobeniusBaseChangePoly f n).natDegree = f.natDegree`. -/
@[simp, grind =]
theorem natDegree_frobeniusBaseChangePoly {R : Type*} [CommRing R] [Nontrivial R]
    {f : Polynomial R} (hf : f.Monic) (n : ℕ) :
    (frobeniusBaseChangePoly f n).natDegree = f.natDegree := by
  rw [frobeniusBaseChangePoly_of_monic hf, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- At `n = 1`, the Frobenius base-change polynomial of a monic polynomial `f` equals `f`. -/
@[simp, grind =]
theorem frobeniusBaseChangePoly_one {R : Type*} [CommRing R] {f : Polynomial R}
    (hf : f.Monic) :
    frobeniusBaseChangePoly f 1 = f := by
  rw [frobeniusBaseChangePoly_of_monic hf, pow_one]
  exact Matrix.charpoly_companion_of_coeff hf.coeff_natDegree degree_le_natDegree

/-- At `n = 0`, the Frobenius base-change polynomial of a monic polynomial `f` equals
`(X - 1) ^ f.natDegree`. -/
@[simp, grind =]
theorem frobeniusBaseChangePoly_zero {R : Type*} [CommRing R] {f : Polynomial R}
    (hf : f.Monic) :
    frobeniusBaseChangePoly f 0 = (X - 1) ^ f.natDegree := by
  rw [frobeniusBaseChangePoly_of_monic hf, pow_zero, Matrix.charpoly_one, Fintype.card_fin]

/-- Ring-homomorphism base-change compatibility for `frobeniusBaseChangePoly`. -/
theorem map_frobeniusBaseChangePoly {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {f : Polynomial R} (hf : f.Monic) (n : ℕ) :
    (frobeniusBaseChangePoly f n).map φ = frobeniusBaseChangePoly (f.map φ) n := by
  rcases subsingleton_or_nontrivial S with _ | _
  · exact Subsingleton.elim _ _
  have hfS : (f.map φ).Monic := hf.map φ
  have hdeg : f.natDegree = (f.map φ).natDegree := (hf.natDegree_map φ).symm
  rw [frobeniusBaseChangePoly_of_monic hf, frobeniusBaseChangePoly_of_monic hfS,
    ← Matrix.charpoly_map]
  have haux : ∀ (d₁ d₂ : ℕ), d₁ = d₂ →
      ((Matrix.companion d₁ f ^ n).map φ).charpoly =
        (Matrix.companion d₂ (f.map φ) ^ n).charpoly := by
    rintro d _ rfl
    rw [← φ.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply, Matrix.companion_map]
  exact haux f.natDegree (f.map φ).natDegree hdeg

/-- Over an algebraically closed field `Ω` extending a field `K`, the mapped base-change polynomial
of a monic polynomial `f ∈ K[X]` factors as `∏ (X - α^n)` over `α ∈ f.aroots Ω`. -/
theorem frobeniusBaseChangePoly_map_eq_prod_aroots {K Ω : Type*} [Field K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] {f : Polynomial K} (hf : f.Monic) (n : ℕ) :
    (frobeniusBaseChangePoly f n).map (algebraMap K Ω) =
      (((f.aroots Ω).map (· ^ n)).map fun z ↦ X - C z).prod := by
  have hfΩ : (f.map (algebraMap K Ω)).Monic := hf.map (algebraMap K Ω)
  rw [map_frobeniusBaseChangePoly (algebraMap K Ω) hf n, frobeniusBaseChangePoly_of_monic hfΩ,
    ← Matrix.charpoly_toLin', matrix_toLin'_pow, charpoly_pow_eq_prod_roots,
    Matrix.charpoly_toLin',
    Matrix.charpoly_companion_of_coeff hfΩ.coeff_natDegree degree_le_natDegree, aroots_def]

private lemma eq_of_map_fractionRing_algClosure {R : Type*} [CommRing R] [IsDomain R]
    {P Q : Polynomial R}
    (h : (P.map (algebraMap R (FractionRing R))).map
        (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))) =
      (Q.map (algebraMap R (FractionRing R))).map
        (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R)))) :
    P = Q :=
  Polynomial.map_injective (algebraMap R (FractionRing R))
    (IsFractionRing.injective R (FractionRing R))
    (Polynomial.map_injective
      (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R)))
      (RingHom.injective _) h)

private lemma linearMap_baseChange_pow {R M : Type*} [CommSemiring R] (S : Type*) [CommSemiring S]
    [Algebra R S] [AddCommMonoid M] [Module R M] (F : Module.End R M) (m : ℕ) :
    LinearMap.baseChange S (F ^ m) = (LinearMap.baseChange S F) ^ m := by
  induction m with
  | zero => apply LinearMap.ext; intro x; simp
  | succ k ih => rw [pow_succ', pow_succ', LinearMap.baseChange_mul, ih]

/-- Characteristic-polynomial universality: for any integral domain `R`, finite free `R`-module `M`,
and endomorphism `F : Module.End R M`, `(F ^ n).charpoly = frobeniusBaseChangePoly F.charpoly n`. -/
theorem charpoly_pow_eq_frobeniusBaseChangePoly {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (F : Module.End R M) (n : ℕ) :
    (F ^ n).charpoly = frobeniusBaseChangePoly F.charpoly n := by
  apply eq_of_map_fractionRing_algClosure
  have hf_mon : F.charpoly.Monic := LinearMap.charpoly_monic F
  rw [← LinearMap.charpoly_baseChange (F ^ n) (FractionRing R),
    linearMap_baseChange_pow (FractionRing R) F n,
    ← LinearMap.charpoly_baseChange _ (AlgebraicClosure (FractionRing R)),
    linearMap_baseChange_pow (AlgebraicClosure (FractionRing R)) _ n,
    map_frobeniusBaseChangePoly (algebraMap R (FractionRing R)) hf_mon n,
    frobeniusBaseChangePoly_map_eq_prod_aroots (hf_mon.map (algebraMap R (FractionRing R))) n,
    charpoly_pow_eq_prod_roots, LinearMap.charpoly_baseChange,
    LinearMap.charpoly_baseChange, aroots_def]

/-- Multiplicativity in the polynomial argument: for monic `f, g : Polynomial R` over an integral
domain `R`, `(f * g)^{(n)} = f^{(n)} * g^{(n)}`. -/
theorem frobeniusBaseChangePoly_mul {R : Type*} [CommRing R] [IsDomain R] {f g : Polynomial R}
    (hf : f.Monic) (hg : g.Monic) (n : ℕ) :
    frobeniusBaseChangePoly (f * g) n =
      frobeniusBaseChangePoly f n * frobeniusBaseChangePoly g n := by
  apply eq_of_map_fractionRing_algClosure
  have hfg : (f * g).Monic := hf.mul hg
  rw [Polynomial.map_mul, Polynomial.map_mul,
    map_frobeniusBaseChangePoly (algebraMap R (FractionRing R)) hfg n,
    map_frobeniusBaseChangePoly (algebraMap R (FractionRing R)) hf n,
    map_frobeniusBaseChangePoly (algebraMap R (FractionRing R)) hg n,
    frobeniusBaseChangePoly_map_eq_prod_aroots (hfg.map _) n,
    frobeniusBaseChangePoly_map_eq_prod_aroots (hf.map _) n,
    frobeniusBaseChangePoly_map_eq_prod_aroots (hg.map _) n,
    Polynomial.map_mul, aroots_mul (mul_ne_zero (hf.map _).ne_zero (hg.map _).ne_zero),
    Multiset.map_add, Multiset.map_add, Multiset.prod_add]

/-- Composition law in the exponent: for monic `f : Polynomial R` over an integral domain `R`,
`frobeniusBaseChangePoly (frobeniusBaseChangePoly f m) n = frobeniusBaseChangePoly f (m * n)`. -/
theorem frobeniusBaseChangePoly_frobeniusBaseChangePoly {R : Type*} [CommRing R] [IsDomain R]
    {f : Polynomial R} (hf : f.Monic) (m n : ℕ) :
    frobeniusBaseChangePoly (frobeniusBaseChangePoly f m) n =
      frobeniusBaseChangePoly f (m * n) := by
  apply eq_of_map_fractionRing_algClosure
  have hfm : (frobeniusBaseChangePoly f m).Monic := frobeniusBaseChangePoly_monic hf m
  rw [map_frobeniusBaseChangePoly (algebraMap R (FractionRing R)) hfm n,
    map_frobeniusBaseChangePoly (algebraMap R (FractionRing R)) hf m,
    map_frobeniusBaseChangePoly (algebraMap R (FractionRing R)) hf (m * n),
    frobeniusBaseChangePoly_map_eq_prod_aroots ((hf.map _ |> frobeniusBaseChangePoly_monic) m) n,
    frobeniusBaseChangePoly_map_eq_prod_aroots (hf.map _) (m * n),
    aroots_def, frobeniusBaseChangePoly_map_eq_prod_aroots (hf.map _) m,
    roots_multiset_prod_X_sub_C, Multiset.map_map, Multiset.map_map, Multiset.map_map]
  have hfun : (((fun z : AlgebraicClosure (FractionRing R) ↦ X - C z) ∘ (· ^ n)) ∘ (· ^ m)) =
      ((fun z ↦ X - C z) ∘ (· ^ (m * n))) := by
    funext α
    simp [pow_mul]
  rw [hfun]

/-- Every `q`-Weil polynomial `P : Polynomial ℤ` with `1 < q` satisfies `0 < P.eval 1`. -/
theorem isWeilPolynomial_eval_one_pos {q g : ℕ} {P : Polynomial ℤ}
    (hq : 1 < q) (hP : P.IsWeilPolynomial q g) : 0 < P.eval 1 := by
  by_contra hle
  let PR : Polynomial ℝ := P.map (Int.castRingHom ℝ)
  have h0 : (0 : ℝ) < PR.eval 0 := by
    have hc0 : PR.eval 0 = (P.coeff 0 : ℝ) := by simp [PR, coeff_zero_eq_eval_zero]
    rw [hc0, hP.isQReciprocalPoly.coeff_zero_eq_pow]
    exact_mod_cast pow_pos (by omega : (0 : ℤ) < q) g
  have h1 : PR.eval 1 ≤ 0 := by
    have hc1 : PR.eval 1 = ((P.eval (1 : ℤ) : ℤ) : ℝ) := by simp [PR]
    rw [hc1]
    exact_mod_cast not_lt.mp hle
  obtain ⟨x, hx_mem, hx0⟩ :=
    intermediate_value_Icc' zero_le_one PR.continuous.continuousOn ⟨h1, h0.le⟩
  have hcx : aeval (x : ℂ) P = 0 := by
    have h_ae : aeval (x : ℂ) P = Complex.ofRealHom (PR.eval x) := by
      have hring : algebraMap ℤ ℂ = Complex.ofRealHom.comp (Int.castRingHom ℝ) := by
        ext k; simp
      rw [aeval_def, eval₂_eq_eval_map, hring, ← Polynomial.map_map, eval_map]
      exact (PR.hom_eval₂ (RingHom.id ℝ) Complex.ofRealHom x).symm
    rw [h_ae, show PR.eval x = 0 from hx0, map_zero]
  have hnsq := hP.normSq_eq hcx
  rw [Complex.normSq_ofReal] at hnsq
  have hx_sq : x * x ≤ 1 := by nlinarith [hx_mem.1, hx_mem.2]
  have hq_gt : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  linarith

/-- Sharpness witness for `isWeilPolynomial_eval_one_pos`: at `q = 1`, `X² - 2X + 1` is a `1`-Weil
polynomial of genus `1` whose value at `1` vanishes. -/
theorem exists_isWeilPolynomial_one_eval_one_eq_zero :
    ∃ P : Polynomial ℤ, P.IsWeilPolynomial 1 1 ∧ P.eval 1 = 0 := by
  refine ⟨Polynomial.quadraticWeilPoly 1 2, ?_, by simp⟩
  rw [Polynomial.isWeilPolynomial_quadraticWeilPoly_iff]
  decide

private lemma reciprocalWeilPoly_charpoly_eq_C_mul_charpoly_smul_inv {g : ℕ}
    (q' : ℂ) (B : Matrix (Fin (2 * g)) (Fin (2 * g)) ℂ) (hBdet : B.det = q' ^ g) (hq'0 : q' ≠ 0) :
    C (q' ^ g) * (q' • B⁻¹).charpoly = reciprocalWeilPoly q' g B.charpoly := by
  have hBunit : IsUnit B.det := isUnit_iff_ne_zero.mpr (hBdet ▸ pow_ne_zero g hq'0)
  apply eq_of_infinite_eval_eq
  refine ((Set.finite_singleton (0 : ℂ)).infinite_compl).mono fun x hx ↦ ?_
  have hx0 : x ≠ 0 := Set.mem_compl_singleton_iff.mp hx
  have hBdeg : B.charpoly.natDegree ≤ 2 * g := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  change (C (q' ^ g) * (q' • B⁻¹).charpoly).eval x =
    (reciprocalWeilPoly q' g B.charpoly).eval x
  rw [eval_mul, eval_C, Matrix.eval_charpoly,
    eval_reciprocalWeilPoly_right q' g B.charpoly hBdeg (div_mul_cancel₀ q' hx0),
    Matrix.eval_charpoly, ← hBdet, ← Matrix.det_mul]
  have hmat : B * (Matrix.scalar (Fin (2 * g)) x - q' • B⁻¹) =
      (-x) • (Matrix.scalar (Fin (2 * g)) (q' / x) - B) := by
    have hmul_x : B * Matrix.scalar (Fin (2 * g)) x = x • B := by
      ext i j; simp [Matrix.mul_diagonal, mul_comm]
    rw [Matrix.mul_sub, hmul_x, Matrix.mul_smul, Matrix.mul_nonsing_inv B hBunit]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    split_ifs with hij
    · subst hij; field_simp [hx0]; ring
    · ring
  have hpow : (-x) ^ (2 * g) = x ^ (2 * g) := by
    rw [show -x = (-1 : ℂ) * x by ring, mul_pow, Even.neg_one_pow ⟨g, by ring⟩, one_mul]
  rw [hmat, Matrix.det_smul, Fintype.card_fin, hpow]

/-- Preservation of `q`-reciprocity under `frobeniusBaseChangePoly`: if `P : Polynomial ℤ` is
`(q, g)`-reciprocal with `q ≠ 0`, then `frobeniusBaseChangePoly P n` is `(q ^ n, g)`-reciprocal
for every `n : ℕ`. -/
theorem isQReciprocalPoly_frobeniusBaseChangePoly {q : ℤ} {g : ℕ} {P : Polynomial ℤ}
    (hP : P.IsQReciprocalPoly q g) (hq : q ≠ 0) (n : ℕ) :
    (frobeniusBaseChangePoly P n).IsQReciprocalPoly (q ^ n) g := by
  have hmon : P.Monic := hP.monic
  have hdeg : P.natDegree = 2 * g := hP.natDegree_eq
  rw [isQReciprocalPoly_iff]
  refine ⟨frobeniusBaseChangePoly_monic hmon n, ?_, ?_⟩
  · rw [natDegree_frobeniusBaseChangePoly hmon n, hdeg]
  · apply Polynomial.map_injective (algebraMap ℤ ℂ) Int.cast_injective
    let PC : Polynomial ℂ := P.map (algebraMap ℤ ℂ)
    have hPC_rec : PC.IsQReciprocalPoly (q : ℂ) g := by
      rw [isQReciprocalPoly_iff]
      refine ⟨hmon.map _, (hmon.natDegree_map _).trans hdeg, ?_⟩
      have hm := congr_arg (Polynomial.map (algebraMap ℤ ℂ)) hP.reciprocalWeilPoly_eq
      rw [Polynomial.map_mul, map_C, eq_intCast, Int.cast_pow] at hm
      convert hm using 1
      ext i
      simp [PC, coeff_reciprocalWeilPoly]
    have hqC : (q : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hq
    have hPC_mon : PC.Monic := hPC_rec.monic
    have hPC_deg : PC.natDegree = 2 * g := hPC_rec.natDegree_eq
    let C₀ : Matrix (Fin (2 * g)) (Fin (2 * g)) ℂ := Matrix.companion (2 * g) PC
    have hC₀_char : C₀.charpoly = PC :=
      Matrix.charpoly_companion_of_coeff (hPC_deg ▸ hPC_mon.coeff_natDegree)
        (hPC_deg ▸ degree_le_natDegree)
    have hC₀_det : C₀.det = (q : ℂ) ^ g := by
      rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin,
        Even.neg_one_pow ⟨g, by ring⟩, one_mul, hC₀_char, hPC_rec.coeff_zero_eq_pow]
    have hinv_char : ((q : ℂ) • C₀⁻¹).charpoly = PC := by
      have h1 := reciprocalWeilPoly_charpoly_eq_C_mul_charpoly_smul_inv (q : ℂ) C₀ hC₀_det hqC
      rw [hC₀_char, hPC_rec.reciprocalWeilPoly_eq] at h1
      exact mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero g hqC)) h1
    have hinv_pow : ((q : ℂ) ^ n) • (C₀ ^ n)⁻¹ = ((q : ℂ) • C₀⁻¹) ^ n := by
      rw [smul_pow]
      congr 1
      induction n with
      | zero => simp
      | succ k ih => rw [pow_succ, Matrix.mul_inv_rev, ih, pow_succ']
    have hCn_det : (C₀ ^ n).det = ((q : ℂ) ^ n) ^ g := by
      rw [Matrix.det_pow, hC₀_det, ← pow_mul, mul_comm g n, pow_mul]
    have hCn_char : (C₀ ^ n).charpoly =
        (frobeniusBaseChangePoly P n).map (algebraMap ℤ ℂ) := by
      rw [map_frobeniusBaseChangePoly (algebraMap ℤ ℂ) hmon n,
        frobeniusBaseChangePoly_of_monic hPC_mon n]
      have haux : ∀ (d₁ d₂ : ℕ), d₁ = d₂ →
          (Matrix.companion d₁ PC ^ n).charpoly = (Matrix.companion d₂ PC ^ n).charpoly := by
        rintro d _ rfl
        rfl
      exact haux (2 * g) PC.natDegree hPC_deg.symm
    have hinv_pow_char : (((q : ℂ) • C₀⁻¹) ^ n).charpoly = (C₀ ^ n).charpoly := by
      rw [← Matrix.charpoly_toLin', ← Matrix.charpoly_toLin',
        matrix_toLin'_pow ((q : ℂ) • C₀⁻¹) n, matrix_toLin'_pow C₀ n,
        charpoly_pow_eq_frobeniusBaseChangePoly,
        charpoly_pow_eq_frobeniusBaseChangePoly,
        Matrix.charpoly_toLin', Matrix.charpoly_toLin', hinv_char, hC₀_char]
    have hgoal_map : (reciprocalWeilPoly (q ^ n) g
        (frobeniusBaseChangePoly P n)).map (algebraMap ℤ ℂ) =
        reciprocalWeilPoly ((q : ℂ) ^ n) g (C₀ ^ n).charpoly := by
      rw [hCn_char]
      ext i
      simp [coeff_reciprocalWeilPoly]
    rw [hgoal_map, ← reciprocalWeilPoly_charpoly_eq_C_mul_charpoly_smul_inv ((q : ℂ) ^ n)
        (C₀ ^ n) hCn_det (pow_ne_zero n hqC),
      hinv_pow, hinv_pow_char, hCn_char, Polynomial.map_mul, map_C, eq_intCast,
      Int.cast_pow, Int.cast_pow]

/-- Weil-polynomial closure under `frobeniusBaseChangePoly`: if `P : Polynomial ℤ` is a `q`-Weil
polynomial of genus `g`, then `frobeniusBaseChangePoly P n` is a `(q ^ n)`-Weil polynomial of
genus `g` for every `n : ℕ`. -/
theorem isWeilPolynomial_frobeniusBaseChangePoly {q g : ℕ} {P : Polynomial ℤ}
    (hP : P.IsWeilPolynomial q g) (n : ℕ) :
    (frobeniusBaseChangePoly P n).IsWeilPolynomial (q ^ n) g := by
  have hqZ : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hP.pos.ne'
  rw [isWeilPolynomial_iff]
  refine ⟨pow_pos hP.pos n, ?_, fun z hz ↦ ?_⟩
  · simpa [Nat.cast_pow] using isQReciprocalPoly_frobeniusBaseChangePoly hP.isQReciprocalPoly hqZ n
  · have hmap := frobeniusBaseChangePoly_map_eq_prod_aroots
      (Ω := ℂ) (hP.isQReciprocalPoly.monic.map (algebraMap ℤ ℂ)) n
    rw [Algebra.algebraMap_self, Polynomial.map_id,
      ← map_frobeniusBaseChangePoly (algebraMap ℤ ℂ) hP.isQReciprocalPoly.monic n] at hmap
    have hev : ((frobeniusBaseChangePoly P n).map (algebraMap ℤ ℂ)).eval z = 0 := by
      rwa [← eval₂_eq_eval_map, ← aeval_def]
    rw [hmap, eval_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff,
      Multiset.mem_map] at hev
    obtain ⟨w, hw, hwz⟩ := hev
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hw
    have hz_eq : z = α ^ n := sub_eq_zero.mp (by simpa using hwz)
    rw [aroots_def, Polynomial.map_map] at hα
    have hα_root : aeval α P = 0 := by
      rw [Algebra.algebraMap_self, RingHom.id_comp] at hα
      have hm := (mem_roots (hP.isQReciprocalPoly.monic.map (algebraMap ℤ ℂ)).ne_zero).mp hα
      rwa [IsRoot.def, ← eval₂_eq_eval_map] at hm
    rw [hz_eq, map_pow, hP.normSq_eq hα_root, Nat.cast_pow]

end FrobeniusBaseChangePoly

section TateWaterhouseCommutativity

private lemma isMulCommutative_pi_iff {ι : Type*} {M : ι → Type*} [∀ i, MulOneClass (M i)] :
    IsMulCommutative (∀ i, M i) ↔ ∀ i, IsMulCommutative (M i) := by
  classical
  refine ⟨fun h i ↦ ⟨⟨fun x y ↦ ?_⟩⟩,
    fun h ↦ ⟨⟨fun f g ↦ funext fun i ↦ by have := h i; exact mul_comm' (f i) (g i)⟩⟩⟩
  have hEq := congr_fun (mul_comm' (Function.update (1 : ∀ j, M j) i x)
    (Function.update (1 : ∀ j, M j) i y)) i
  simpa using hEq

private lemma isMulCommutative_matrix_iff_of_nonempty {κ : Type*} [Fintype κ] [Nonempty κ]
    {D : Type*} [Semiring D] [Nontrivial D] :
    IsMulCommutative (Matrix κ κ D) ↔ IsMulCommutative D ∧ Subsingleton κ := by
  classical
  refine ⟨fun _ ↦ ⟨⟨⟨fun x y ↦ ?_⟩⟩, ⟨fun a b ↦ ?_⟩⟩,
    fun ⟨hD, _⟩ ↦ ⟨⟨fun M N ↦ ?_⟩⟩⟩
  · obtain ⟨i0⟩ := ‹Nonempty κ›
    simpa [Matrix.diagonal_mul_diagonal] using congr_fun (congr_fun
      (mul_comm' (Matrix.diagonal (n := κ) fun _ ↦ x) (Matrix.diagonal fun _ ↦ y)) i0) i0
  · by_contra hab
    have hEq := congr_fun (congr_fun
      (mul_comm' (Matrix.single a b (1 : D)) (Matrix.single b a (1 : D))) a) a
    simp only [Matrix.single_mul_single_same, mul_one] at hEq
    simp [Matrix.single, Ne.symm hab] at hEq
  · ext a b
    simp only [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun c _ ↦ by
      rw [Subsingleton.elim b a, Subsingleton.elim c a]
      exact mul_comm' (M a a) (N a a)

/-- **Tate–Waterhouse commutativity criterion:** for positive multiplicities `m i > 0` and
nontrivial semirings `D i`, the product matrix algebra
`∀ i : ι, Matrix (Fin (m i)) (Fin (m i)) (D i)` is commutative if and only if every factor `D i`
is commutative and every multiplicity satisfies `m i = 1`. -/
theorem isMulCommutative_pi_matrix_fin_iff_eq_one {ι : Type*}
    {m : ι → ℕ} (hm : ∀ i, 0 < m i)
    {D : ι → Type*} [∀ i, Semiring (D i)] [∀ i, Nontrivial (D i)] :
    IsMulCommutative (∀ i, Matrix (Fin (m i)) (Fin (m i)) (D i)) ↔
      (∀ i, IsMulCommutative (D i)) ∧ ∀ i, m i = 1 := by
  have _ : ∀ i, Nonempty (Fin (m i)) := fun i ↦ ⟨⟨0, hm i⟩⟩
  rw [isMulCommutative_pi_iff, ← forall_and]
  refine forall_congr' fun i ↦ ?_
  rw [isMulCommutative_matrix_iff_of_nonempty, Fin.subsingleton_iff_le_one]
  exact and_congr_right' ⟨fun hle ↦ Nat.le_antisymm hle (hm i), fun heq ↦ heq.le⟩

end TateWaterhouseCommutativity

/-! ### Minimal-polynomial and Weil-polynomial bridges (standard Lean axioms) -/

section HondaTatePureBridges

private lemma irreducible_X_sq_add_C_natCast {q : ℕ} (hq : 0 < q) :
    Irreducible (Polynomial.X ^ 2 + Polynomial.C (q : ℚ)) := by
  let P : Polynomial ℚ := Polynomial.X ^ 2 + Polynomial.C (q : ℚ)
  have hlt : (Polynomial.C (q : ℚ)).degree < (Polynomial.X ^ 2 : Polynomial ℚ).degree :=
    lt_of_le_of_lt Polynomial.degree_C_le (by simp)
  have hdeg : P.degree = 2 := by
    dsimp only [P]
    rw [Polynomial.degree_add_eq_left_of_degree_lt hlt]
    simp
  have hnatDeg : P.natDegree = 2 := Polynomial.natDegree_eq_of_degree_eq_some hdeg
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [hnatDeg]; decide) fun r hr ↦ ?_
  have hr' : r ^ 2 + (q : ℚ) = 0 := by simpa [P, Polynomial.IsRoot] using hr
  have hq' : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
  nlinarith [sq_nonneg r]

/-- Under standard Lean axioms, minimal-polynomial package for any Weil `q`-number `π`: `minpoly ℚ
π` is monic,
irreducible, of positive degree, has all complex roots on the circle `‖z‖ = √q`, has nonzero
constant term, and lifts to a monic polynomial in `ℤ[X]`. -/
theorem minpoly_properties_of_isWeilNumber {q : ℕ} {π : AlgebraicClosure ℚ}
    (hπ : IsWeilNumber q π) :
    (minpoly ℚ π).Monic ∧
    Irreducible (minpoly ℚ π) ∧
    0 < (minpoly ℚ π).natDegree ∧
    (∀ z : ℂ, Polynomial.aeval z (minpoly ℚ π) = 0 → ‖z‖ = Real.sqrt (q : ℝ)) ∧
    (minpoly ℚ π).eval 0 ≠ 0 ∧
    ∃ P : Polynomial ℤ, P.Monic ∧ P.map (algebraMap ℤ ℚ) = minpoly ℚ π := by
  obtain ⟨hq, hint, hroot⟩ := (isWeilNumber_iff q π).mp hπ
  have hqInt : IsIntegral ℚ π := Algebra.IsIntegral.isIntegral π
  refine ⟨minpoly.monic hqInt, minpoly.irreducible hqInt, minpoly.natDegree_pos hqInt, hroot, ?_,
    ⟨minpoly ℤ π, minpoly.monic hint,
      (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint).symm⟩⟩
  intro h0
  have hae : Polynomial.aeval (0 : ℂ) (minpoly ℚ π) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero,
      h0, map_zero]
  have hnorm := hroot 0 hae
  have hpos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)
  rw [norm_zero] at hnorm
  linarith

/-- Under standard Lean axioms, algebraic-root extraction for `q`-Weil polynomials: every
positive-genus `q`-Weil
polynomial `P ∈ ℤ[X]` has a root `π : AlgebraicClosure ℚ` which is a Weil `q`-number with
`minpoly ℚ π ∣ P.map (algebraMap ℤ ℚ)`. -/
theorem exists_isWeilNumber_minpoly_dvd_of_isWeilPolynomial {q g : ℕ} (hg : 0 < g)
    {P : Polynomial ℤ} (hP : P.IsWeilPolynomial q g) :
    ∃ π : AlgebraicClosure ℚ,
      IsWeilNumber q π ∧ minpoly ℚ π ∣ P.map (algebraMap ℤ ℚ) := by
  let Pbar : Polynomial (AlgebraicClosure ℚ) := P.map (algebraMap ℤ (AlgebraicClosure ℚ))
  have hmon : Pbar.Monic := hP.isQReciprocalPoly.monic.map _
  have hdeg : Pbar.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero,
      hP.isQReciprocalPoly.monic.natDegree_map _, hP.isQReciprocalPoly.natDegree_eq]
    exact_mod_cast (by omega : 2 * g ≠ 0)
  obtain ⟨π, hπ_root⟩ := IsAlgClosed.exists_root Pbar hdeg
  have hπ_aeval : Polynomial.aeval π P = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact hπ_root
  refine ⟨π, isWeilNumber_of_isWeilPolynomial_root hP hπ_aeval,
    minpoly.dvd ℚ π (by rwa [Polynomial.aeval_map_algebraMap])⟩

/-- Under standard Lean axioms, supersingular Weil-number witness: for every positive integer `q >
0`, there exists a
Weil `q`-number `π` with `minpoly ℚ π = X² + q`. -/
theorem exists_isWeilNumber_minpoly_eq_X_sq_add {q : ℕ} (hq : 0 < q) :
    ∃ π : AlgebraicClosure ℚ,
      IsWeilNumber q π ∧ minpoly ℚ π = Polynomial.X ^ 2 + Polynomial.C (q : ℚ) := by
  let P : Polynomial ℤ := Polynomial.X ^ (2 * 1) + Polynomial.C ((q : ℤ) ^ 1)
  have hP : P.IsWeilPolynomial q 1 := Polynomial.isWeilPolynomial_X_pow_add_C_pow hq one_pos
  obtain ⟨π, hπ, hdvd⟩ := exists_isWeilNumber_minpoly_dvd_of_isWeilPolynomial one_pos hP
  have hmap : P.map (algebraMap ℤ ℚ) = Polynomial.X ^ 2 + Polynomial.C (q : ℚ) := by simp [P]
  rw [hmap] at hdvd
  have hprops := minpoly_properties_of_isWeilNumber hπ
  have hmon : (Polynomial.X ^ 2 + Polynomial.C (q : ℚ) : Polynomial ℚ).Monic :=
    (Polynomial.monic_X_pow 2).add_of_left (lt_of_le_of_lt Polynomial.degree_C_le (by simp))
  exact ⟨π, hπ, Polynomial.eq_of_monic_of_associated hprops.1 hmon
    (hprops.2.1.associated_of_dvd (irreducible_X_sq_add_C_natCast hq) hdvd)⟩

/-- Under standard Lean axioms, prime-field specialization of the supersingular polynomial `X² +
Nat.card (ZMod p)`. -/
theorem frobeniusMinpoly_eq_X_sq_add_prime_iff (p : ℕ) [Fact p.Prime]
    (A : AbelianVariety (ZMod p)) :
    frobeniusMinpoly A = Polynomial.X ^ 2 + Polynomial.C (Nat.card (ZMod p) : ℚ) ↔
      frobeniusMinpoly A = Polynomial.X ^ 2 + Polynomial.C (p : ℚ) := by
  rw [Nat.card_eq_fintype_card, ZMod.card]

end HondaTatePureBridges

end

end PaperLib.AlgebraicGeometry.AbelianVariety

end
