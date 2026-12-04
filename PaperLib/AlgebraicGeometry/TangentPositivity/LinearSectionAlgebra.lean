module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import PaperLib.AlgebraicGeometry.TangentPositivity.ConeElimination
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Zero
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Algebraic Linear Section Lemma for Non-Degenerate Projective Varieties

This module proves the purely algebraic heart of the linear-section dimension bound for
non-degenerate irreducible projective varieties over an algebraically closed field $K$:

Given a homogeneous prime ideal $I \subset K[X_0, \dots, X_k]$ with $I_1 = 0$, quotient Krull
dimension $\dim(K[X_0, \dots, X_k] / I) = r + 1$ ($0 \le r \le k$), and a homogeneous polynomial
$H \notin I$, there exist $r$ linear forms $\ell_0, \dots, \ell_{r-1} \in K[X_0, \dots, X_k]_1$ and
$k - r + 1$ pairwise non-proportional nonzero vectors $v_0, \dots, v_{k-r} \in K^{k+1}$ lying in
$V(I) \cap V(\ell_0, \dots, \ell_{r-1}) \setminus V(H)$, such that every homogeneous prime
$P \supseteq I + (\ell_0, \dots, \ell_{r-1})$ avoiding $(X_0, \dots, X_k)$ satisfies $H \notin P$
and $\dim(K[X_0, \dots, X_k] / P) = 1$.

The proof inducts on the codimension $d = k - r$ using the cone-elimination and coordinate-change
helpers from `ConeElimination`.

## Main declarations

- `AlgebraicGeometry.exists_linear_section_avoiding_homogeneous`: existence of the $r$ linear forms
  and $k - r + 1$ pairwise non-proportional points avoiding $V(H)$ with the $1$-dimensionality
  property on all relevant homogeneous primes.
-/

public section

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicGeometry

section LinearSectionHelpers

variable {K : Type u} [Field K]

/-- If `P` is the kernel of a surjective `K`-algebra homomorphism `K[X_0, ..., X_k] → K[T]`, then
`ringKrullDim (K[X_0, ..., X_k] / P) = 1`. -/
private lemma ringKrullDim_quotient_eq_one_of_ker_poly {k : ℕ}
    {P : Ideal (MvPolynomial (Fin (k + 1)) K)}
    (φ : MvPolynomial (Fin (k + 1)) K →ₐ[K] Polynomial K)
    (hsurj : Function.Surjective φ) (hker : P = RingHom.ker φ.toRingHom) :
    ringKrullDim (MvPolynomial (Fin (k + 1)) K ⧸ P) = (1 : WithBot ℕ∞) := by
  subst hker
  let e : (MvPolynomial (Fin (k + 1)) K ⧸ RingHom.ker φ.toRingHom) ≃+* Polynomial K :=
    RingHom.quotientKerEquivOfSurjective hsurj
  rw [ringKrullDim_eq_of_ringEquiv e, Polynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field, zero_add]

/-- Scaling the evaluation point scales a degree-`d` homogeneous polynomial by `r ^ d`. -/
private lemma eval_smul_of_isHomogeneous {k d : ℕ} {f : MvPolynomial (Fin (k + 1)) K}
    (hf : f.IsHomogeneous d) (r : K) (v : Fin (k + 1) → K) :
    MvPolynomial.eval (r • v) f = r ^ d * MvPolynomial.eval v f := by
  rw [f.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  have hdeg : ∑ i ∈ e.support, e i = d := by
    have h := hf (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  have hprod : (e.prod fun i n ↦ (r • v) i ^ n) = r ^ d * (e.prod fun i n ↦ v i ^ n) := by
    simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]; ring

/-- Every homogeneous polynomial of degree `1` belongs to any ideal containing all variables. -/
private lemma mem_of_isHomogeneous_one_of_forall_X_mem {k : ℕ}
    {P : Ideal (MvPolynomial (Fin (k + 1)) K)} (hX : ∀ i : Fin (k + 1), MvPolynomial.X i ∈ P)
    {f : MvPolynomial (Fin (k + 1)) K} (hf : f.IsHomogeneous 1) : f ∈ P := by
  classical
  rw [f.as_sum]
  refine Ideal.sum_mem _ fun d hd ↦ ?_
  have hd_ne : d ≠ 0 := by
    intro h0
    have h1 := hf (MvPolynomial.mem_support_iff.mp hd)
    simp [h0] at h1
  obtain ⟨i, hi⟩ : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hd_ne
  have hdi_pos : 1 ≤ d i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  rw [MvPolynomial.monomial_eq, Finsupp.prod, ← Finset.mul_prod_erase d.support _ hi,
    show d i = (d i - 1) + 1 by omega, pow_succ]
  have heq : MvPolynomial.C (f.coeff d) * (MvPolynomial.X i ^ (d i - 1) * MvPolynomial.X i *
      ∏ x ∈ d.support.erase i, MvPolynomial.X x ^ d x) =
      (MvPolynomial.C (f.coeff d) * MvPolynomial.X i ^ (d i - 1) *
        ∏ x ∈ d.support.erase i, MvPolynomial.X x ^ d x) * MvPolynomial.X i := by ring
  rw [heq]
  exact P.mul_mem_left _ (hX i)

/-- Pull back a homogeneous ideal along a degree-preserving `K`-algebra equivalence. -/
private noncomputable def homogeneousIdealComapEquiv {k : ℕ}
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K))
    (Ψ : MvPolynomial (Fin (k + 1)) K ≃ₐ[K] MvPolynomial (Fin (k + 1)) K)
    (hΨ_symm_hom : ∀ m f, f.IsHomogeneous m → (Ψ.symm f).IsHomogeneous m) :
    HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) :=
  ⟨J.toIdeal.comap Ψ.symm.toRingHom, by
    intro m f hf
    have hdec : (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) f m :
        MvPolynomial (Fin (k + 1)) K) = MvPolynomial.homogeneousComponent m f :=
      MvPolynomial.decomposition.decompose'_apply f m
    rw [hdec]
    change Ψ.symm (MvPolynomial.homogeneousComponent m f) ∈ J.toIdeal
    have hcomp_symm : Ψ.symm (MvPolynomial.homogeneousComponent m f) =
        MvPolynomial.homogeneousComponent m (Ψ.symm f) := by
      have hsum := congrArg (MvPolynomial.homogeneousComponent m)
        (congrArg Ψ.symm (MvPolynomial.sum_homogeneousComponent f))
      rw [map_sum, map_sum] at hsum
      rw [← hsum]
      by_cases hlt : m < f.totalDegree + 1
      · rw [Finset.sum_eq_single m]
        · exact (MvPolynomial.homogeneousComponent_eq_self
            (hΨ_symm_hom m _ (MvPolynomial.homogeneousComponent_isHomogeneous m f))).symm
        · intro j _ hne
          rw [MvPolynomial.homogeneousComponent_of_mem
            (hΨ_symm_hom j _ (MvPolynomial.homogeneousComponent_isHomogeneous j f))]
          have hne' : m ≠ j := Ne.symm hne
          simp only [hne', ↓reduceIte]
        · intro hnot; exact (hnot (Finset.mem_range.mpr hlt)).elim
      · rw [MvPolynomial.homogeneousComponent_eq_zero m f (by omega), map_zero]
        symm
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj' := Finset.mem_range.mp hj
        rw [MvPolynomial.homogeneousComponent_of_mem
          (hΨ_symm_hom j _ (MvPolynomial.homogeneousComponent_isHomogeneous j f))]
        have hne' : m ≠ j := by omega
        simp only [hne', ↓reduceIte]
    rw [hcomp_symm]
    exact MvPolynomial.homogeneousComponent_mem_of_mem J.is_homogeneous' hf m⟩

/-- Pull back a homogeneous ideal in `k + 1` variables along `rename Fin.succ`. -/
private noncomputable def homogeneousIdealComapSucc {k : ℕ}
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K)) :
    HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin k) K) :=
  ⟨J.toIdeal.comap (MvPolynomial.rename (R := K) Fin.succ).toRingHom, by
    intro m p hp
    have hdec : (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin k) K) p m :
        MvPolynomial (Fin k) K) = MvPolynomial.homogeneousComponent m p :=
      MvPolynomial.decomposition.decompose'_apply p m
    rw [hdec]
    change MvPolynomial.rename Fin.succ (MvPolynomial.homogeneousComponent m p) ∈ J.toIdeal
    rw [MvPolynomial.rename_homogeneousComponent]
    exact MvPolynomial.homogeneousComponent_mem_of_mem J.is_homogeneous' hp m⟩

/-- If a homogeneous prime `P` avoids `X 0` and contains `X (j + 1) - C (w (j + 1)) * X 0` for all
`j` (where `w 0 = 1`), then `P` avoids any homogeneous `H` with `eval w H ≠ 0` and its quotient has
Krull dimension `1`. -/
private lemma avoid_and_dim_one_of_eval_line {k : ℕ}
    (P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K))
    [P.toIdeal.IsPrime]
    (w : Fin (k + 1) → K) (hw0 : w 0 = 1)
    (hX0_notP : MvPolynomial.X (0 : Fin (k + 1)) ∉ P.toIdeal)
    (hline : ∀ j : Fin k,
      MvPolynomial.X j.succ - MvPolynomial.C (w j.succ) * MvPolynomial.X 0 ∈ P.toIdeal)
    {dH : ℕ} {H : MvPolynomial (Fin (k + 1)) K}
    (hH_hom : H.IsHomogeneous dH) (hwH : MvPolynomial.eval w H ≠ 0) :
    H ∉ P.toIdeal ∧
      ringKrullDim (MvPolynomial (Fin (k + 1)) K ⧸ P.toIdeal) = (1 : WithBot ℕ∞) := by
  let ψ : MvPolynomial (Fin (k + 1)) K →ₐ[K] MvPolynomial (Fin (k + 1)) K :=
    MvPolynomial.aeval (fun i ↦ MvPolynomial.C (w i) * MvPolynomial.X 0)
  have hψ_mod : ∀ p, p - ψ p ∈ P.toIdeal := by
    intro p
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    have hcomp : (Ideal.Quotient.mkₐ K P.toIdeal).comp ψ = Ideal.Quotient.mkₐ K P.toIdeal := by
      apply MvPolynomial.algHom_ext
      intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [ψ, hw0]
      · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, ψ, MvPolynomial.aeval_X]
        symm
        rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        exact hline j
    exact (congrArg (fun g : MvPolynomial (Fin (k + 1)) K →ₐ[K] _ ↦ g p) hcomp).symm
  have hH_notP : H ∉ P.toIdeal := by
    intro hHP
    have hψH : ψ H ∈ P.toIdeal := by
      have := P.toIdeal.sub_mem hHP (hψ_mod H)
      simpa using this
    rw [show ψ H = MvPolynomial.C (MvPolynomial.eval w H) * MvPolynomial.X 0 ^ dH from
      aeval_smul_X_zero_of_isHomogeneous w hH_hom] at hψH
    have hXpow : MvPolynomial.X (0 : Fin (k + 1)) ^ dH ∈ P.toIdeal := by
      have hmul := P.toIdeal.mul_mem_left (MvPolynomial.C (MvPolynomial.eval w H)⁻¹) hψH
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hwH, map_one, one_mul] at hmul
    rcases dH with _ | dH'
    · exact Ideal.IsPrime.ne_top inferInstance (Ideal.eq_top_of_isUnit_mem _ hXpow isUnit_one)
    · exact hX0_notP (Ideal.IsPrime.mem_of_pow_mem inferInstance (dH' + 1) hXpow)
  let φ : MvPolynomial (Fin (k + 1)) K →ₐ[K] Polynomial K :=
    MvPolynomial.aeval (fun i ↦ Polynomial.C (w i) * Polynomial.X)
  have hφ_surj : Function.Surjective φ := by
    intro q
    refine ⟨Polynomial.aeval (MvPolynomial.X (0 : Fin (k + 1))) q, ?_⟩
    have hcomp : φ.comp (Polynomial.aeval (MvPolynomial.X (0 : Fin (k + 1)))) = AlgHom.id K _ := by
      apply Polynomial.algHom_ext
      simp [φ, hw0]
    exact congrArg (fun g : Polynomial K →ₐ[K] Polynomial K ↦ g q) hcomp
  have hP_ker : P.toIdeal = RingHom.ker φ.toRingHom := by
    ext p
    constructor
    · intro hp
      change φ p = 0
      rw [← MvPolynomial.sum_homogeneousComponent p, map_sum]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hpm := MvPolynomial.homogeneousComponent_mem_of_mem P.is_homogeneous' hp m
      have hψm : ψ (MvPolynomial.homogeneousComponent m p) ∈ P.toIdeal := by
        have := P.toIdeal.sub_mem hpm (hψ_mod (MvPolynomial.homogeneousComponent m p))
        simpa using this
      rw [show ψ (MvPolynomial.homogeneousComponent m p) =
          MvPolynomial.C (MvPolynomial.eval w (MvPolynomial.homogeneousComponent m p)) *
            MvPolynomial.X 0 ^ m from aeval_smul_X_zero_of_isHomogeneous w
              (MvPolynomial.homogeneousComponent_isHomogeneous m p)] at hψm
      have hcoeff0 : MvPolynomial.eval w (MvPolynomial.homogeneousComponent m p) = 0 := by
        by_contra hne
        have hXpow : MvPolynomial.X (0 : Fin (k + 1)) ^ m ∈ P.toIdeal := by
          have hmul := P.toIdeal.mul_mem_left
            (MvPolynomial.C (MvPolynomial.eval w (MvPolynomial.homogeneousComponent m p))⁻¹) hψm
          rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul] at hmul
        rcases m with _ | m'
        · exact Ideal.IsPrime.ne_top inferInstance (Ideal.eq_top_of_isUnit_mem _ hXpow isUnit_one)
        · exact hX0_notP (Ideal.IsPrime.mem_of_pow_mem inferInstance (m' + 1) hXpow)
      have hφ_comp : φ = (MvPolynomial.aeval (fun _ : Fin (k + 1) ↦ Polynomial.X)).comp ψ := by
        apply MvPolynomial.algHom_ext
        intro i
        simp [φ, ψ]
      have h1 := congrArg (fun g : MvPolynomial (Fin (k + 1)) K →ₐ[K] Polynomial K ↦
        g (MvPolynomial.homogeneousComponent m p)) hφ_comp
      rw [h1, AlgHom.comp_apply, show ψ (MvPolynomial.homogeneousComponent m p) =
          MvPolynomial.C (MvPolynomial.eval w (MvPolynomial.homogeneousComponent m p)) *
            MvPolynomial.X 0 ^ m from aeval_smul_X_zero_of_isHomogeneous w
              (MvPolynomial.homogeneousComponent_isHomogeneous m p),
        hcoeff0, map_zero, zero_mul, map_zero]
    · intro hker
      change φ p = 0 at hker
      have hψ_comp : ψ = (Polynomial.aeval (MvPolynomial.X (0 : Fin (k + 1)))).comp φ := by
        apply MvPolynomial.algHom_ext
        intro i
        simp [φ, ψ]
      have hψ0 : ψ p = 0 := by
        rw [congrArg (fun g : MvPolynomial (Fin (k + 1)) K →ₐ[K] _ ↦ g p) hψ_comp,
          AlgHom.comp_apply, hker, map_zero]
      have hsub := hψ_mod p
      rwa [hψ0, sub_zero] at hsub
  exact ⟨hH_notP, ringKrullDim_quotient_eq_one_of_ker_poly φ hφ_surj hP_ker⟩

end LinearSectionHelpers

section MainLinearSection

variable {K : Type u} [Field K] [IsAlgClosed K]

/-- **Algebraic Linear Section Theorem**: given a homogeneous prime `I ⊂ K[X_0, ..., X_k]` with
`I_1 = 0`, quotient Krull dimension `r + 1` (`r ≤ k`), and homogeneous `H ∉ I`, there exist `r`
linear forms `ℓ_0, ..., ℓ_{r-1}` and `k - r + 1` pairwise non-proportional nonzero vectors
`v_0, ..., v_{k-r} ∈ V(I) ∩ V(ℓ) \ V(H)` such that every homogeneous prime `P ≥ I + (ℓ)` not
containing all variables avoids `H` and has `ringKrullDim (K[X] / P) = 1`. -/
theorem exists_linear_section_avoiding_homogeneous :
    ∀ (d : ℕ) {k r : ℕ} (_hdr : k - r = d) (_hrk : r ≤ k)
      (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K))
      [I.toIdeal.IsPrime]
      (_hI1 : ∀ p ∈ MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K 1, p ∈ I.toIdeal → p = 0)
      (_hdim : ringKrullDim (MvPolynomial (Fin (k + 1)) K ⧸ I.toIdeal) =
        ((r + 1 : ℕ) : WithBot ℕ∞))
      {dH : ℕ} {H : MvPolynomial (Fin (k + 1)) K}
      (_hH_hom : H.IsHomogeneous dH) (_hHI : H ∉ I.toIdeal),
      ∃ (ℓ : Fin r → MvPolynomial (Fin (k + 1)) K)
        (v : Fin (k - r + 1) → (Fin (k + 1) → K)),
        (∀ j, (ℓ j).IsHomogeneous 1) ∧
        (∀ a, v a ≠ 0) ∧
        (∀ a, ∀ f ∈ I.toIdeal, MvPolynomial.eval (v a) f = 0) ∧
        (∀ a, MvPolynomial.eval (v a) H ≠ 0) ∧
        (∀ a j, MvPolynomial.eval (v a) (ℓ j) = 0) ∧
        (∀ a b, a ≠ b → ∀ c : K, v a ≠ c • v b) ∧
        (∀ (P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K))
            [P.toIdeal.IsPrime],
          I.toIdeal ≤ P.toIdeal → (∀ j, ℓ j ∈ P.toIdeal) →
          (∃ i : Fin (k + 1), MvPolynomial.X i ∉ P.toIdeal) →
          H ∉ P.toIdeal ∧
            ringKrullDim (MvPolynomial (Fin (k + 1)) K ⧸ P.toIdeal) = (1 : WithBot ℕ∞)) := by
  intro d
  induction d with
  | zero =>
    intro k r hdr hrk I _ hI1 hdim dH H hH_hom hHI
    have hr_eq : r = k := by omega
    subst r
    have hI_bot : I.toIdeal = ⊥ := by
      have hdimI := Ideal.height_add_ringKrullDim_quotient_of_finiteType K I.toIdeal
      have hfull : ringKrullDim (MvPolynomial (Fin (k + 1)) K) = ((k + 1 : ℕ) : WithBot ℕ∞) := by
        rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
          ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin]
      rw [hdim, hfull] at hdimI
      have hht0 : I.toIdeal.height = 0 := by
        cases hval : I.toIdeal.height with
        | top =>
          rw [hval] at hdimI
          have htop : (⊤ : ℕ∞) + ((k + 1 : ℕ) : ℕ∞) = ((k + 1 : ℕ) : ℕ∞) := by exact_mod_cast hdimI
          rw [top_add] at htop
          exact absurd htop (ENat.top_ne_natCast (k + 1))
        | coe m =>
          rw [hval] at hdimI
          have hm : m + (k + 1) = k + 1 := by exact_mod_cast hdimI
          exact_mod_cast (by omega : m = 0)
      have _ : (⊥ : Ideal (MvPolynomial (Fin (k + 1)) K)).IsPrime := Ideal.isPrime_bot
      have _ : (⊥ : Ideal (MvPolynomial (Fin (k + 1)) K)).FiniteHeight :=
        (⊥ : Ideal (MvPolynomial (Fin (k + 1)) K)).finiteHeight_iff.mpr (Or.inr (by simp))
      exact ((⊥ : Ideal (MvPolynomial (Fin (k + 1)) K)).eq_of_le_of_height_le bot_le
        (by simp [hht0])).symm
    have hXH_ne : MvPolynomial.X (0 : Fin (k + 1)) * H ≠ 0 :=
      mul_ne_zero (MvPolynomial.X_ne_zero 0) fun h0 ↦ hHI (h0 ▸ zero_mem _)
    obtain ⟨ev, hev_ne⟩ :=
      TauCeti.exists_algHom_apply_ne_zero_of_ne_zero (k := K) (K := K) hXH_ne
    let v₀ : Fin (k + 1) → K := fun i ↦ ev (MvPolynomial.X i)
    have hev_eq : ∀ f, MvPolynomial.eval v₀ f = ev f := fun f ↦
      RingHom.congr_fun (MvPolynomial.ringHom_ext (fun r ↦ by simp) (fun i ↦ by simp [v₀])) f
    have hv₀_0 : v₀ 0 ≠ 0 := by
      intro h0
      rw [map_mul, show ev (MvPolynomial.X 0) = v₀ 0 from rfl, h0, zero_mul] at hev_ne
      exact hev_ne rfl
    have hv₀_H : MvPolynomial.eval v₀ H ≠ 0 := by
      rw [hev_eq]
      intro h0
      rw [map_mul, h0, mul_zero] at hev_ne
      exact hev_ne rfl
    let ℓ : Fin k → MvPolynomial (Fin (k + 1)) K := fun j ↦
      MvPolynomial.C (v₀ 0) * MvPolynomial.X j.succ -
        MvPolynomial.C (v₀ j.succ) * MvPolynomial.X 0
    refine ⟨ℓ, fun _ ↦ v₀, ?_, fun _ h0 ↦ hv₀_0 (congrFun h0 0), ?_, fun _ ↦ hv₀_H, ?_, ?_, ?_⟩
    · intro j
      refine MvPolynomial.IsHomogeneous.sub ?_ ?_
      · simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin (k + 1)) (v₀ 0)).mul
          (MvPolynomial.isHomogeneous_X K j.succ)
      · simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin (k + 1)) (v₀ j.succ)).mul
          (MvPolynomial.isHomogeneous_X K 0)
    · intro _ f hf
      rw [hI_bot] at hf
      rw [show f = 0 from hf, map_zero]
    · intro _ j; simp [ℓ, mul_comm]
    · intro a b hab; exact (hab (Fin.ext (by omega))).elim
    · intro P _ _ hℓP ⟨i_nv, hi_nv⟩
      have hX0_notP : MvPolynomial.X (0 : Fin (k + 1)) ∉ P.toIdeal := by
        intro hX0
        apply hi_nv
        refine Fin.cases hX0 (fun j ↦ ?_) i_nv
        have h1 : MvPolynomial.C (v₀ 0) * MvPolynomial.X j.succ ∈ P.toIdeal := by
          have := P.toIdeal.add_mem (hℓP j)
            (P.toIdeal.mul_mem_left (MvPolynomial.C (v₀ j.succ)) hX0)
          simpa [ℓ] using this
        have h2 := P.toIdeal.mul_mem_left (MvPolynomial.C (v₀ 0)⁻¹) h1
        rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hv₀_0, map_one, one_mul] at h2
      let w : Fin (k + 1) → K := fun i ↦ v₀ i * (v₀ 0)⁻¹
      have hwH : MvPolynomial.eval w H ≠ 0 := by
        have hw_smul : w = (v₀ 0)⁻¹ • v₀ := by ext i; simp [w, mul_comm]
        rw [hw_smul, eval_smul_of_isHomogeneous hH_hom]
        exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hv₀_0)) hv₀_H
      refine avoid_and_dim_one_of_eval_line P w (mul_inv_cancel₀ hv₀_0) hX0_notP (fun j ↦ ?_)
        hH_hom hwH
      have hmul := P.toIdeal.mul_mem_left (MvPolynomial.C (v₀ 0)⁻¹) (hℓP j)
      have heq : MvPolynomial.C (v₀ 0)⁻¹ * ℓ j =
          MvPolynomial.X j.succ - MvPolynomial.C (w j.succ) * MvPolynomial.X 0 := by
        simp only [ℓ, w, mul_sub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hv₀_0, map_one,
          one_mul, mul_comm (v₀ 0)⁻¹]
      rwa [heq] at hmul
  | succ d ih =>
    intro k r hdr hrk I _ hI1 hdim dH H hH_hom hHI
    have hk_pos : 1 ≤ k := by omega
    have hI_ne_bot : I.toIdeal ≠ ⊥ := by
      intro hbot
      have h1 : ringKrullDim (MvPolynomial (Fin (k + 1)) K ⧸ I.toIdeal) =
          ((k + 1 : ℕ) : WithBot ℕ∞) := by
        rw [hbot, ringKrullDim_eq_of_ringEquiv
          (AlgEquiv.quotientBot K (MvPolynomial (Fin (k + 1)) K)).toRingEquiv,
          MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
          ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin]
      rw [hdim] at h1
      have h2 : r + 1 = k + 1 := by exact_mod_cast h1
      omega
    obtain ⟨v, w₀, t₀, G, hv_ne, hv_I, hv_H, hw₀_I, hG_mem, hG_ne⟩ :=
      exists_nonConeVertex_of_ne_bot I hI1 hI_ne_bot hHI
    obtain ⟨Ψ, S, hΨ_eval, hΨ_hom, hΨ_symm_hom, hS_e0⟩ := exists_coordChange_to_e0 v hv_ne
    let It := homogeneousIdealComapEquiv I Ψ hΨ_symm_hom
    have _ : It.toIdeal.IsPrime := Ideal.IsPrime.comap Ψ.symm.toRingHom
    let Ht : MvPolynomial (Fin (k + 1)) K := Ψ H
    have hHt_hom : Ht.IsHomogeneous dH := hΨ_hom dH H hH_hom
    have hHt_notIt : Ht ∉ It.toIdeal := by
      change Ψ.symm (Ψ H) ∉ I.toIdeal
      rwa [AlgEquiv.symm_apply_apply]
    have hIt_dim : ringKrullDim (MvPolynomial (Fin (k + 1)) K ⧸ It.toIdeal) =
        ((r + 1 : ℕ) : WithBot ℕ∞) := by
      let eQ : (MvPolynomial (Fin (k + 1)) K ⧸ I.toIdeal) ≃+*
          (MvPolynomial (Fin (k + 1)) K ⧸ It.toIdeal) :=
        Ideal.quotientEquiv I.toIdeal It.toIdeal Ψ.toRingEquiv (by
          refine le_antisymm (fun f hf ↦ ?_) (Ideal.map_le_iff_le_comap.mpr fun g hg ↦ ?_)
          · have h1 := Ideal.mem_map_of_mem (↑Ψ.toRingEquiv) (show Ψ.symm f ∈ I.toIdeal from hf)
            rwa [show Ψ.toRingEquiv (Ψ.symm f) = f from AlgEquiv.apply_symm_apply Ψ f] at h1
          · change Ψ.symm (Ψ g) ∈ I.toIdeal; rwa [AlgEquiv.symm_apply_apply])
      rw [← ringKrullDim_eq_of_ringEquiv eQ, hdim]
    let wt₀ : Fin (k + 1) → K := S.symm w₀
    let Gt : MvPolynomial (Fin (k + 1)) K := Ψ G
    have hwt₀_It : ∀ f ∈ It.toIdeal, MvPolynomial.eval wt₀ f = 0 := by
      intro f hf
      have hev := hΨ_eval wt₀ (Ψ.symm f)
      rw [AlgEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hev
      rw [hev]
      exact hw₀_I _ hf
    have hGt_mem : Gt ∈ It.toIdeal := by
      change Ψ.symm (Ψ G) ∈ I.toIdeal
      rwa [AlgEquiv.symm_apply_apply]
    have hGt_ne : MvPolynomial.eval (wt₀ + t₀ • Pi.single 0 1) Gt ≠ 0 := by
      rw [hΨ_eval, map_add, map_smul, LinearEquiv.apply_symm_apply, hS_e0]
      exact hG_ne
    obtain ⟨d₀, c, d_c, a₀, d_a, Q, hd₀_pos, hP_mem, hcd₀_hom, hcd₀_notI', hdim_I', ha₀_hom,
      ha₀_notI', hrel_a₀⟩ := exists_elim_relation It hHt_hom hHt_notIt hwt₀_It hGt_mem hGt_ne
    let ι : MvPolynomial (Fin k) K →ₐ[K] MvPolynomial (Fin (k + 1)) K :=
      MvPolynomial.rename Fin.succ
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    let I' := homogeneousIdealComapSucc It
    have _ : I'.toIdeal.IsPrime := Ideal.IsPrime.comap ι.toRingHom
    have hI'1 : ∀ p ∈ MvPolynomial.homogeneousSubmodule (Fin (k' + 1)) K 1,
        p ∈ I'.toIdeal → p = 0 := by
      intro p hp1 hpI'
      have hp1' := MvPolynomial.IsHomogeneous.rename_isHomogeneous (f := Fin.succ) hp1
      have hzero := hI1 _ (hΨ_symm_hom 1 _ hp1') hpI'
      have hι0 : ι p = 0 := Ψ.symm.injective (by rwa [map_zero])
      exact MvPolynomial.rename_injective Fin.succ (Fin.succ_injective (k' + 1))
        (by simpa [ι] using hι0)
    have hI'_dim : ringKrullDim (MvPolynomial (Fin (k' + 1)) K ⧸ I'.toIdeal) =
        ((r + 1 : ℕ) : WithBot ℕ∞) := hdim_I'.trans hIt_dim
    have hH'_notI' : c d₀ * a₀ ∉ I'.toIdeal := fun hmem ↦
      (Ideal.IsPrime.mem_or_mem inferInstance hmem).elim hcd₀_notI' ha₀_notI'
    obtain ⟨ℓ', w', hℓ'_hom, hw'_ne, hw'_I', hw'_H', hw'_ℓ', hw'_nprop, hcond'⟩ :=
      ih (k := k') (r := r) (by omega) (by omega) I' hI'1 hI'_dim (hcd₀_hom.mul ha₀_hom) hH'_notI'
    have hlift_ex : ∀ a : Fin (k' - r + 1),
        ∃ α : K, ∀ f ∈ It.toIdeal, MvPolynomial.eval (Fin.cons α (w' a)) f = 0 := fun a ↦
      exists_lift_point_of_leading_ne_zero It hd₀_pos c hP_mem (hw'_I' a) (fun h0 ↦
        hw'_H' a (by rw [map_mul, h0, zero_mul]))
    let xt_lift : Fin (k' - r + 1) → (Fin (k' + 2) → K) := fun a ↦
      Fin.cons (Classical.choose (hlift_ex a)) (w' a)
    have hxt_lift_It : ∀ a, ∀ f ∈ It.toIdeal, MvPolynomial.eval (xt_lift a) f = 0 := fun a ↦
      Classical.choose_spec (hlift_ex a)
    have hxt_lift_Ht : ∀ a, MvPolynomial.eval (xt_lift a) Ht ≠ 0 := by
      intro a h0
      have hrel := hxt_lift_It a _ hrel_a₀
      rw [map_add, map_mul, h0, zero_mul, add_zero] at hrel
      have ha₀_eq : MvPolynomial.eval (xt_lift a) (ι a₀) = MvPolynomial.eval (w' a) a₀ := by
        simp [ι, xt_lift, MvPolynomial.eval_rename]
      rw [ha₀_eq] at hrel
      exact hw'_H' a (by rw [map_mul, hrel, mul_zero])
    have hcard_eq : (k' - r + 1) + 1 = k' + 1 - r + 1 := by omega
    let xt : Fin (k' + 1 - r + 1) → (Fin (k' + 2) → K) := fun a ↦
      Fin.cons (α := fun _ ↦ (Fin (k' + 2) → K)) (Pi.single 0 (1 : K)) xt_lift
        (Fin.cast hcard_eq.symm a)
    let ℓt : Fin r → MvPolynomial (Fin (k' + 2)) K := fun j ↦ ι (ℓ' j)
    let ℓ : Fin r → MvPolynomial (Fin (k' + 2)) K := fun j ↦ Ψ.symm (ℓt j)
    let v_out : Fin (k' + 1 - r + 1) → (Fin (k' + 2) → K) := fun a ↦ S (xt a)
    have he0_It : ∀ f ∈ It.toIdeal, MvPolynomial.eval (Pi.single 0 (1 : K)) f = 0 := by
      intro f hf
      have hev := hΨ_eval (Pi.single 0 1) (Ψ.symm f)
      rw [AlgEquiv.apply_symm_apply, hS_e0] at hev
      rw [hev]
      exact hv_I _ hf
    have he0_Ht : MvPolynomial.eval (Pi.single 0 (1 : K)) Ht ≠ 0 := by
      rw [show Ht = Ψ H from rfl, hΨ_eval, hS_e0]
      exact hv_H
    have hℓ'_zero : ∀ j, MvPolynomial.eval (0 : Fin (k' + 1) → K) (ℓ' j) = 0 := fun j ↦ by
      have h0 : (0 : Fin (k' + 1) → K) = (0 : K) • (0 : Fin (k' + 1) → K) := by simp
      rw [h0, eval_smul_of_isHomogeneous (hℓ'_hom j)]
      simp
    refine ⟨ℓ, v_out, fun j ↦ hΨ_symm_hom 1 _
      (MvPolynomial.IsHomogeneous.rename_isHomogeneous (hℓ'_hom j)), ?_,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro a h0
      have hx0 : xt a = 0 := S.injective (by rwa [map_zero])
      dsimp only [xt] at hx0
      revert hx0
      refine Fin.cases ?_ (fun b ↦ ?_) (Fin.cast hcard_eq.symm a)
      · intro h1; have := congrFun h1 0; simp at this
      · intro h1; apply hw'_ne b; ext i; have := congrFun h1 i.succ; simpa [xt_lift] using this
    · intro a f hf
      have hfIt : Ψ f ∈ It.toIdeal := by
        change Ψ.symm (Ψ f) ∈ I.toIdeal
        rwa [AlgEquiv.symm_apply_apply]
      rw [show MvPolynomial.eval (v_out a) f = MvPolynomial.eval (xt a) (Ψ f) from
        (hΨ_eval (xt a) f).symm]
      dsimp only [xt]
      refine Fin.cases (he0_It _ hfIt) (fun b ↦ hxt_lift_It b _ hfIt) (Fin.cast hcard_eq.symm a)
    · intro a
      rw [show MvPolynomial.eval (v_out a) H = MvPolynomial.eval (xt a) Ht from
        (hΨ_eval (xt a) H).symm]
      dsimp only [xt]
      refine Fin.cases he0_Ht (fun b ↦ hxt_lift_Ht b) (Fin.cast hcard_eq.symm a)
    · intro a j
      have hev := hΨ_eval (xt a) (ℓ j)
      rw [show Ψ (ℓ j) = ℓt j from AlgEquiv.apply_symm_apply Ψ (ℓt j)] at hev
      rw [← hev]
      dsimp only [xt, ℓt]
      refine Fin.cases ?_ (fun b ↦ ?_) (Fin.cast hcard_eq.symm a)
      · rw [Fin.cons_zero]
        have hcomp : (Pi.single 0 (1 : K) : Fin (k' + 2) → K) ∘ Fin.succ = 0 := by ext i; simp
        rw [show MvPolynomial.eval (Pi.single 0 (1 : K)) (ι (ℓ' j)) =
            MvPolynomial.eval ((Pi.single 0 (1 : K) : Fin (k' + 2) → K) ∘ Fin.succ) (ℓ' j) from
          MvPolynomial.eval_rename _ _ _, hcomp, hℓ'_zero j]
      · simp [ι, xt_lift, MvPolynomial.eval_rename, hw'_ℓ' b j]
    · intro a b hab c hc
      have hS_eq : xt a = c • xt b := S.injective (by simpa [v_out, map_smul] using hc)
      have hcast_ne : Fin.cast hcard_eq.symm a ≠ Fin.cast hcard_eq.symm b := fun h ↦
        hab (Fin.cast_injective hcard_eq.symm h)
      dsimp only [xt] at hS_eq
      rcases Fin.eq_zero_or_eq_succ (Fin.cast hcard_eq.symm a) with ha0 | ⟨a', ha'⟩ <;>
        rcases Fin.eq_zero_or_eq_succ (Fin.cast hcard_eq.symm b) with hb0 | ⟨b', hb'⟩
      · exact hcast_ne (ha0.trans hb0.symm)
      · rw [ha0, hb'] at hS_eq
        by_cases hc0 : c = 0
        · rw [hc0, zero_smul] at hS_eq; have := congrFun hS_eq 0; simp at this
        · apply hw'_ne b'; ext i
          have := congrFun hS_eq i.succ
          simp only [Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul, xt_lift,
            Pi.single_eq_of_ne (Fin.succ_ne_zero i)] at this
          exact (mul_eq_zero.mp this.symm).resolve_left hc0
      · rw [ha', hb0] at hS_eq
        apply hw'_ne a'; ext i
        have := congrFun hS_eq i.succ
        simpa [xt_lift] using this
      · rw [ha', hb'] at hS_eq
        have hab' : a' ≠ b' := fun h ↦ hcast_ne (ha'.trans ((congrArg Fin.succ h).trans hb'.symm))
        apply hw'_nprop a' b' hab' c; ext i
        have := congrFun hS_eq i.succ
        simpa [xt_lift] using this
    · intro P _ hIP hℓP ⟨i_nv, hi_nv⟩
      let Pt := homogeneousIdealComapEquiv P Ψ hΨ_symm_hom
      have _ : Pt.toIdeal.IsPrime := Ideal.IsPrime.comap Ψ.symm.toRingHom
      have hItPt : It.toIdeal ≤ Pt.toIdeal := fun f hf ↦ hIP hf
      have hℓtPt : ∀ j, ℓt j ∈ Pt.toIdeal := fun j ↦ hℓP j
      have hPt_nv : ∃ i : Fin (k' + 2), MvPolynomial.X i ∉ Pt.toIdeal := by
        by_contra hall
        push Not at hall
        apply hi_nv
        have hmemPt : Ψ (MvPolynomial.X i_nv) ∈ Pt.toIdeal :=
          mem_of_isHomogeneous_one_of_forall_X_mem hall
            (hΨ_hom 1 _ (MvPolynomial.isHomogeneous_X K i_nv))
        change Ψ.symm (Ψ (MvPolynomial.X i_nv)) ∈ P.toIdeal at hmemPt
        rwa [AlgEquiv.symm_apply_apply] at hmemPt
      have hdim_P_Pt : ringKrullDim (MvPolynomial (Fin (k' + 2)) K ⧸ P.toIdeal) =
          ringKrullDim (MvPolynomial (Fin (k' + 2)) K ⧸ Pt.toIdeal) := by
        let eP : (MvPolynomial (Fin (k' + 2)) K ⧸ P.toIdeal) ≃+*
            (MvPolynomial (Fin (k' + 2)) K ⧸ Pt.toIdeal) :=
          Ideal.quotientEquiv P.toIdeal Pt.toIdeal Ψ.toRingEquiv (by
            refine le_antisymm (fun f hf ↦ ?_) (Ideal.map_le_iff_le_comap.mpr fun g hg ↦ ?_)
            · have h1 := Ideal.mem_map_of_mem (↑Ψ.toRingEquiv) (show Ψ.symm f ∈ P.toIdeal from hf)
              rwa [show Ψ.toRingEquiv (Ψ.symm f) = f from AlgEquiv.apply_symm_apply Ψ f] at h1
            · change Ψ.symm (Ψ g) ∈ P.toIdeal; rwa [AlgEquiv.symm_apply_apply])
        exact ringKrullDim_eq_of_ringEquiv eP
      suffices hgoal : Ht ∉ Pt.toIdeal ∧
          ringKrullDim (MvPolynomial (Fin (k' + 2)) K ⧸ Pt.toIdeal) = (1 : WithBot ℕ∞) by
        refine ⟨fun hHP ↦ hgoal.1 ?_, hdim_P_Pt.trans hgoal.2⟩
        change Ψ.symm (Ψ H) ∈ P.toIdeal
        rwa [AlgEquiv.symm_apply_apply]
      by_cases hall_succ : ∀ j : Fin (k' + 1), MvPolynomial.X j.succ ∈ Pt.toIdeal
      · have hX0_notPt : MvPolynomial.X (0 : Fin (k' + 2)) ∉ Pt.toIdeal := by
          intro hX0
          obtain ⟨i, hi⟩ := hPt_nv
          exact hi (Fin.cases hX0 hall_succ i)
        refine avoid_and_dim_one_of_eval_line Pt (Pi.single 0 (1 : K)) (by simp) hX0_notPt
          (fun j ↦ ?_) hHt_hom he0_Ht
        simpa [Pi.single_eq_of_ne (Fin.succ_ne_zero j)] using hall_succ j
      · push Not at hall_succ
        let P' := homogeneousIdealComapSucc Pt
        have _ : P'.toIdeal.IsPrime := Ideal.IsPrime.comap ι.toRingHom
        have hP'_nv : ∃ i : Fin (k' + 1), MvPolynomial.X i ∉ P'.toIdeal :=
          hall_succ.imp fun j hj hmem ↦ hj (by
            change MvPolynomial.rename Fin.succ (MvPolynomial.X j) ∈ Pt.toIdeal at hmem
            rwa [MvPolynomial.rename_X] at hmem)
        have ⟨hH'_notP', hdim_P'⟩ := hcond' P' (fun p hp ↦ hItPt hp) (fun j ↦ hℓtPt j) hP'_nv
        have hcd₀_notP' : c d₀ ∉ P'.toIdeal := fun hmem ↦
          hH'_notP' (P'.toIdeal.mul_mem_right _ hmem)
        have ha₀_notP' : a₀ ∉ P'.toIdeal := fun hmem ↦
          hH'_notP' (P'.toIdeal.mul_mem_left _ hmem)
        have hHt_notPt : Ht ∉ Pt.toIdeal := by
          intro hHPt
          have ha₀_mem : ι a₀ ∈ Pt.toIdeal := by
            have := Pt.toIdeal.sub_mem (hItPt hrel_a₀) (Pt.toIdeal.mul_mem_right Q hHPt)
            simpa using this
          exact ha₀_notP' ha₀_mem
        have hdim_eq := ringKrullDim_eq_of_elim_poly Pt.toIdeal c (hItPt hP_mem) hcd₀_notP'
        exact ⟨hHt_notPt, hdim_eq.symm.trans hdim_P'⟩

end MainLinearSection

end AlgebraicGeometry
