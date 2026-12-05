module

public import PaperLib.Analysis.HomogeneousHardy.Schwartz

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Homogeneous Polynomials on the Heisenberg Group and Homogeneous Taylor Bounds

This module defines the finite-dimensional complex vector spaces $\mathcal{P}_s(\mathbb{H}^n)$
of homogeneous polynomials of degree $\le s$ on `CRHeisenberg n`, establishes their invariance under
Carnot dilations, left/right group translations, and inversion, constructs the homogeneous Taylor
polynomial $P_{x_0, s}\varphi \in \mathcal{P}_s(\mathbb{H}^n)$ with local weighted and unweighted
Korányi-norm remainder estimates, and proves uniform weighted $L^2(w\,dV)$ norm equivalence on
$\mathcal{P}_s(\mathbb{H}^n)$.

## Main declarations

- `CRHeisenberg.HomogMultiIndex`, `CRHeisenberg.HomogMultiIndex.homogDegree`,
  `CRHeisenberg.homogMonomial`, `CRHeisenberg.homogPolySubmodule`:
  homogeneous multi-indices $J = (j^{(1)}, j^{(2)}, j^{(0)})$, homogeneous degree
  $|j^{(1)}| + |j^{(2)}| + 2j^{(0)}$, monomials $(z, t)^J$, and $\mathcal{P}_s(\mathbb{H}^n)$.
- `CRHeisenberg.finiteDimensional_homogPolySubmodule`,
  `CRHeisenberg.dilation_mem_homogPolySubmodule`,
  `CRHeisenberg.leftTranslate_mem_homogPolySubmodule`,
  `CRHeisenberg.rightTranslate_mem_homogPolySubmodule`,
  `CRHeisenberg.inv_mem_homogPolySubmodule`:
  finite dimensionality and invariance under dilations, left/right translations, and inversion.
- `CRHeisenberg.homogTaylorPolyAtOne`, `CRHeisenberg.homogTaylorPoly`,
  `CRHeisenberg.homogTaylorPoly_mem`, `CRHeisenberg.norm_sub_homogTaylorPolyAtOne_le`,
  `CRHeisenberg.norm_sub_homogTaylorPoly_le`:
  homogeneous Taylor approximations and local Korányi remainder bounds.
- `CRHeisenberg.uniform_weighted_l2_norm_equiv_homogPoly`:
  uniform weighted $L^2(w\,dV)$ norm equivalence on $\mathcal{P}_s(\mathbb{H}^n)$.
-/

@[expose] public section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace CRHeisenberg

/-! ### 1. Homogeneous Multi-Indices and Polynomial Subspaces $\mathcal{P}_s(\mathbb{H}^n)$ -/

/-- Homogeneous multi-index $J = (j^{(1)}, j^{(2)}, j^{(0)}) \in \mathbb{N}^n \times
\mathbb{N}^n \times \mathbb{N}$ on `CRHeisenberg n`. -/
@[ext]
structure HomogMultiIndex (n : ℕ) where
  /-- Holomorphic exponents $j^{(1)} \in \mathbb{N}^n$. -/
  hol : Fin n → ℕ
  /-- Anti-holomorphic exponents $j^{(2)} \in \mathbb{N}^n$. -/
  anti : Fin n → ℕ
  /-- Vertical real exponent $j^{(0)} \in \mathbb{N}$. -/
  vert : ℕ

namespace HomogMultiIndex

variable {n : ℕ}

instance instZero : Zero (HomogMultiIndex n) := ⟨⟨0, 0, 0⟩⟩

instance instAdd : Add (HomogMultiIndex n) :=
  ⟨fun J K ↦ ⟨J.hol + K.hol, J.anti + K.anti, J.vert + K.vert⟩⟩

@[simp] theorem zero_hol : (0 : HomogMultiIndex n).hol = 0 := rfl

@[simp] theorem zero_anti : (0 : HomogMultiIndex n).anti = 0 := rfl

@[simp] theorem zero_vert : (0 : HomogMultiIndex n).vert = 0 := rfl

@[simp] theorem add_hol (J K : HomogMultiIndex n) : (J + K).hol = J.hol + K.hol := rfl

@[simp] theorem add_anti (J K : HomogMultiIndex n) : (J + K).anti = J.anti + K.anti := rfl

@[simp] theorem add_vert (J K : HomogMultiIndex n) : (J + K).vert = J.vert + K.vert := rfl

/-- Homogeneous degree $h(J) = |j^{(1)}| + |j^{(2)}| + 2 j^{(0)}$. -/
def homogDegree (J : HomogMultiIndex n) : ℕ :=
  (∑ k : Fin n, J.hol k) + (∑ k : Fin n, J.anti k) + 2 * J.vert

/-- Definitional unfolding of `HomogMultiIndex.homogDegree`. -/
theorem homogDegree_def (J : HomogMultiIndex n) :
    J.homogDegree = (∑ k : Fin n, J.hol k) + (∑ k : Fin n, J.anti k) + 2 * J.vert := rfl

@[simp] theorem homogDegree_zero : (0 : HomogMultiIndex n).homogDegree = 0 := by
  simp [homogDegree_def]

@[simp] theorem homogDegree_add (J K : HomogMultiIndex n) :
    (J + K).homogDegree = J.homogDegree + K.homogDegree := by
  simp only [homogDegree_def, add_hol, add_anti, add_vert, Pi.add_apply, Finset.sum_add_distrib]
  ring

end HomogMultiIndex

section PolynomialSpace

variable {n : ℕ}

/-- Homogeneous monomial $(z, t)^J = (\prod_k z_k^{j^{(1)}_k})(\prod_k \overline{z}_k^{j^{(2)}_k})
t^{j^{(0)}}$ on `CRHeisenberg n`. -/
noncomputable def homogMonomial (J : HomogMultiIndex n) (p : CRHeisenberg n) : ℂ :=
  (∏ k : Fin n, p.horiz k ^ J.hol k) * (∏ k : Fin n, conj (p.horiz k) ^ J.anti k) *
    (p.vert : ℂ) ^ J.vert

/-- Definitional unfolding of `CRHeisenberg.homogMonomial`. -/
theorem homogMonomial_def (J : HomogMultiIndex n) (p : CRHeisenberg n) :
    homogMonomial J p =
      (∏ k : Fin n, p.horiz k ^ J.hol k) * (∏ k : Fin n, conj (p.horiz k) ^ J.anti k) *
        (p.vert : ℂ) ^ J.vert := rfl

@[simp] theorem homogMonomial_zero (p : CRHeisenberg n) :
    homogMonomial (0 : HomogMultiIndex n) p = 1 := by
  simp [homogMonomial_def]

@[simp] theorem homogMonomial_add (J K : HomogMultiIndex n) (p : CRHeisenberg n) :
    homogMonomial (J + K) p = homogMonomial J p * homogMonomial K p := by
  simp only [homogMonomial_def, HomogMultiIndex.add_hol, HomogMultiIndex.add_anti,
    HomogMultiIndex.add_vert, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  ring

@[simp] theorem homogMonomial_dilation (J : HomogMultiIndex n) (r : ℝ) (p : CRHeisenberg n) :
    homogMonomial J (dilation r p) = ((r ^ J.homogDegree : ℝ) : ℂ) * homogMonomial J p := by
  simp only [homogMonomial_def, dilation_horiz, dilation_vert, PiLp.smul_apply, Complex.real_smul,
    map_mul, Complex.conj_ofReal, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Complex.ofReal_mul, Complex.ofReal_pow, HomogMultiIndex.homogDegree_def, pow_add, pow_mul]
  ring

/-- The complex vector space $\mathcal{P}_s(\mathbb{H}^n)$ of polynomials on `CRHeisenberg n` of
homogeneous degree at most `s`. -/
noncomputable def homogPolySubmodule (n s : ℕ) : Submodule ℂ (CRHeisenberg n → ℂ) :=
  Submodule.span ℂ ((fun J : HomogMultiIndex n ↦ homogMonomial J) ''
    {J : HomogMultiIndex n | J.homogDegree ≤ s})

/-- Definitional unfolding of `CRHeisenberg.homogPolySubmodule`. -/
theorem homogPolySubmodule_def (n s : ℕ) :
    homogPolySubmodule n s = Submodule.span ℂ ((fun J : HomogMultiIndex n ↦ homogMonomial J) ''
      {J : HomogMultiIndex n | J.homogDegree ≤ s}) := rfl

theorem homogMonomial_mem_homogPolySubmodule {J : HomogMultiIndex n} {s : ℕ}
    (hJ : J.homogDegree ≤ s) : homogMonomial J ∈ homogPolySubmodule n s :=
  Submodule.subset_span ⟨J, hJ, rfl⟩

theorem homogPolySubmodule_mono {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    homogPolySubmodule n s₁ ≤ homogPolySubmodule n s₂ :=
  Submodule.span_mono (Set.image_mono fun _ hJ ↦ hJ.trans hs)

theorem finite_homogMultiIndex_le (n s : ℕ) :
    {J : HomogMultiIndex n | J.homogDegree ≤ s}.Finite := by
  let f : HomogMultiIndex n → (Fin n → Fin (s + 1)) × (Fin n → Fin (s + 1)) × Fin (s + 1) :=
    fun J ↦ (fun k ↦ ⟨min (J.hol k) s, Nat.lt_succ_of_le (min_le_right _ _)⟩,
      fun k ↦ ⟨min (J.anti k) s, Nat.lt_succ_of_le (min_le_right _ _)⟩,
      ⟨min J.vert s, Nat.lt_succ_of_le (min_le_right _ _)⟩)
  let S : Set ((Fin n → Fin (s + 1)) × (Fin n → Fin (s + 1)) × Fin (s + 1)) := Set.univ
  refine Set.Finite.of_finite_image (Set.finite_univ.subset (Set.subset_univ (f '' _))) ?_
  intro J hJ K hK heq
  have hhol : ∀ k, J.hol k = K.hol k := fun k ↦ by
    have h1 : J.hol k ≤ s := by
      have hk := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (J.hol i)) (Finset.mem_univ k)
      have hdeg : J.homogDegree ≤ s := hJ
      rw [HomogMultiIndex.homogDegree_def] at hdeg; omega
    have h2 : K.hol k ≤ s := by
      have hk := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (K.hol i)) (Finset.mem_univ k)
      have hdeg : K.homogDegree ≤ s := hK
      rw [HomogMultiIndex.homogDegree_def] at hdeg; omega
    have hfin := congrArg (fun x ↦ (x.1 k).1) heq
    dsimp [f] at hfin; rwa [min_eq_left h1, min_eq_left h2] at hfin
  have hanti : ∀ k, J.anti k = K.anti k := fun k ↦ by
    have h1 : J.anti k ≤ s := by
      have hk := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (J.anti i)) (Finset.mem_univ k)
      have hdeg : J.homogDegree ≤ s := hJ
      rw [HomogMultiIndex.homogDegree_def] at hdeg; omega
    have h2 : K.anti k ≤ s := by
      have hk := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (K.anti i)) (Finset.mem_univ k)
      have hdeg : K.homogDegree ≤ s := hK
      rw [HomogMultiIndex.homogDegree_def] at hdeg; omega
    have hfin := congrArg (fun x ↦ (x.2.1 k).1) heq
    dsimp [f] at hfin; rwa [min_eq_left h1, min_eq_left h2] at hfin
  have hvert : J.vert = K.vert := by
    have h1 : J.vert ≤ s := by
      have hdeg : J.homogDegree ≤ s := hJ; rw [HomogMultiIndex.homogDegree_def] at hdeg; omega
    have h2 : K.vert ≤ s := by
      have hdeg : K.homogDegree ≤ s := hK; rw [HomogMultiIndex.homogDegree_def] at hdeg; omega
    have hfin := congrArg (fun x ↦ x.2.2.1) heq
    dsimp [f] at hfin; rwa [min_eq_left h1, min_eq_left h2] at hfin
  exact HomogMultiIndex.ext (funext hhol) (funext hanti) hvert

/-- $\mathcal{P}_s(\mathbb{H}^n)$ is finite-dimensional over $\mathbb{C}$. -/
instance finiteDimensional_homogPolySubmodule (n s : ℕ) :
    FiniteDimensional ℂ (homogPolySubmodule n s) :=
  FiniteDimensional.span_of_finite ℂ ((finite_homogMultiIndex_le n s).image _)

theorem const_mem_homogPolySubmodule (c : ℂ) (s : ℕ) :
    (fun _ : CRHeisenberg n ↦ c) ∈ homogPolySubmodule n s := by
  have hc : (fun p : CRHeisenberg n ↦ c) = c • homogMonomial (0 : HomogMultiIndex n) := by
    ext p; simp
  rw [hc]
  refine Submodule.smul_mem _ c (homogMonomial_mem_homogPolySubmodule ?_)
  rw [HomogMultiIndex.homogDegree_zero]
  exact Nat.zero_le s

theorem mul_mem_homogPolySubmodule {s₁ s₂ : ℕ} {P Q : CRHeisenberg n → ℂ}
    (hP : P ∈ homogPolySubmodule n s₁) (hQ : Q ∈ homogPolySubmodule n s₂) :
    (fun p ↦ P p * Q p) ∈ homogPolySubmodule n (s₁ + s₂) := by
  induction hP using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨J, hJ, rfl⟩
      induction hQ using Submodule.span_induction with
      | mem y hy =>
          rcases hy with ⟨K, hK, rfl⟩
          have hmul : (fun p ↦ homogMonomial J p * homogMonomial K p) = homogMonomial (J + K) := by
            ext p; rw [homogMonomial_add]
          rw [hmul]
          refine homogMonomial_mem_homogPolySubmodule ?_
          rw [HomogMultiIndex.homogDegree_add]
          exact add_le_add hJ hK
      | zero =>
          have h0 : (fun p : CRHeisenberg n ↦ homogMonomial J p * (0 : CRHeisenberg n → ℂ) p) =
              0 := by ext p; simp
          rw [h0]; exact Submodule.zero_mem _
      | add y z _ _ hy hz =>
          have hadd : (fun p : CRHeisenberg n ↦ homogMonomial J p * (y + z) p) =
              (fun p ↦ homogMonomial J p * y p) + (fun p ↦ homogMonomial J p * z p) := by
            ext p; simp [mul_add]
          rw [hadd]; exact Submodule.add_mem _ hy hz
      | smul a y _ hy =>
          have hsm : (fun p ↦ homogMonomial J p * (a • y) p) =
              a • (fun p ↦ homogMonomial J p * y p) := by
            ext p; simp only [Pi.smul_apply, smul_eq_mul]; ring
          rw [hsm]; exact Submodule.smul_mem _ a hy
  | zero =>
      have h0 : (fun p : CRHeisenberg n ↦ (0 : CRHeisenberg n → ℂ) p * Q p) = 0 := by
        ext p; simp
      rw [h0]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
      have hadd : (fun p : CRHeisenberg n ↦ (x + y) p * Q p) =
          (fun p ↦ x p * Q p) + (fun p ↦ y p * Q p) := by
        ext p; simp [add_mul]
      rw [hadd]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
      have hsm : (fun p ↦ (a • x) p * Q p) = a • (fun p ↦ x p * Q p) := by
        ext p; simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [hsm]; exact Submodule.smul_mem _ a hx

theorem pow_mem_homogPolySubmodule {s : ℕ} {P : CRHeisenberg n → ℂ}
    (hP : P ∈ homogPolySubmodule n s) :
    ∀ m : ℕ, (fun p ↦ P p ^ m) ∈ homogPolySubmodule n (m * s)
  | 0 => by simpa using const_mem_homogPolySubmodule (n := n) 1 0
  | m + 1 => by
      have hmul : (fun p ↦ P p ^ (m + 1)) = fun p ↦ P p ^ m * P p := by
        ext p; rw [pow_succ]
      rw [hmul, Nat.succ_mul]
      exact mul_mem_homogPolySubmodule (pow_mem_homogPolySubmodule hP m) hP

theorem prod_mem_homogPolySubmodule {ι : Type*} (S : Finset ι) {d : ι → ℕ}
    {f : ι → CRHeisenberg n → ℂ} (hf : ∀ i ∈ S, f i ∈ homogPolySubmodule n (d i)) :
    (fun p ↦ ∏ i ∈ S, f i p) ∈ homogPolySubmodule n (∑ i ∈ S, d i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const_mem_homogPolySubmodule (n := n) 1 0
  | @insert i S hi ih =>
      rw [Finset.sum_insert hi]
      have hprod : (fun p ↦ ∏ j ∈ insert i S, f j p) = fun p ↦ f i p * ∏ j ∈ S, f j p := by
        ext p; rw [Finset.prod_insert hi]
      rw [hprod]
      exact mul_mem_homogPolySubmodule (hf i (Finset.mem_insert_self i S))
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma horiz_mem_homogPolySubmodule (k : Fin n) :
    (fun p : CRHeisenberg n ↦ p.horiz k) ∈ homogPolySubmodule n 1 := by
  let J : HomogMultiIndex n := ⟨Pi.single k 1, 0, 0⟩
  have hdeg : J.homogDegree = 1 := by simp [HomogMultiIndex.homogDegree_def, J]
  have heq : (fun p : CRHeisenberg n ↦ p.horiz k) = homogMonomial J := by
    ext p
    rw [homogMonomial_def]
    have hp : (∏ j : Fin n, p.horiz j ^ J.hol j) = p.horiz k := by
      rw [Finset.prod_eq_single k]
      · simp [J]
      · intro j _ hjk; simp [J, Pi.single_eq_of_ne hjk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    simp [J, hp]
  rw [heq]
  exact homogMonomial_mem_homogPolySubmodule hdeg.le

private lemma conj_horiz_mem_homogPolySubmodule (k : Fin n) :
    (fun p : CRHeisenberg n ↦ conj (p.horiz k)) ∈ homogPolySubmodule n 1 := by
  let J : HomogMultiIndex n := ⟨0, Pi.single k 1, 0⟩
  have hdeg : J.homogDegree = 1 := by simp [HomogMultiIndex.homogDegree_def, J]
  have heq : (fun p : CRHeisenberg n ↦ conj (p.horiz k)) = homogMonomial J := by
    ext p
    rw [homogMonomial_def]
    have hp : (∏ j : Fin n, conj (p.horiz j) ^ J.anti j) = conj (p.horiz k) := by
      rw [Finset.prod_eq_single k]
      · simp [J]
      · intro j _ hjk; simp [J, Pi.single_eq_of_ne hjk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    simp [J, hp]
  rw [heq]
  exact homogMonomial_mem_homogPolySubmodule hdeg.le

private lemma vert_mem_homogPolySubmodule :
    (fun p : CRHeisenberg n ↦ (p.vert : ℂ)) ∈ homogPolySubmodule n 2 := by
  let J : HomogMultiIndex n := ⟨0, 0, 1⟩
  have hdeg : J.homogDegree = 2 := by simp [HomogMultiIndex.homogDegree_def, J]
  have heq : (fun p : CRHeisenberg n ↦ (p.vert : ℂ)) = homogMonomial J := by
    ext p; simp [homogMonomial_def, J]
  rw [heq]
  exact homogMonomial_mem_homogPolySubmodule hdeg.le

private lemma im_inner_horiz_mem_homogPolySubmodule_right (g : CRHeisenberg n) :
    (fun p : CRHeisenberg n ↦ ((inner ℂ p.horiz g.horiz).im : ℂ)) ∈ homogPolySubmodule n 1 := by
  have heq : (fun p : CRHeisenberg n ↦ ((inner ℂ p.horiz g.horiz).im : ℂ)) =
      ∑ k : Fin n,
        ((-((g.horiz k).re : ℂ)) • ((I / 2 : ℂ) •
            ((fun p : CRHeisenberg n ↦ conj (p.horiz k)) -
              (fun p : CRHeisenberg n ↦ p.horiz k))) +
          ((g.horiz k).im : ℂ) • (((1 / 2 : ℂ)) •
            ((fun p : CRHeisenberg n ↦ p.horiz k) +
              (fun p : CRHeisenberg n ↦ conj (p.horiz k))))) := by
    ext p
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul,
      inner_im_eq_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.I_re, Complex.I_im,
        Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.conj_re, Complex.conj_im] <;>
      ring
  rw [heq]
  refine Submodule.sum_mem _ fun k _ ↦ Submodule.add_mem _ ?_ ?_
  · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.sub_mem _ (conj_horiz_mem_homogPolySubmodule k)
        (horiz_mem_homogPolySubmodule k)))
  · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.add_mem _ (horiz_mem_homogPolySubmodule k)
        (conj_horiz_mem_homogPolySubmodule k)))

private lemma im_inner_horiz_mem_homogPolySubmodule_left (g : CRHeisenberg n) :
    (fun p : CRHeisenberg n ↦ ((inner ℂ g.horiz p.horiz).im : ℂ)) ∈ homogPolySubmodule n 1 := by
  have heq : (fun p : CRHeisenberg n ↦ ((inner ℂ g.horiz p.horiz).im : ℂ)) =
      (-1 : ℂ) • (fun p : CRHeisenberg n ↦ ((inner ℂ p.horiz g.horiz).im : ℂ)) := by
    ext p
    simp only [Pi.smul_apply, smul_eq_mul, ← inner_conj_symm p.horiz g.horiz, Complex.conj_im,
      Complex.ofReal_neg]
    ring
  rw [heq]
  exact Submodule.smul_mem _ _ (im_inner_horiz_mem_homogPolySubmodule_right g)

/-- $\mathcal{P}_s(\mathbb{H}^n)$ is invariant under Carnot dilations $\delta_r$
($r \in \mathbb{R}$). -/
theorem dilation_mem_homogPolySubmodule {s : ℕ} {P : CRHeisenberg n → ℂ}
    (hP : P ∈ homogPolySubmodule n s) (r : ℝ) :
    (fun p ↦ P (dilation r p)) ∈ homogPolySubmodule n s := by
  induction hP using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨J, hJ, rfl⟩
      have heq : (fun p ↦ homogMonomial J (dilation r p)) =
          ((r ^ J.homogDegree : ℝ) : ℂ) • homogMonomial J := by
        ext p; simp [homogMonomial_dilation]
      rw [heq]
      exact Submodule.smul_mem _ _ (homogMonomial_mem_homogPolySubmodule hJ)
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul c x _ hx => exact Submodule.smul_mem _ c hx

/-- $\mathcal{P}_s(\mathbb{H}^n)$ is invariant under left translations $p \mapsto g \cdot p$. -/
theorem leftTranslate_mem_homogPolySubmodule {s : ℕ} {P : CRHeisenberg n → ℂ}
    (hP : P ∈ homogPolySubmodule n s) (g : CRHeisenberg n) :
    (fun p ↦ P (g * p)) ∈ homogPolySubmodule n s := by
  induction hP using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨J, hJ, rfl⟩
      have h1 : (fun p : CRHeisenberg n ↦ ∏ k : Fin n, (g * p).horiz k ^ J.hol k) ∈
          homogPolySubmodule n (∑ k : Fin n, J.hol k) := by
        have hfac : ∀ k : Fin n, (fun p : CRHeisenberg n ↦ (g * p).horiz k ^ J.hol k) ∈
            homogPolySubmodule n (J.hol k) := fun k ↦ by
          have hlin : (fun p : CRHeisenberg n ↦ (g * p).horiz k) ∈ homogPolySubmodule n 1 := by
            have heq : (fun p : CRHeisenberg n ↦ (g * p).horiz k) =
                (fun _ ↦ g.horiz k) + (fun p ↦ p.horiz k) := by ext p; simp
            rw [heq]
            exact Submodule.add_mem _ (const_mem_homogPolySubmodule _ 1)
              (horiz_mem_homogPolySubmodule k)
          simpa using pow_mem_homogPolySubmodule hlin (J.hol k)
        exact prod_mem_homogPolySubmodule Finset.univ (fun k _ ↦ hfac k)
      have h2 : (fun p : CRHeisenberg n ↦ ∏ k : Fin n, conj ((g * p).horiz k) ^ J.anti k) ∈
          homogPolySubmodule n (∑ k : Fin n, J.anti k) := by
        have hfac : ∀ k : Fin n, (fun p : CRHeisenberg n ↦ conj ((g * p).horiz k) ^ J.anti k) ∈
            homogPolySubmodule n (J.anti k) := fun k ↦ by
          have hlin : (fun p : CRHeisenberg n ↦ conj ((g * p).horiz k)) ∈
              homogPolySubmodule n 1 := by
            have heq : (fun p : CRHeisenberg n ↦ conj ((g * p).horiz k)) =
                (fun _ ↦ conj (g.horiz k)) + (fun p ↦ conj (p.horiz k)) := by
              ext p; simp [map_add]
            rw [heq]
            exact Submodule.add_mem _ (const_mem_homogPolySubmodule _ 1)
              (conj_horiz_mem_homogPolySubmodule k)
          simpa using pow_mem_homogPolySubmodule hlin (J.anti k)
        exact prod_mem_homogPolySubmodule Finset.univ (fun k _ ↦ hfac k)
      have h3 : (fun p : CRHeisenberg n ↦ ((g * p).vert : ℂ) ^ J.vert) ∈
          homogPolySubmodule n (2 * J.vert) := by
        have hquad : (fun p : CRHeisenberg n ↦ ((g * p).vert : ℂ)) ∈ homogPolySubmodule n 2 := by
          have heq : (fun p : CRHeisenberg n ↦ ((g * p).vert : ℂ)) =
              (fun _ ↦ (g.vert : ℂ)) + (fun p ↦ (p.vert : ℂ)) +
                (2 : ℂ) • (fun p ↦ ((inner ℂ p.horiz g.horiz).im : ℂ)) := by
            ext p; simp [mul_vert]
          rw [heq]
          refine Submodule.add_mem _ (Submodule.add_mem _
            (const_mem_homogPolySubmodule _ 2) vert_mem_homogPolySubmodule) ?_
          exact homogPolySubmodule_mono (by norm_num : 1 ≤ 2)
            (Submodule.smul_mem _ (2 : ℂ) (im_inner_horiz_mem_homogPolySubmodule_right g))
        simpa [Nat.mul_comm] using pow_mem_homogPolySubmodule hquad J.vert
      have hprod := mul_mem_homogPolySubmodule (mul_mem_homogPolySubmodule h1 h2) h3
      have hfun : (fun p ↦ homogMonomial J (g * p)) =
          fun p ↦ ((∏ k, (g * p).horiz k ^ J.hol k) *
            (∏ k, conj ((g * p).horiz k) ^ J.anti k)) * ((g * p).vert : ℂ) ^ J.vert := by
        ext p; rw [homogMonomial_def]
      rw [hfun]
      exact homogPolySubmodule_mono hJ hprod
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul c x _ hx => exact Submodule.smul_mem _ c hx

/-- $\mathcal{P}_s(\mathbb{H}^n)$ is invariant under group inversion $p \mapsto p^{-1}$. -/
theorem inv_mem_homogPolySubmodule {s : ℕ} {P : CRHeisenberg n → ℂ}
    (hP : P ∈ homogPolySubmodule n s) :
    (fun p ↦ P p⁻¹) ∈ homogPolySubmodule n s := by
  induction hP using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨J, hJ, rfl⟩
      have heq : (fun p : CRHeisenberg n ↦ homogMonomial J p⁻¹) =
          ((-1 : ℂ) ^ ((∑ k, J.hol k) + (∑ k, J.anti k) + J.vert)) • homogMonomial J := by
        ext p
        simp only [homogMonomial_def, inv_horiz, inv_vert, PiLp.neg_apply, map_neg,
          Complex.ofReal_neg, Pi.smul_apply, smul_eq_mul]
        have h1 : (∏ k : Fin n, (-p.horiz k) ^ J.hol k) =
            (-1 : ℂ) ^ (∑ k, J.hol k) * ∏ k : Fin n, p.horiz k ^ J.hol k := by
          rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          rw [← mul_pow, neg_one_mul]
        have h2 : (∏ k : Fin n, (-conj (p.horiz k)) ^ J.anti k) =
            (-1 : ℂ) ^ (∑ k, J.anti k) * ∏ k : Fin n, conj (p.horiz k) ^ J.anti k := by
          rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          rw [← mul_pow, neg_one_mul]
        have h3 : (-(p.vert : ℂ)) ^ J.vert = (-1 : ℂ) ^ J.vert * (p.vert : ℂ) ^ J.vert := by
          rw [← mul_pow, neg_one_mul]
        rw [h1, h2, h3, pow_add, pow_add]
        ring
      rw [heq]
      exact Submodule.smul_mem _ _ (homogMonomial_mem_homogPolySubmodule hJ)
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul c x _ hx => exact Submodule.smul_mem _ c hx

/-- $\mathcal{P}_s(\mathbb{H}^n)$ is invariant under right translations $p \mapsto p \cdot g$. -/
theorem rightTranslate_mem_homogPolySubmodule {s : ℕ} {P : CRHeisenberg n → ℂ}
    (hP : P ∈ homogPolySubmodule n s) (g : CRHeisenberg n) :
    (fun p ↦ P (p * g)) ∈ homogPolySubmodule n s := by
  have heq : (fun p ↦ P (p * g)) =
      fun p ↦ (fun q ↦ (fun u ↦ P u⁻¹) (g⁻¹ * q)) p⁻¹ := by
    ext p; simp [mul_inv_rev]
  rw [heq]
  exact inv_mem_homogPolySubmodule
    (leftTranslate_mem_homogPolySubmodule (inv_mem_homogPolySubmodule hP) g⁻¹)

end PolynomialSpace

/-! ### 2. Homogeneous Taylor Polynomials and Remainder Bounds -/

section HomogeneousTaylor

variable {n : ℕ}

/-- Homogeneous dilation weight of the `i`-th real coordinate in `CRHeisenberg.euclidCoords n`
(`1` on horizontal real/imaginary coordinates, `2` on vertical `Fin.last (2 * n)`). -/
def coordHomogWeight (n : ℕ) (i : Fin (2 * n + 1)) : ℕ :=
  if i = Fin.last (2 * n) then 2 else 1

private lemma coordHomogWeight_pos (i : Fin (2 * n + 1)) : 0 < coordHomogWeight n i := by
  unfold coordHomogWeight; split_ifs <;> norm_num

private lemma euclidCoord_mem_homogPolySubmodule (i : Fin (2 * n + 1)) :
    (fun p : CRHeisenberg n ↦ (euclidCoords n p i : ℂ)) ∈
      homogPolySubmodule n (coordHomogWeight n i) := by
  generalize h : (coordIdxEquiv n).symm i = idx
  have hi := (Equiv.symm_apply_eq _).mp h; subst hi
  rcases idx with (j | j) | ⟨⟩
  · have hne : coordIdxEquiv n (Sum.inl (Sum.inl j)) ≠ Fin.last (2 * n) := by
      rw [← coordIdxEquiv_inr n]; intro he; cases (coordIdxEquiv n).injective he
    have hw : coordHomogWeight n (coordIdxEquiv n (Sum.inl (Sum.inl j))) = 1 := by
      simp [coordHomogWeight, hne]
    rw [hw]
    have heq : (fun p : CRHeisenberg n ↦
        (euclidCoords n p (coordIdxEquiv n (Sum.inl (Sum.inl j))) : ℂ)) =
        ((1 / 2 : ℂ)) • ((fun p ↦ p.horiz j) + (fun p ↦ conj (p.horiz j))) := by
      ext p
      simp only [euclidCoords_apply, coords_re, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      apply Complex.ext <;> simp; ring
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _
      (horiz_mem_homogPolySubmodule j) (conj_horiz_mem_homogPolySubmodule j))
  · have hne : coordIdxEquiv n (Sum.inl (Sum.inr j)) ≠ Fin.last (2 * n) := by
      rw [← coordIdxEquiv_inr n]; intro he; cases (coordIdxEquiv n).injective he
    have hw : coordHomogWeight n (coordIdxEquiv n (Sum.inl (Sum.inr j))) = 1 := by
      simp [coordHomogWeight, hne]
    rw [hw]
    have heq : (fun p : CRHeisenberg n ↦
        (euclidCoords n p (coordIdxEquiv n (Sum.inl (Sum.inr j))) : ℂ)) =
        ((-I / 2 : ℂ)) • ((fun p ↦ p.horiz j) - (fun p ↦ conj (p.horiz j))) := by
      ext p
      simp only [euclidCoords_apply, coords_im, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      apply Complex.ext <;> simp; ring
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (horiz_mem_homogPolySubmodule j) (conj_horiz_mem_homogPolySubmodule j))
  · have hw : coordHomogWeight n (coordIdxEquiv n (Sum.inr ())) = 2 := by
      simp [coordHomogWeight, coordIdxEquiv_inr]
    rw [hw]
    have heq : (fun p : CRHeisenberg n ↦
        (euclidCoords n p (coordIdxEquiv n (Sum.inr ())) : ℂ)) =
        fun p ↦ (p.vert : ℂ) := by
      ext p; rw [euclidCoords_apply, coords_vert]
    rw [heq]
    exact vert_mem_homogPolySubmodule

private lemma abs_euclidCoord_le_koranyiNorm_pow (p : CRHeisenberg n) (i : Fin (2 * n + 1)) :
    |euclidCoords n p i| ≤ koranyiNorm p ^ coordHomogWeight n i := by
  generalize h : (coordIdxEquiv n).symm i = idx
  have hi := (Equiv.symm_apply_eq _).mp h; subst hi
  rcases idx with (j | j) | ⟨⟩
  · have hne : coordIdxEquiv n (Sum.inl (Sum.inl j)) ≠ Fin.last (2 * n) := by
      rw [← coordIdxEquiv_inr n]; intro he; cases (coordIdxEquiv n).injective he
    have hw : coordHomogWeight n (coordIdxEquiv n (Sum.inl (Sum.inl j))) = 1 := by
      simp [coordHomogWeight, hne]
    rw [hw, pow_one, euclidCoords_apply, coords_re]
    have hj : ‖p.horiz j‖ ≤ ‖p.horiz‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.single_le_sum (f := fun k ↦ ‖p.horiz k‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    exact (Complex.abs_re_le_norm _).trans (hj.trans (norm_horiz_le_koranyiNorm p))
  · have hne : coordIdxEquiv n (Sum.inl (Sum.inr j)) ≠ Fin.last (2 * n) := by
      rw [← coordIdxEquiv_inr n]; intro he; cases (coordIdxEquiv n).injective he
    have hw : coordHomogWeight n (coordIdxEquiv n (Sum.inl (Sum.inr j))) = 1 := by
      simp [coordHomogWeight, hne]
    rw [hw, pow_one, euclidCoords_apply, coords_im]
    have hj : ‖p.horiz j‖ ≤ ‖p.horiz‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.single_le_sum (f := fun k ↦ ‖p.horiz k‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    exact (Complex.abs_im_le_norm _).trans (hj.trans (norm_horiz_le_koranyiNorm p))
  · have hw : coordHomogWeight n (coordIdxEquiv n (Sum.inr ())) = 2 := by
      simp [coordHomogWeight, coordIdxEquiv_inr]
    rw [hw, euclidCoords_apply, coords_vert]
    exact abs_vert_le_sq_koranyiNorm p

/-- The homogeneous Taylor polynomial $P_{1, s}\psi \in \mathcal{P}_s(\mathbb{H}^n)$ of a function
`ψ : CRHeisenberg n → ℂ` at the group identity `1`, obtained by truncating the Euclidean Taylor
expansion of `ψ ∘ (euclidCoords n).symm` at `0` to coordinate words of homogeneous weight `≤ s`. -/
noncomputable def homogTaylorPolyAtOne (s : ℕ) (ψ : CRHeisenberg n → ℂ) (p : CRHeisenberg n) : ℂ :=
  ∑ k ∈ Finset.range (s + 1),
    ((k.factorial : ℝ)⁻¹ : ℂ) *
      ∑ r : Fin k → Fin (2 * n + 1),
        if (∑ m : Fin k, coordHomogWeight n (r m)) ≤ s then
          (∏ m : Fin k, (euclidCoords n p (r m) : ℂ)) *
            iteratedFDeriv ℝ k (ψ ∘ (euclidCoords n).symm) 0
              (fun m ↦ EuclideanSpace.single (r m) (1 : ℝ))
        else 0

/-- Definitional unfolding of `CRHeisenberg.homogTaylorPolyAtOne`. -/
theorem homogTaylorPolyAtOne_def (s : ℕ) (ψ : CRHeisenberg n → ℂ) (p : CRHeisenberg n) :
    homogTaylorPolyAtOne s ψ p =
      ∑ k ∈ Finset.range (s + 1),
        ((k.factorial : ℝ)⁻¹ : ℂ) *
          ∑ r : Fin k → Fin (2 * n + 1),
            if (∑ m : Fin k, coordHomogWeight n (r m)) ≤ s then
              (∏ m : Fin k, (euclidCoords n p (r m) : ℂ)) *
                iteratedFDeriv ℝ k (ψ ∘ (euclidCoords n).symm) 0
                  (fun m ↦ EuclideanSpace.single (r m) (1 : ℝ))
            else 0 := rfl

/-- The homogeneous Taylor polynomial $P_{x_0, s}\varphi(x) = (P_{1, s}(\varphi(x_0 \cdot)))
(x_0^{-1} x)$ of `φ : CRHeisenberg n → ℂ` centered at `x₀ : CRHeisenberg n`. -/
noncomputable def homogTaylorPoly (x₀ : CRHeisenberg n) (s : ℕ) (φ : CRHeisenberg n → ℂ)
    (x : CRHeisenberg n) : ℂ :=
  homogTaylorPolyAtOne s (fun u ↦ φ (x₀ * u)) (x₀⁻¹ * x)

/-- Definitional unfolding of `CRHeisenberg.homogTaylorPoly`. -/
theorem homogTaylorPoly_def (x₀ : CRHeisenberg n) (s : ℕ) (φ : CRHeisenberg n → ℂ)
    (x : CRHeisenberg n) :
    homogTaylorPoly x₀ s φ x = homogTaylorPolyAtOne s (fun u ↦ φ (x₀ * u)) (x₀⁻¹ * x) := rfl

@[simp]
theorem homogTaylorPoly_one (s : ℕ) (φ : CRHeisenberg n → ℂ) (x : CRHeisenberg n) :
    homogTaylorPoly (1 : CRHeisenberg n) s φ x = homogTaylorPolyAtOne s φ x := by
  simp [homogTaylorPoly_def]

/-- `homogTaylorPolyAtOne s ψ` belongs to $\mathcal{P}_s(\mathbb{H}^n)$ for every `ψ`. -/
theorem homogTaylorPolyAtOne_mem (s : ℕ) (ψ : CRHeisenberg n → ℂ) :
    homogTaylorPolyAtOne s ψ ∈ homogPolySubmodule n s := by
  have hfn : homogTaylorPolyAtOne s ψ =
      ∑ k ∈ Finset.range (s + 1),
        ((k.factorial : ℝ)⁻¹ : ℂ) •
          ∑ r : Fin k → Fin (2 * n + 1),
            if (∑ m : Fin k, coordHomogWeight n (r m)) ≤ s then
              (iteratedFDeriv ℝ k (ψ ∘ (euclidCoords n).symm) 0
                (fun m ↦ EuclideanSpace.single (r m) (1 : ℝ))) •
                (fun p : CRHeisenberg n ↦ ∏ m : Fin k, (euclidCoords n p (r m) : ℂ))
            else 0 := by
    ext p
    simp only [homogTaylorPolyAtOne_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs <;> simp [mul_comm]
  rw [hfn]
  refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r _ ↦ ?_)
  split_ifs with hr
  · refine Submodule.smul_mem _ _ ?_
    exact homogPolySubmodule_mono hr
      (prod_mem_homogPolySubmodule Finset.univ fun m _ ↦ euclidCoord_mem_homogPolySubmodule (r m))
  · exact Submodule.zero_mem _

/-- `homogTaylorPoly x₀ s φ` belongs to $\mathcal{P}_s(\mathbb{H}^n)$ for every `x₀` and `φ`. -/
theorem homogTaylorPoly_mem (x₀ : CRHeisenberg n) (s : ℕ) (φ : CRHeisenberg n → ℂ) :
    homogTaylorPoly x₀ s φ ∈ homogPolySubmodule n s :=
  leftTranslate_mem_homogPolySubmodule (homogTaylorPolyAtOne_mem s (fun u ↦ φ (x₀ * u))) x₀⁻¹

private lemma euclidVec_eq_sum_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ i : Fin d, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  change v.ofLp j = (∑ i : Fin d, v.ofLp i • EuclideanSpace.single i (1 : ℝ)).ofLp j
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · simp [EuclideanSpace.single]
  · intro i _ hij
    simp [EuclideanSpace.single, hij.symm]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma multilinear_apply_const_eq_sum {k : ℕ}
    (M : ContinuousMultilinearMap ℝ
      (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin (2 * n + 1))) ℂ)
    (v : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    M (fun _ ↦ v) =
      ∑ r : Fin k → Fin (2 * n + 1),
        (∏ m : Fin k, (v (r m) : ℂ)) * M (fun m ↦ EuclideanSpace.single (r m) (1 : ℝ)) := by
  have hfun : (fun _ : Fin k ↦ v) =
      fun _ : Fin k ↦ ∑ i : Fin (2 * n + 1), v i • EuclideanSpace.single i (1 : ℝ) :=
    funext fun _ ↦ euclidVec_eq_sum_single v
  conv_lhs => rw [hfun]
  rw [M.map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [M.map_smul_univ]
  simp [Complex.real_smul]

private lemma iteratedDeriv_ray_eq {g : EuclideanSpace ℝ (Fin (2 * n + 1)) → ℂ}
    {v : EuclideanSpace ℝ (Fin (2 * n + 1))} {R : ℝ} (hv : ‖v‖ < R)
    {N : ℕ} (hg : ContDiffOn ℝ N g (Metric.ball 0 R))
    {k : ℕ} (hk : k ≤ N) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDerivWithin k (fun τ : ℝ ↦ g (τ • v)) (Set.Icc 0 1) t =
      iteratedFDeriv ℝ k g (t • v) (fun _ ↦ v) := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hmaps : Set.MapsTo L (Set.Icc 0 1) (Metric.ball 0 R) := by
    intro τ hτ
    rw [Metric.mem_ball, dist_zero_right]
    change ‖τ • v‖ < R
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
    calc τ * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg v)
      _ = ‖v‖ := one_mul _
      _ < R := hv
  have hball_open : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * n + 1))) R) :=
    Metric.isOpen_ball
  let δ : ℝ := (R - ‖v‖) / (‖v‖ + 1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hv) (by positivity)
  let U : Set ℝ := Set.Ioo (-δ) (1 + δ)
  have hU_open : IsOpen U := isOpen_Ioo
  have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ U := fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hU_maps : Set.MapsTo L U (Metric.ball 0 R) := by
    intro τ hτ
    rw [Metric.mem_ball, dist_zero_right]
    change ‖τ • v‖ < R
    rw [norm_smul, Real.norm_eq_abs]
    have habs : |τ| < 1 + δ := abs_lt.mpr ⟨by linarith [hτ.1], hτ.2⟩
    calc |τ| * ‖v‖ ≤ (1 + δ) * ‖v‖ := mul_le_mul_of_nonneg_right habs.le (norm_nonneg v)
      _ < (1 + δ) * ‖v‖ + δ := by linarith
      _ = R := by
          dsimp [δ]
          field_simp [show (‖v‖ + 1 : ℝ) ≠ 0 by positivity]
          ring
  have hgL_on : ContDiffOn ℝ N (g ∘ L) U := hg.comp L.contDiff.contDiffOn hU_maps
  have h_within_eq : iteratedDerivWithin k (g ∘ L) (Set.Icc 0 1) t =
      iteratedDeriv k (g ∘ L) t := by
    refine iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) ?_ ht
    exact (hgL_on.contDiffAt (hU_open.mem_nhds (hIcc_sub ht))).of_le (by exact_mod_cast hk)
  rw [show (fun τ : ℝ ↦ g (τ • v)) = g ∘ L from rfl, h_within_eq, iteratedDeriv_eq_iteratedFDeriv]
  have hcomp := L.iteratedFDerivWithin_comp_right hg hball_open.uniqueDiffOn
    (hball_open.preimage L.continuous).uniqueDiffOn (x := t) (hmaps ht) (i := k)
    (by exact_mod_cast hk)
  rw [iteratedFDerivWithin_of_isOpen k (hball_open.preimage L.continuous) (hmaps ht),
    iteratedFDerivWithin_of_isOpen k hball_open (hmaps ht)] at hcomp
  rw [hcomp]
  simp [L]

/-- Constant in `CRHeisenberg.norm_sub_homogTaylorPolyAtOne_le`. -/
noncomputable def homogTaylorAtOneConst (n s : ℕ) : ℝ :=
  ((2 * n + 2 : ℝ) ^ (s + 1) / (s.factorial : ℝ)) +
    ∑ k ∈ Finset.range (s + 1), ((2 * n + 1 : ℝ) ^ k / (k.factorial : ℝ))

theorem homogTaylorAtOneConst_pos (n s : ℕ) : 0 < homogTaylorAtOneConst n s := by
  unfold homogTaylorAtOneConst
  refine add_pos_of_pos_of_nonneg (div_pos (by positivity) (Nat.cast_pos.mpr s.factorial_pos)) ?_
  exact Finset.sum_nonneg fun _ _ ↦ div_nonneg (by positivity) (Nat.cast_nonneg _)

/-- Local unweighted homogeneous Taylor remainder estimate at the group identity `1`:
if `ψ ∘ (euclidCoords n).symm` is `C^{s+1}` on the Euclidean ball of radius `2 * min 1 R + 1` and
its iterated Fréchet derivatives up to order `s + 1` are bounded by `M` on `homBall 1 (min 1 R)`,
then `‖ψ y - homogTaylorPolyAtOne s ψ y‖ ≤ homogTaylorAtOneConst n s * M * koranyiNorm y ^ (s + 1)`
whenever `koranyiNorm y ≤ min 1 R`. -/
theorem norm_sub_homogTaylorPolyAtOne_le {s : ℕ} {ψ : CRHeisenberg n → ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M)
    (hdiff : ContDiffOn ℝ (s + 1 : ℕ) (ψ ∘ (euclidCoords n).symm)
      (Metric.ball 0 (2 * min 1 R + 1)))
    (hbound : ∀ z : CRHeisenberg n, koranyiNorm z ≤ min 1 R → ∀ k ≤ s + 1,
      ‖iteratedFDeriv ℝ k (ψ ∘ (euclidCoords n).symm) (euclidCoords n z)‖ ≤ M)
    {y : CRHeisenberg n} (hy : koranyiNorm y ≤ min 1 R) :
    ‖ψ y - homogTaylorPolyAtOne s ψ y‖ ≤
      homogTaylorAtOneConst n s * M * koranyiNorm y ^ (s + 1) := by
  let g : EuclideanSpace ℝ (Fin (2 * n + 1)) → ℂ := ψ ∘ (euclidCoords n).symm
  let v : EuclideanSpace ℝ (Fin (2 * n + 1)) := euclidCoords n y
  have hy1 : koranyiNorm y ≤ 1 := hy.trans (min_le_left 1 R)
  have hy_nn : 0 ≤ koranyiNorm y := koranyiNorm_nonneg y
  have hv_le_2K : ‖v‖ ≤ 2 * koranyiNorm y := by
    have h1 := norm_euclidCoords_le_koranyiNorm_mul y
    dsimp [v]; nlinarith
  have hv_ball : ‖v‖ < 2 * min 1 R + 1 := by linarith
  let f_ray : ℝ → ℂ := fun τ ↦ g (τ • v)
  have hf_diff : ContDiffOn ℝ (s + 1 : ℕ) f_ray (Set.Icc 0 1) := by
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight v
    refine hdiff.comp L.contDiff.contDiffOn fun τ hτ ↦ ?_
    rw [Metric.mem_ball, dist_zero_right]
    change ‖τ • v‖ < 2 * min 1 R + 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
    calc τ * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg v)
      _ < 2 * min 1 R + 1 := by simpa using hv_ball
  have h_ray_bound : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (s + 1) f_ray (Set.Icc 0 1) τ‖ ≤ M * ‖v‖ ^ (s + 1) := by
    intro τ hτ
    rw [iteratedDeriv_ray_eq hv_ball hdiff le_rfl hτ]
    let z : CRHeisenberg n := (euclidCoords n).symm (τ • v)
    have hz_eq : euclidCoords n z = τ • v := (euclidCoords n).apply_symm_apply _
    have hz_K : koranyiNorm z ≤ koranyiNorm y := by
      refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) hy_nn ?_
      have hzh : ‖z.horiz‖ ^ 2 = τ ^ 2 * ‖y.horiz‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hre : (z.horiz j).re = τ * (y.horiz j).re := by
          rw [← coords_re, ← euclidCoords_apply, hz_eq, PiLp.smul_apply, smul_eq_mul,
            euclidCoords_apply, coords_re]
        have him : (z.horiz j).im = τ * (y.horiz j).im := by
          rw [← coords_im, ← euclidCoords_apply, hz_eq, PiLp.smul_apply, smul_eq_mul,
            euclidCoords_apply, coords_im]
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply, hre, him]
        ring
      have hzv : z.vert = τ * y.vert := by
        rw [← coords_vert, ← euclidCoords_apply, hz_eq, PiLp.smul_apply, smul_eq_mul,
          euclidCoords_apply, coords_vert]
      rw [show koranyiNorm z ^ 4 = (koranyiNorm z ^ 2) ^ 2 by ring,
        show koranyiNorm y ^ 4 = (koranyiNorm y ^ 2) ^ 2 by ring,
        koranyiNorm_def, koranyiNorm_def,
        Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
        Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
        show ‖z.horiz‖ ^ 4 = (‖z.horiz‖ ^ 2) ^ 2 by ring, hzh, hzv]
      have hτ2 : τ ^ 2 ≤ 1 := by nlinarith [hτ.1, hτ.2]
      have hτ4 : τ ^ 4 ≤ 1 := by nlinarith [hτ2, sq_nonneg τ]
      nlinarith [pow_nonneg (norm_nonneg y.horiz) 4, sq_nonneg y.vert]
    rw [← hz_eq]
    calc ‖iteratedFDeriv ℝ (s + 1) g (euclidCoords n z) (fun _ ↦ v)‖
        ≤ ‖iteratedFDeriv ℝ (s + 1) g (euclidCoords n z)‖ * ∏ _ : Fin (s + 1), ‖v‖ :=
          (iteratedFDeriv ℝ (s + 1) g (euclidCoords n z)).le_opNorm _
      _ ≤ M * ‖v‖ ^ (s + 1) := by
          rw [Finset.prod_const, Finset.card_fin]
          exact mul_le_mul_of_nonneg_right (hbound z (hz_K.trans hy) (s + 1) le_rfl)
            (pow_nonneg (norm_nonneg v) _)
  have htaylor := taylor_mean_remainder_bound (n := s) hf_diff
    (Set.right_mem_Icc.mpr zero_le_one) h_ray_bound
  simp only [sub_zero, one_pow, mul_one] at htaylor
  have hf1 : f_ray 1 = ψ y := by
    change ψ ((euclidCoords n).symm ((1 : ℝ) • v)) = ψ y
    rw [one_smul, show v = euclidCoords n y from rfl, (euclidCoords n).symm_apply_apply]
  have hT_eq : taylorWithinEval f_ray s (Set.Icc 0 1) 0 1 =
      homogTaylorPolyAtOne s ψ y +
        ∑ k ∈ Finset.range (s + 1),
          ((k.factorial : ℝ)⁻¹ : ℂ) *
            ∑ r : Fin k → Fin (2 * n + 1),
              if s < ∑ m : Fin k, coordHomogWeight n (r m) then
                (∏ m : Fin k, (v (r m) : ℂ)) *
                  iteratedFDeriv ℝ k g 0 (fun m ↦ EuclideanSpace.single (r m) (1 : ℝ))
              else 0 := by
    rw [taylor_within_apply, homogTaylorPolyAtOne_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ s + 1 := (Finset.mem_range.mp hk).le
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
    rw [sub_zero, one_pow, mul_one, iteratedDeriv_ray_eq hv_ball hdiff hk_le h0_mem,
      zero_smul, Complex.real_smul, multilinear_apply_const_eq_sum, Complex.ofReal_inv,
      ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hle : (∑ m : Fin k, coordHomogWeight n (r m)) ≤ s
    · have hnot : ¬ (s < ∑ m : Fin k, coordHomogWeight n (r m)) := not_lt.mpr hle
      simp only [hle, hnot, ite_true, ite_false, add_zero]
      rfl
    · have hlt : s < ∑ m : Fin k, coordHomogWeight n (r m) := lt_of_not_ge hle
      simp only [hle, hlt, ite_true, ite_false, zero_add]
      rfl
  let highTerms : ℂ := ∑ k ∈ Finset.range (s + 1),
    ((k.factorial : ℝ)⁻¹ : ℂ) *
      ∑ r : Fin k → Fin (2 * n + 1),
        if s < ∑ m : Fin k, coordHomogWeight n (r m) then
          (∏ m : Fin k, (v (r m) : ℂ)) *
            iteratedFDeriv ℝ k g 0 (fun m ↦ EuclideanSpace.single (r m) (1 : ℝ))
        else 0
  have hsub_split : ψ y - homogTaylorPolyAtOne s ψ y =
      (f_ray 1 - taylorWithinEval f_ray s (Set.Icc 0 1) 0 1) + highTerms := by
    rw [hf1, hT_eq]; ring
  have hrem1 : ‖f_ray 1 - taylorWithinEval f_ray s (Set.Icc 0 1) 0 1‖ ≤
      ((2 * n + 2 : ℝ) ^ (s + 1) / (s.factorial : ℝ)) * M * koranyiNorm y ^ (s + 1) := by
    have hv_pow : ‖v‖ ^ (s + 1) ≤ (2 * n + 2 : ℝ) ^ (s + 1) * koranyiNorm y ^ (s + 1) := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg v) ?_ (s + 1)
      have hn : (2 : ℝ) ≤ 2 * n + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      calc ‖v‖ ≤ 2 * koranyiNorm y := hv_le_2K
        _ ≤ (2 * n + 2 : ℝ) * koranyiNorm y := mul_le_mul_of_nonneg_right hn hy_nn
    calc ‖f_ray 1 - taylorWithinEval f_ray s (Set.Icc 0 1) 0 1‖
        ≤ M * ‖v‖ ^ (s + 1) / (s.factorial : ℝ) := htaylor
      _ ≤ M * ((2 * n + 2 : ℝ) ^ (s + 1) * koranyiNorm y ^ (s + 1)) / (s.factorial : ℝ) := by
          gcongr
      _ = ((2 * n + 2 : ℝ) ^ (s + 1) / (s.factorial : ℝ)) * M * koranyiNorm y ^ (s + 1) := by
          ring
  have hhigh_bound : ‖highTerms‖ ≤
      (∑ k ∈ Finset.range (s + 1), ((2 * n + 1 : ℝ) ^ k / (k.factorial : ℝ))) *
        M * koranyiNorm y ^ (s + 1) := by
    dsimp [highTerms]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have hk_le : k ≤ s + 1 := (Finset.mem_range.mp hk).le
    have hnorm_fac : ‖((k.factorial : ℂ)⁻¹)‖ = (k.factorial : ℝ)⁻¹ := by
      rw [norm_inv, Complex.norm_natCast]
    rw [norm_mul, hnorm_fac]
    have h0_K : koranyiNorm (1 : CRHeisenberg n) ≤ min 1 R := by
      rw [koranyiNorm_one]; exact le_min zero_le_one hR.le
    have hD0 : ‖iteratedFDeriv ℝ k g 0‖ ≤ M := by
      have he1 : euclidCoords n (1 : CRHeisenberg n) = 0 := by
        ext i; rw [euclidCoords_apply, PiLp.zero_apply]
        generalize h : (coordIdxEquiv n).symm i = idx
        have hi := (Equiv.symm_apply_eq _).mp h; subst hi
        rcases idx with (j | j) | ⟨⟩
        · rw [coords_re]; simp
        · rw [coords_im]; simp
        · rw [coords_vert]; simp
      simpa [he1] using hbound 1 h0_K k hk_le
    have hinner : ‖∑ r : Fin k → Fin (2 * n + 1),
        if s < ∑ m : Fin k, coordHomogWeight n (r m) then
          (∏ m : Fin k, (v (r m) : ℂ)) *
            iteratedFDeriv ℝ k g 0 (fun m ↦ EuclideanSpace.single (r m) (1 : ℝ))
        else 0‖ ≤ (2 * n + 1 : ℝ) ^ k * M * koranyiNorm y ^ (s + 1) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ r : Fin k → Fin (2 * n + 1),
          ‖if s < ∑ m : Fin k, coordHomogWeight n (r m) then
            (∏ m : Fin k, (v (r m) : ℂ)) *
              iteratedFDeriv ℝ k g 0 (fun m ↦ EuclideanSpace.single (r m) (1 : ℝ))
          else 0‖ ≤ M * koranyiNorm y ^ (s + 1) := fun r ↦ by
        split_ifs with hr
        · rw [norm_mul, norm_prod]
          have hprod_le : (∏ m : Fin k, ‖(v (r m) : ℂ)‖) ≤ koranyiNorm y ^ (s + 1) := by
            have h1 : (∏ m : Fin k, ‖(v (r m) : ℂ)‖) ≤
                ∏ m : Fin k, koranyiNorm y ^ coordHomogWeight n (r m) := by
              gcongr with m
              rw [Complex.norm_real, Real.norm_eq_abs]
              exact abs_euclidCoord_le_koranyiNorm_pow y (r m)
            rw [Finset.prod_pow_eq_pow_sum] at h1
            exact h1.trans (pow_le_pow_of_le_one hy_nn hy1 (Nat.succ_le_of_lt hr))
          have hM_app : ‖iteratedFDeriv ℝ k g 0 (fun m ↦ EuclideanSpace.single (r m) (1 : ℝ))‖ ≤
              M := by
            have hp1 : (∏ m : Fin k, ‖EuclideanSpace.single (r m) (1 : ℝ)‖) = 1 := by
              refine Finset.prod_eq_one fun m _ ↦ ?_
              rw [EuclideanSpace.single, PiLp.norm_single, norm_one]
            calc ‖iteratedFDeriv ℝ k g 0 (fun m ↦ EuclideanSpace.single (r m) (1 : ℝ))‖
                ≤ ‖iteratedFDeriv ℝ k g 0‖ *
                    ∏ m : Fin k, ‖EuclideanSpace.single (r m) (1 : ℝ)‖ :=
                  (iteratedFDeriv ℝ k g 0).le_opNorm _
              _ = ‖iteratedFDeriv ℝ k g 0‖ := by rw [hp1, mul_one]
              _ ≤ M := hD0
          calc (∏ m : Fin k, ‖(v (r m) : ℂ)‖) *
                ‖iteratedFDeriv ℝ k g 0 (fun m ↦ EuclideanSpace.single (r m) (1 : ℝ))‖
              ≤ koranyiNorm y ^ (s + 1) * M :=
                mul_le_mul hprod_le hM_app (norm_nonneg _) (pow_nonneg hy_nn _)
            _ = M * koranyiNorm y ^ (s + 1) := mul_comm _ _
        · rw [norm_zero]; exact mul_nonneg hM (pow_nonneg hy_nn _)
      calc (∑ r : Fin k → Fin (2 * n + 1), _)
          ≤ ∑ _r : Fin k → Fin (2 * n + 1), M * koranyiNorm y ^ (s + 1) :=
            Finset.sum_le_sum fun r _ ↦ hterm r
        _ = (Fintype.card (Fin k → Fin (2 * n + 1)) : ℝ) * (M * koranyiNorm y ^ (s + 1)) := by
            simp
        _ = (2 * n + 1 : ℝ) ^ k * M * koranyiNorm y ^ (s + 1) := by
            simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add,
              Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
            ring
    calc (k.factorial : ℝ)⁻¹ * _
        ≤ (k.factorial : ℝ)⁻¹ * ((2 * n + 1 : ℝ) ^ k * M * koranyiNorm y ^ (s + 1)) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = ((2 * n + 1 : ℝ) ^ k / (k.factorial : ℝ)) * M * koranyiNorm y ^ (s + 1) := by ring
  rw [hsub_split]
  refine (norm_add_le _ _).trans ?_
  calc _ ≤ ((2 * n + 2 : ℝ) ^ (s + 1) / (s.factorial : ℝ)) * M * koranyiNorm y ^ (s + 1) +
          (∑ k ∈ Finset.range (s + 1), ((2 * n + 1 : ℝ) ^ k / (k.factorial : ℝ))) *
            M * koranyiNorm y ^ (s + 1) := add_le_add hrem1 hhigh_bound
    _ = homogTaylorAtOneConst n s * M * koranyiNorm y ^ (s + 1) := by
        unfold homogTaylorAtOneConst; ring

/-- Constant in `CRHeisenberg.norm_sub_homogTaylorPoly_le`. -/
noncomputable def homogTaylorConst (n s : ℕ) : ℝ :=
  4 ^ (s + 1) * homogTaylorAtOneConst n s

theorem homogTaylorConst_pos (n s : ℕ) : 0 < homogTaylorConst n s := by
  unfold homogTaylorConst
  exact mul_pos (by positivity) (homogTaylorAtOneConst_pos n s)

/-- Weighted local homogeneous Taylor remainder estimate centered at any `x₀ : CRHeisenberg n`
for smooth functions `φ`: if `(1 + koranyiNorm z) ^ k * ‖iteratedFDeriv ℝ k (φ ∘ euclidCoords⁻¹)
(euclidCoords z)‖ ≤ M` for all `z` with `koranyiNorm (x₀⁻¹ * z) ≤ min 1 R` and `k ≤ s + 1`, then
`‖φ x - homogTaylorPoly x₀ s φ x‖ ≤ homogTaylorConst n s * M * koranyiNorm (x₀⁻¹ * x) ^ (s + 1)`. -/
theorem norm_sub_homogTaylorPoly_le {x₀ : CRHeisenberg n} {s : ℕ} {φ : CRHeisenberg n → ℂ}
    {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hsmooth : ContDiff ℝ (s + 1 : ℕ) (φ ∘ (euclidCoords n).symm))
    (hbound : ∀ z : CRHeisenberg n, koranyiNorm (x₀⁻¹ * z) ≤ min 1 R → ∀ k ≤ s + 1,
      (1 + koranyiNorm z) ^ k *
        ‖iteratedFDeriv ℝ k (φ ∘ (euclidCoords n).symm) (euclidCoords n z)‖ ≤ M)
    {x : CRHeisenberg n} (hx : koranyiNorm (x₀⁻¹ * x) ≤ min 1 R) :
    ‖φ x - homogTaylorPoly x₀ s φ x‖ ≤
      homogTaylorConst n s * M * koranyiNorm (x₀⁻¹ * x) ^ (s + 1) := by
  let g : EuclideanSpace ℝ (Fin (2 * n + 1)) → ℂ := φ ∘ (euclidCoords n).symm
  let ψ : CRHeisenberg n → ℂ := fun u ↦ φ (x₀ * u)
  -- Express `ψ ∘ (euclidCoords n).symm` as `g(A u + b)` where `A` is the left-multiplication shear.
  let shear : EuclideanSpace ℝ (Fin (2 * n + 1)) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ 2 * ∑ j : Fin n,
          ((x₀.horiz j).im * v (coordIdxEquiv n (Sum.inl (Sum.inl j))) -
            (x₀.horiz j).re * v (coordIdxEquiv n (Sum.inl (Sum.inr j))))
        map_add' := fun u v ↦ by
          simp only [PiLp.add_apply, mul_add, mul_sub, Finset.sum_add_distrib,
            Finset.sum_sub_distrib]; ring
        map_smul' := fun c u ↦ by
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring }
      (2 * koranyiNorm x₀) fun v ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        let p : CRHeisenberg n := (euclidCoords n).symm v
        have hp_sum : 2 * ∑ j : Fin n,
            ((x₀.horiz j).im * v (coordIdxEquiv n (Sum.inl (Sum.inl j))) -
              (x₀.horiz j).re * v (coordIdxEquiv n (Sum.inl (Sum.inr j)))) =
            2 * (inner ℂ p.horiz x₀.horiz).im := by rw [inner_im_eq_sum]; congr 1
        rw [Real.norm_eq_abs, hp_sum, abs_mul, abs_of_pos (zero_lt_two' ℝ)]
        have hp_norm : ‖p.horiz‖ ≤ ‖v‖ := le_of_sq_le_sq (by
          have hsq := norm_euclidCoords_sq p
          rw [(euclidCoords n).apply_symm_apply v] at hsq; nlinarith [sq_nonneg p.vert])
          (norm_nonneg _)
        have him : |(inner ℂ p.horiz x₀.horiz).im| ≤ koranyiNorm x₀ * ‖v‖ :=
          (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans
            ((mul_le_mul hp_norm (norm_horiz_le_koranyiNorm x₀) (norm_nonneg _)
              (norm_nonneg _)).trans_eq (mul_comm _ _)))
        linarith
  let A : EuclideanSpace ℝ (Fin (2 * n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)) :=
    ContinuousLinearMap.id ℝ _ +
      shear.smulRight (EuclideanSpace.single (Fin.last (2 * n)) (1 : ℝ))
  have hA_norm : ‖A‖ ≤ 2 * (1 + koranyiNorm x₀) := by
    have hshear : ‖shear‖ ≤ 2 * koranyiNorm x₀ :=
      LinearMap.mkContinuous_norm_le _ (mul_nonneg zero_le_two (koranyiNorm_nonneg x₀)) _
    have hsm : ‖shear.smulRight (EuclideanSpace.single (Fin.last (2 * n)) (1 : ℝ))‖ ≤
        2 * koranyiNorm x₀ := by
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg zero_le_two (koranyiNorm_nonneg x₀)) fun v ↦ ?_
      rw [ContinuousLinearMap.smulRight_apply, norm_smul, EuclideanSpace.single, PiLp.norm_single,
        norm_one, mul_one, Real.norm_eq_abs]
      exact (shear.le_opNorm v).trans (mul_le_mul_of_nonneg_right hshear (norm_nonneg v))
    have h := (norm_add_le (ContinuousLinearMap.id ℝ _) _).trans
      (add_le_add ContinuousLinearMap.norm_id_le hsm)
    dsimp [A]; linarith
  have hpt_mul : ∀ u : CRHeisenberg n,
      A (euclidCoords n u) + euclidCoords n x₀ = euclidCoords n (x₀ * u) := fun u ↦ by
    ext i
    simp only [A, add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.single, PiLp.single_apply, euclidCoords_apply]
    generalize h : (coordIdxEquiv n).symm i = idx
    have hi := (Equiv.symm_apply_eq _).mp h; subst hi
    rcases idx with (j | j) | ⟨⟩
    · have hne : coordIdxEquiv n (Sum.inl (Sum.inl j)) ≠ Fin.last (2 * n) := by
        rw [← coordIdxEquiv_inr n]; intro he; cases (coordIdxEquiv n).injective he
      simp [hne, add_comm]
    · have hne : coordIdxEquiv n (Sum.inl (Sum.inr j)) ≠ Fin.last (2 * n) := by
        rw [← coordIdxEquiv_inr n]; intro he; cases (coordIdxEquiv n).injective he
      simp [hne, add_comm]
    · simp only [coordIdxEquiv_inr n, ite_true, mul_one]
      rw [← coordIdxEquiv_inr n, coords_vert, coords_vert, coords_vert, mul_vert]
      have hsh : shear (euclidCoords n u) = 2 * (inner ℂ u.horiz x₀.horiz).im := by
        dsimp [shear]
        simp only [coords_re, coords_im, inner_im_eq_sum]
      rw [hsh]; ring
  have hcomp_eq : ψ ∘ (euclidCoords n).symm = fun v ↦ g (A v + euclidCoords n x₀) := by
    ext v
    change φ (x₀ * (euclidCoords n).symm v) = φ ((euclidCoords n).symm (A v + euclidCoords n x₀))
    congr 1
    apply (euclidCoords n).injective
    have hv := hpt_mul ((euclidCoords n).symm v)
    rw [(euclidCoords n).apply_symm_apply] at hv
    rw [← hv, (euclidCoords n).apply_symm_apply]
  have hψ_smooth : ContDiff ℝ (s + 1 : ℕ) (ψ ∘ (euclidCoords n).symm) := by
    rw [hcomp_eq]
    exact hsmooth.comp (A.contDiff.add contDiff_const)
  have hψ_bound : ∀ u : CRHeisenberg n, koranyiNorm u ≤ min 1 R → ∀ k ≤ s + 1,
      ‖iteratedFDeriv ℝ k (ψ ∘ (euclidCoords n).symm) (euclidCoords n u)‖ ≤
        4 ^ (s + 1) * M := by
    intro u hu k hk
    have hu1 : koranyiNorm u ≤ 1 := hu.trans (min_le_left 1 R)
    have h1x0_le : 1 + koranyiNorm x₀ ≤ 2 * (1 + koranyiNorm (x₀ * u)) := by
      have htri : koranyiNorm x₀ ≤ koranyiNorm (x₀ * u) + koranyiNorm u⁻¹ := by
        simpa [mul_assoc] using koranyiNorm_mul_le (x₀ * u) u⁻¹
      rw [koranyiNorm_inv] at htri
      linarith [koranyiNorm_nonneg (x₀ * u)]
    have hA_le : ‖A‖ ≤ 4 * (1 + koranyiNorm (x₀ * u)) := by linarith
    have hderiv_eq : iteratedFDeriv ℝ k (ψ ∘ (euclidCoords n).symm) (euclidCoords n u) =
        (iteratedFDeriv ℝ k g (euclidCoords n (x₀ * u))).compContinuousLinearMap
          (fun _ ↦ A) := by
      have hadd : ContDiff ℝ (s + 1 : ℕ) (fun w ↦ g (w + euclidCoords n x₀)) :=
        hsmooth.comp (contDiff_id.add contDiff_const)
      have hc := A.iteratedFDeriv_comp_right hadd (euclidCoords n u) (i := k)
        (by exact_mod_cast hk)
      rw [hcomp_eq, show (fun v ↦ g (A v + euclidCoords n x₀)) =
        (fun w ↦ g (w + euclidCoords n x₀)) ∘ A from rfl, hc, iteratedFDeriv_comp_add_right,
        hpt_mul u]
    rw [hderiv_eq]
    have hnorm_comp : ‖(iteratedFDeriv ℝ k g (euclidCoords n (x₀ * u))).compContinuousLinearMap
        (fun _ ↦ A)‖ ≤ ‖iteratedFDeriv ℝ k g (euclidCoords n (x₀ * u))‖ * ‖A‖ ^ k := by
      simpa [Finset.prod_const, Finset.card_fin] using
        (iteratedFDeriv ℝ k g (euclidCoords n (x₀ * u))).norm_compContinuousLinearMap_le
          (fun _ ↦ A)
    have hAk : ‖A‖ ^ k ≤ 4 ^ (s + 1) * (1 + koranyiNorm (x₀ * u)) ^ k := by
      have h1_nn : 0 ≤ (1 + koranyiNorm (x₀ * u)) ^ k :=
        pow_nonneg (by linarith [koranyiNorm_nonneg (x₀ * u)]) k
      calc ‖A‖ ^ k ≤ (4 * (1 + koranyiNorm (x₀ * u))) ^ k :=
            pow_le_pow_left₀ (norm_nonneg A) hA_le k
        _ = 4 ^ k * (1 + koranyiNorm (x₀ * u)) ^ k := mul_pow _ _ _
        _ ≤ 4 ^ (s + 1) * (1 + koranyiNorm (x₀ * u)) ^ k :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hk) h1_nn
    have hbu := hbound (x₀ * u) (by simpa [inv_mul_cancel_left] using hu) k hk
    calc ‖(iteratedFDeriv ℝ k g (euclidCoords n (x₀ * u))).compContinuousLinearMap (fun _ ↦ A)‖
        ≤ ‖iteratedFDeriv ℝ k g (euclidCoords n (x₀ * u))‖ *
            (4 ^ (s + 1) * (1 + koranyiNorm (x₀ * u)) ^ k) :=
          hnorm_comp.trans (mul_le_mul_of_nonneg_left hAk (norm_nonneg _))
      _ = 4 ^ (s + 1) * ((1 + koranyiNorm (x₀ * u)) ^ k *
            ‖iteratedFDeriv ℝ k g (euclidCoords n (x₀ * u))‖) := by ring
      _ ≤ 4 ^ (s + 1) * M := mul_le_mul_of_nonneg_left hbu (by positivity)
  have h1 := norm_sub_homogTaylorPolyAtOne_le (s := s) (ψ := ψ) hR (by positivity)
    hψ_smooth.contDiffOn hψ_bound hx
  have hψ_eval : ψ (x₀⁻¹ * x) = φ x := by dsimp [ψ]; rw [mul_inv_cancel_left]
  rw [homogTaylorPoly_def, ← hψ_eval]
  refine h1.trans_eq ?_
  unfold homogTaylorConst
  ring

end HomogeneousTaylor

/-! ### 3. Uniform Weighted $L^2(w\,dV)$ Norm Equivalence on $\mathcal{P}_s(\mathbb{H}^n)$ -/

section WeightedNormEquiv

variable {n : ℕ}

private lemma continuous_koranyiNorm_aux : Continuous (koranyiNorm (n := n)) := by
  have heq : (koranyiNorm (n := n)) = fun p ↦ dist p 1 := funext fun p ↦ (dist_one_right p).symm
  rw [heq]
  exact continuous_id.dist continuous_const

private lemma continuous_homogPoly {s : ℕ} {P : CRHeisenberg n → ℂ}
    (hP : P ∈ homogPolySubmodule n s) : Continuous P := by
  have hprod_cont : ∀ (S : Finset (Fin n)) (F : Fin n → CRHeisenberg n → ℂ),
      (∀ i ∈ S, Continuous (F i)) → Continuous (fun p ↦ ∏ i ∈ S, F i p) := by
    intro S F hF
    classical
    induction S using Finset.induction_on with
    | empty => simpa using (continuous_const : Continuous fun _ : CRHeisenberg n ↦ (1 : ℂ))
    | insert a S ha ih =>
        have hfn : (fun p : CRHeisenberg n ↦ ∏ i ∈ insert a S, F i p) =
            fun p ↦ F a p * ∏ i ∈ S, F i p :=
          funext fun p ↦ Finset.prod_insert ha
        rw [hfn]
        exact (hF a (Finset.mem_insert_self a S)).mul
          (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
  induction hP using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨J, _, rfl⟩
      change Continuous (homogMonomial J)
      have hfn : homogMonomial J = fun p : CRHeisenberg n ↦
          (∏ k : Fin n, p.horiz k ^ J.hol k) * (∏ k : Fin n, conj (p.horiz k) ^ J.anti k) *
            (p.vert : ℂ) ^ J.vert := funext fun p ↦ homogMonomial_def J p
      rw [hfn]
      refine Continuous.mul (Continuous.mul ?_ ?_) ?_
      · refine hprod_cont Finset.univ (fun k p ↦ p.horiz k ^ J.hol k) fun k _ ↦ ?_
        have hk : Continuous (fun p : CRHeisenberg n ↦ p.horiz k) :=
          (continuous_apply k).comp ((PiLp.continuous_ofLp 2 _).comp (continuous_horiz (n := n)))
        exact hk.pow (J.hol k)
      · refine hprod_cont Finset.univ (fun k p ↦ conj (p.horiz k) ^ J.anti k) fun k _ ↦ ?_
        have hk : Continuous (fun p : CRHeisenberg n ↦ conj (p.horiz k)) :=
          Complex.continuous_conj.comp ((continuous_apply k).comp
            ((PiLp.continuous_ofLp 2 _).comp (continuous_horiz (n := n))))
        exact hk.pow (J.anti k)
      · exact (Complex.continuous_ofReal.comp (continuous_vert (n := n))).pow J.vert
  | zero => exact continuous_const
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact continuous_const.mul hx

/-- Continuity of elements of `homogPolySubmodule n s`. -/
theorem continuous_of_mem_homogPolySubmodule {s : ℕ} {P : CRHeisenberg n → ℂ}
    (hP : P ∈ homogPolySubmodule n s) : Continuous P :=
  continuous_homogPoly hP

private lemma eq_zero_of_eqOn_ball_homogPoly {s : ℕ} {P : CRHeisenberg n → ℂ}
    (hP : P ∈ homogPolySubmodule n s) {r : ℝ} (hr : 0 < r)
    (hball : ∀ p, koranyiNorm p < r → P p = 0) : P = 0 := by
  ext p
  have hpoly : ∀ {m : ℕ} {Q : CRHeisenberg n → ℂ}, Q ∈ homogPolySubmodule n m →
      ∃ q : Polynomial ℂ, ∀ t : ℝ, Q (dilation t p) = q.eval (t : ℂ) := by
    intro m Q hQ
    induction hQ using Submodule.span_induction with
    | mem x hx =>
        rcases hx with ⟨J, _, rfl⟩
        refine ⟨Polynomial.C (homogMonomial J p) * Polynomial.X ^ J.homogDegree, fun t ↦ ?_⟩
        change homogMonomial J (dilation t p) = _
        rw [homogMonomial_dilation, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X, Complex.ofReal_pow, mul_comm]
    | zero => exact ⟨0, fun _ ↦ by simp⟩
    | add x y _ _ hx hy =>
        rcases hx with ⟨qx, hqx⟩; rcases hy with ⟨qy, hqy⟩
        exact ⟨qx + qy, fun t ↦ by simp [hqx t, hqy t]⟩
    | smul c x _ hx =>
        rcases hx with ⟨qx, hqx⟩
        exact ⟨Polynomial.C c * qx, fun t ↦ by simp [hqx t]⟩
  obtain ⟨q, hq⟩ := hpoly hP
  have hq_zero : q = 0 := by
    by_contra hq_ne
    let δ : ℝ := r / (koranyiNorm p + 1)
    have hδ_pos : 0 < δ := div_pos hr (by linarith [koranyiNorm_nonneg p])
    let S : Finset ℂ := (Finset.range (q.natDegree + 1)).image
      (fun m : ℕ ↦ ((δ / ((m : ℝ) + 2) : ℝ) : ℂ))
    have hcard : S.card = q.natDegree + 1 := by
      rw [Finset.card_image_of_injective, Finset.card_range]
      intro a b hab
      have hre := Complex.ofReal_injective hab
      have ha_pos : (0 : ℝ) < (a : ℝ) + 2 := by positivity
      have hb_pos : (0 : ℝ) < (b : ℝ) + 2 := by positivity
      have hdiv := (div_eq_div_iff ha_pos.ne' hb_pos.ne').mp hre
      have heq : (a : ℝ) = (b : ℝ) := by nlinarith [hδ_pos]
      exact Nat.cast_injective heq
    have hsub : S.val ⊆ q.roots := by
      rw [Multiset.subset_iff]
      intro z hz
      rw [Finset.mem_val, Finset.mem_image] at hz
      rcases hz with ⟨m, _, rfl⟩
      rw [Polynomial.mem_roots hq_ne, Polynomial.IsRoot.def, ← hq]
      apply hball
      let t : ℝ := δ / ((m : ℝ) + 2)
      have ht_pos : 0 < t := div_pos hδ_pos (by positivity)
      have ht_lt : t < δ := div_lt_self hδ_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
      rw [koranyiNorm_dilation, abs_of_pos ht_pos]
      calc t * koranyiNorm p ≤ δ * koranyiNorm p :=
            mul_le_mul_of_nonneg_right ht_lt.le (koranyiNorm_nonneg p)
        _ < δ * (koranyiNorm p + 1) := by nlinarith [hδ_pos]
        _ = r := div_mul_cancel₀ r (by linarith [koranyiNorm_nonneg p])
    have hle : S.card ≤ q.natDegree :=
      (Multiset.card_le_card (Multiset.le_iff_subset S.nodup |>.mpr hsub)).trans
        (Polynomial.card_roots' q)
    rw [hcard] at hle
    omega
  have h1 := hq 1
  rw [dilation_one, MonoidHom.id_apply, hq_zero, Polynomial.eval_zero] at h1
  exact h1

/-- Uniform equivalence of weighted $L^2(w\,dV)$ norms and uniform ball norms on
$\mathcal{P}_s(\mathbb{H}^n)$: for every $0 < c \le 1$ and $C_0 \ge 1$, there exist constants
$A_1, A_2 > 0$ depending only on $(n, s, c, C_0)$ such that for every measurable weight
$w : \mathbb{H}^n \to \mathbb{R}$ with $0 \le w \le 1$, $\mathrm{supp}(w) \subseteq
\overline{B}(1, C_0)$, and $w \ge c$ on $B(1, 1)$, and every $P \in \mathcal{P}_s(\mathbb{H}^n)$
and $x \in \overline{B}(1, C_0)$,
`‖P x‖ ≤ A₁ * √(∫ y, ‖P y‖^2 * w y dV)` and
`√(∫ y, ‖P y‖^2 * w y dV) ≤ A₂ * sSup ((fun y ↦ ‖P y‖) '' closedBall 1 C₀)`. -/
theorem uniform_weighted_l2_norm_equiv_homogPoly (n s : ℕ) {c C₀ : ℝ} (hc : 0 < c)
    (hC₀ : 1 ≤ C₀) :
    ∃ A₁ A₂ : ℝ, 0 < A₁ ∧ 0 < A₂ ∧
      ∀ (w : CRHeisenberg n → ℝ),
        Measurable w →
        (∀ y, 0 ≤ w y ∧ w y ≤ 1) →
        (∀ y, C₀ < koranyiNorm y → w y = 0) →
        (∀ y, koranyiNorm y < 1 → c ≤ w y) →
        ∀ P ∈ homogPolySubmodule n s,
          (∀ x, koranyiNorm x ≤ C₀ →
            ‖P x‖ ≤ A₁ * Real.sqrt (∫ y : CRHeisenberg n, ‖P y‖ ^ 2 * w y
              ∂HomogeneousGroup.haarMeasure (CRHeisenberg n))) ∧
          Real.sqrt (∫ y : CRHeisenberg n, ‖P y‖ ^ 2 * w y
            ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) ≤
            A₂ * sSup ((fun y ↦ ‖P y‖) '' {y : CRHeisenberg n | koranyiNorm y ≤ C₀}) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let B₁ : Set (CRHeisenberg n) := {y : CRHeisenberg n | koranyiNorm y < 1}
  let BC : Set (CRHeisenberg n) := {y : CRHeisenberg n | koranyiNorm y ≤ C₀}
  have hB₁_open : IsOpen B₁ := isOpen_lt continuous_koranyiNorm_aux continuous_const
  have hB₁_meas : MeasurableSet B₁ := hB₁_open.measurableSet
  have hBC_closed : IsClosed BC := isClosed_le continuous_koranyiNorm_aux continuous_const
  have hBC_meas : MeasurableSet BC := hBC_closed.measurableSet
  have hBC_compact : IsCompact BC := by
    have hsub : euclidCoords n '' BC ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n + 1))) ((1 + C₀) ^ 2) := by
      rintro _ ⟨y, hy, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hy' : koranyiNorm y ≤ C₀ := hy
      exact (norm_euclidCoords_le_sq_one_add_koranyiNorm y).trans
        (pow_le_pow_left₀ (by linarith [koranyiNorm_nonneg y]) (by linarith [hy']) 2)
    have hclosed_im : IsClosed (euclidCoords n '' BC) :=
      (euclidCoords n).isClosedMap _ hBC_closed
    have hcomp_im : IsCompact (euclidCoords n '' BC) :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (2 * n + 1))) _).of_isClosed_subset
        hclosed_im hsub
    simpa [Set.preimage_image_eq _ (euclidCoords n).injective] using
      hcomp_im.image (euclidCoords n).symm.continuous
  have hB₁_sub_BC : B₁ ⊆ BC := fun y hy ↦ hy.le.trans hC₀
  have hμ_BC_lt_top : μ BC < ⊤ := hBC_compact.measure_lt_top
  have : CompactSpace BC := isCompact_iff_compactSpace.mp hBC_compact
  have h1_mem_BC : (1 : CRHeisenberg n) ∈ BC := by
    change koranyiNorm (1 : CRHeisenberg n) ≤ C₀
    rw [koranyiNorm_one]; linarith
  have : Nonempty BC := ⟨⟨1, h1_mem_BC⟩⟩
  let toBCF : homogPolySubmodule n s →ₗ[ℂ] BoundedContinuousFunction BC ℂ :=
    { toFun := fun P ↦ BoundedContinuousFunction.mkOfCompact
        ⟨fun y ↦ P.1 y.1, (continuous_homogPoly P.2).comp continuous_subtype_val⟩
      map_add' := fun P Q ↦ by ext y; rfl
      map_smul' := fun a P ↦ by ext y; rfl }
  let V : Submodule ℂ (BoundedContinuousFunction BC ℂ) := LinearMap.range toBCF
  have : FiniteDimensional ℂ V := Module.Finite.range toBCF
  let μ_B₁ : Measure B₁ := μ.comap Subtype.val
  have h_emb_B₁ : MeasurableEmbedding (Subtype.val : B₁ → CRHeisenberg n) :=
    MeasurableEmbedding.subtype_coe hB₁_meas
  have hμ_B₁_fin : IsFiniteMeasure μ_B₁ := by
    refine ⟨?_⟩
    rw [h_emb_B₁.comap_apply, Set.image_univ, Subtype.range_coe]
    exact (measure_mono hB₁_sub_BC).trans_lt hμ_BC_lt_top
  let incl : B₁ → BC := fun z ↦ ⟨z.1, hB₁_sub_BC z.2⟩
  have hincl_cont : Continuous incl := continuous_subtype_val.subtype_mk _
  have hmemLp_V : ∀ f : V, MemLp (fun z : B₁ ↦ f.1 (incl z)) 2 μ_B₁ := fun f ↦
    MemLp.of_bound (f.1.continuous.comp hincl_cont).aestronglyMeasurable ‖f.1‖
      (ae_of_all _ fun z ↦ BoundedContinuousFunction.norm_coe_le_norm f.1 (incl z))
  let resToLp₁ : V →ₗ[ℂ] Lp ℂ 2 μ_B₁ :=
    { toFun := fun f ↦ (hmemLp_V f).toLp (fun z : B₁ ↦ f.1 (incl z))
      map_add' := fun f g ↦ MemLp.toLp_add (hmemLp_V f) (hmemLp_V g)
      map_smul' := fun a f ↦ MemLp.toLp_const_smul a (hmemLp_V f) }
  have hres_ker : LinearMap.ker resToLp₁ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨_, ⟨P, rfl⟩⟩ hf0
    have hf_ae : (fun z : B₁ ↦ (toBCF P) (incl z)) =ᵐ[μ_B₁] 0 := by
      have h0_ae : (resToLp₁ ⟨toBCF P, P, rfl⟩ : B₁ → ℂ) =ᵐ[μ_B₁] (0 : Lp ℂ 2 μ_B₁) :=
        Lp.ext_iff.mp hf0
      exact (hmemLp_V ⟨toBCF P, P, rfl⟩).coeFn_toLp.symm.trans
        (h0_ae.trans (Lp.coeFn_zero ℂ 2 μ_B₁))
    have hcont : Continuous P.1 := continuous_homogPoly P.2
    have h_on_B₁ : ∀ y, koranyiNorm y < 1 → P.1 y = 0 := by
      intro y hy
      by_contra hne
      let U : Set (CRHeisenberg n) := B₁ ∩ {z | P.1 z ≠ 0}
      have hU_open : IsOpen U := hB₁_open.inter (isOpen_ne_fun hcont continuous_const)
      have hU_pos : 0 < μ U := hU_open.measure_pos μ ⟨y, hy, hne⟩
      let U' : Set B₁ := Subtype.val ⁻¹' U
      have hU'_sub : U' ⊆ {z : B₁ | (toBCF P) (incl z) ≠ 0} := fun z hz ↦ hz.2
      have hU'_null : μ_B₁ U' = 0 := measure_mono_null hU'_sub (ae_iff.mp hf_ae)
      rw [h_emb_B₁.comap_apply, Subtype.image_preimage_coe,
        Set.inter_eq_self_of_subset_right Set.inter_subset_left] at hU'_null
      exact hU_pos.ne' hU'_null
    have hP0 : P.1 = 0 := eq_zero_of_eqOn_ball_homogPoly P.2 zero_lt_one h_on_B₁
    ext ⟨z, hz⟩
    change P.1 z = 0
    rw [hP0]; rfl
  obtain ⟨K_anti, hK_pos, h_anti⟩ := resToLp₁.exists_antilipschitzWith hres_ker
  let A₁ : ℝ := (K_anti : ℝ) / Real.sqrt c + 1
  let A₂ : ℝ := Real.sqrt (μ BC).toReal + 1
  refine ⟨A₁, A₂, by dsimp [A₁]; positivity, by dsimp [A₂]; positivity, ?_⟩
  intro w hw_meas hw_bounds hw_supp hw_lower P hP
  have hP_cont : Continuous P := continuous_homogPoly hP
  let fP : V := ⟨toBCF ⟨P, hP⟩, ⟨P, hP⟩, rfl⟩
  let M_sup : ℝ := sSup ((fun y ↦ ‖P y‖) '' BC)
  have h_im_bdd : BddAbove ((fun y ↦ ‖P y‖) '' BC) :=
    (hBC_compact.image hP_cont.norm).bddAbove
  have hM_sup_nn : 0 ≤ M_sup :=
    (norm_nonneg (P 1)).trans (le_csSup h_im_bdd ⟨1, h1_mem_BC, rfl⟩)
  have hP_le_M : ∀ y ∈ BC, ‖P y‖ ≤ M_sup := fun y hy ↦ le_csSup h_im_bdd ⟨y, hy, rfl⟩
  have hint_BC : IntegrableOn (fun y ↦ ‖P y‖ ^ 2 * w y) BC μ := by
    refine IntegrableOn.of_bound hμ_BC_lt_top
      ((hP_cont.norm.pow 2).aestronglyMeasurable.mul hw_meas.aestronglyMeasurable).restrict
      (M_sup ^ 2) ?_
    filter_upwards [ae_restrict_mem hBC_meas] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hw_bounds y).1)]
    calc ‖P y‖ ^ 2 * w y ≤ M_sup ^ 2 * 1 :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hP_le_M y hy) 2) (hw_bounds y).2
            (hw_bounds y).1 (sq_nonneg _)
      _ = M_sup ^ 2 := mul_one _
  have hint_all : Integrable (fun y ↦ ‖P y‖ ^ 2 * w y) μ := by
    refine hint_BC.integrable_of_ae_notMem_eq_zero ?_
    filter_upwards with y hy
    have hgt : C₀ < koranyiNorm y := not_le.mp hy
    rw [hw_supp y hgt, mul_zero]
  have hLp_sq : ‖resToLp₁ fP‖ ^ 2 = ∫ y in B₁, ‖P y‖ ^ 2 ∂μ := by
    have hinner := L2.inner_def (𝕜 := ℂ) (resToLp₁ fP) (resToLp₁ fP)
    rw [inner_self_eq_norm_sq_to_K] at hinner
    have hcongr : (∫ z : B₁, ⟪(resToLp₁ fP : B₁ → ℂ) z, (resToLp₁ fP : B₁ → ℂ) z⟫_ℂ ∂μ_B₁) =
        ∫ z : B₁, ((‖P z.1‖ ^ 2 : ℝ) : ℂ) ∂μ_B₁ := by
      refine integral_congr_ae ?_
      have hae : (resToLp₁ fP : B₁ → ℂ) =ᵐ[μ_B₁] fun z : B₁ ↦ fP.1 (incl z) :=
        (hmemLp_V fP).coeFn_toLp
      filter_upwards [hae] with z hz
      rw [hz, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl
    rw [hcongr] at hinner
    have hofReal : (∫ z : B₁, ((‖P z.1‖ ^ 2 : ℝ) : ℂ) ∂μ_B₁) =
        ((∫ z : B₁, ‖P z.1‖ ^ 2 ∂μ_B₁ : ℝ) : ℂ) := integral_ofReal
    rw [hofReal] at hinner
    have hre : ‖resToLp₁ fP‖ ^ 2 = ∫ z : B₁, ‖P z.1‖ ^ 2 ∂μ_B₁ :=
      Complex.ofReal_injective (by simpa using hinner)
    rw [hre]
    have hmap : Measure.map (Subtype.val : B₁ → CRHeisenberg n) μ_B₁ = μ.restrict B₁ := by
      ext s hs
      rw [Measure.map_apply measurable_subtype_coe hs, h_emb_B₁.comap_apply,
        Subtype.image_preimage_coe, Measure.restrict_apply hs, Set.inter_comm]
    have hint_map := integral_map (μ := μ_B₁) measurable_subtype_coe.aemeasurable
      (f := fun y : CRHeisenberg n ↦ ‖P y‖ ^ 2)
      (hP_cont.norm.pow 2).aestronglyMeasurable
    rw [← hmap, ← hint_map]
  have hlower_int : c * (∫ y in B₁, ‖P y‖ ^ 2 ∂μ) ≤ ∫ y, ‖P y‖ ^ 2 * w y ∂μ := by
    have hint_P_B₁ : IntegrableOn (fun y ↦ ‖P y‖ ^ 2) B₁ μ := by
      refine IntegrableOn.of_bound ((measure_mono hB₁_sub_BC).trans_lt hμ_BC_lt_top)
        (hP_cont.norm.pow 2).aestronglyMeasurable.restrict (M_sup ^ 2) ?_
      filter_upwards [ae_restrict_mem hB₁_meas] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hP_le_M y (hB₁_sub_BC hy)) 2
    calc c * (∫ y in B₁, ‖P y‖ ^ 2 ∂μ)
        = ∫ y in B₁, c * ‖P y‖ ^ 2 ∂μ := (integral_const_mul c _).symm
      _ ≤ ∫ y in B₁, ‖P y‖ ^ 2 * w y ∂μ := by
          refine setIntegral_mono_on (hint_P_B₁.const_mul c) (hint_all.integrableOn) hB₁_meas
            fun y hy ↦ ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (hw_lower y hy) (sq_nonneg _)
      _ ≤ ∫ y, ‖P y‖ ^ 2 * w y ∂μ := by
          refine setIntegral_le_integral hint_all (ae_of_all _ fun y ↦ ?_)
          exact mul_nonneg (sq_nonneg _) (hw_bounds y).1
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · have hnorm_fP : ‖fP‖ ≤ (K_anti : ℝ) * ‖resToLp₁ fP‖ :=
      h_anti.le_mul_norm (map_zero resToLp₁) fP
    have hx_le : ‖P x‖ ≤ ‖fP‖ := BoundedContinuousFunction.norm_coe_le_norm fP.1 ⟨x, hx⟩
    have hLp_le : ‖resToLp₁ fP‖ ≤
        Real.sqrt (∫ y, ‖P y‖ ^ 2 * w y ∂μ) / Real.sqrt c := by
      rw [← Real.sqrt_div (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hw_bounds y).1),
        ← Real.sqrt_sq (norm_nonneg (resToLp₁ fP))]
      refine Real.sqrt_le_sqrt ?_
      rw [hLp_sq, le_div_iff₀ hc, mul_comm]
      exact hlower_int
    calc ‖P x‖ ≤ ‖fP‖ := hx_le
      _ ≤ (K_anti : ℝ) * ‖resToLp₁ fP‖ := hnorm_fP
      _ ≤ (K_anti : ℝ) * (Real.sqrt (∫ y, ‖P y‖ ^ 2 * w y ∂μ) / Real.sqrt c) :=
          mul_le_mul_of_nonneg_left hLp_le (NNReal.coe_nonneg K_anti)
      _ = ((K_anti : ℝ) / Real.sqrt c) * Real.sqrt (∫ y, ‖P y‖ ^ 2 * w y ∂μ) := by ring
      _ ≤ A₁ * Real.sqrt (∫ y, ‖P y‖ ^ 2 * w y ∂μ) := by
          dsimp [A₁]
          nlinarith [Real.sqrt_nonneg (∫ y, ‖P y‖ ^ 2 * w y ∂μ)]
  · have heq_BC : ∫ y, ‖P y‖ ^ 2 * w y ∂μ = ∫ y in BC, ‖P y‖ ^ 2 * w y ∂μ := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
      rw [hw_supp y (not_le.mp hy), mul_zero]
    have hle_BC : ∫ y in BC, ‖P y‖ ^ 2 * w y ∂μ ≤ (μ BC).toReal * M_sup ^ 2 := by
      calc ∫ y in BC, ‖P y‖ ^ 2 * w y ∂μ
          ≤ ∫ _y in BC, M_sup ^ 2 ∂μ := by
            refine setIntegral_mono_on hint_BC (integrableOn_const hμ_BC_lt_top.ne) hBC_meas
              fun y hy ↦ ?_
            calc ‖P y‖ ^ 2 * w y ≤ M_sup ^ 2 * 1 :=
                  mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hP_le_M y hy) 2) (hw_bounds y).2
                    (hw_bounds y).1 (sq_nonneg _)
              _ = M_sup ^ 2 := mul_one _
        _ = (μ BC).toReal * M_sup ^ 2 := by
            rw [setIntegral_const, smul_eq_mul]
            rfl
    rw [heq_BC]
    calc Real.sqrt (∫ y in BC, ‖P y‖ ^ 2 * w y ∂μ)
        ≤ Real.sqrt ((μ BC).toReal * M_sup ^ 2) := Real.sqrt_le_sqrt hle_BC
      _ = Real.sqrt (μ BC).toReal * M_sup := by
          rw [Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_sq hM_sup_nn]
      _ ≤ A₂ * M_sup := by dsimp [A₂]; nlinarith [hM_sup_nn]

end WeightedNormEquiv

end CRHeisenberg
