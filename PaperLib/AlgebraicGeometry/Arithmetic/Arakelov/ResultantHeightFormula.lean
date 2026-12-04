/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.RingTheory.Polynomial.GaussNorm
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import PaperLib.AlgebraicGeometry.Arithmetic.Arakelov.ArithmeticBezoutBound
public import PaperLib.Analysis.Polynomial.Norm

import Mathlib.NumberTheory.NumberField.ProductFormula
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Resultant Height Formula, Discriminant Bounds, and Arithmetic Bézout Specialization

Exact local and global Arakelov Fubini–Study and Mahler height formulas and sharp upper/lower
bounds for homogeneous binary resultants $\mathrm{Res}(F, G)$ and polynomial discriminants
$\mathrm{disc}(f)$ over arbitrary number fields $K$, connected directly to the Bost–Gillet–Soulé
Arithmetic Bézout inequality from `ArithmeticBezoutBound`, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## References
* Bost–Gillet–Soulé, *Heights of projective varieties and positive Green forms*, JAMS **7** (1994).
* K. Mahler, *An inequality for the discriminant of a polynomial*, Michigan Math. J. **11** (1964).
* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge Univ. Press, 2006.
* M. Hindry and J. H. Silverman, *Diophantine Geometry: An Introduction*, Springer, 2000.
* P. Philippon, *Sur des hauteurs alternatives. III*, J. Math. Pures Appl. **74** (1995), 345–365.
-/

public section

open scoped BigOperators LinearAlgebra.Projectivization Polynomial
open Finset Module NumberField Polynomial TauCeti

namespace PaperLib.AlgebraicGeometry.Arithmetic.Arakelov

/-! ### Section 1: Homogeneous Binary Forms, Chordal Metric, and Local Fubini–Study Measure -/
section BinaryFormsAndChordal
/-- Pure data of a homogeneous binary form $F(x, y) = \sum_{i=0}^{d} a_i x^i y^{d-i}$ of formal
degree `deg` over a semiring `R`, represented by its dehomogenized polynomial `poly`. -/
@[ext] structure BinaryForm (R : Type*) [Semiring R] where
  /-- Formal homogeneous degree $d$. -/
  deg : ℕ
  /-- Dehomogenized univariate polynomial $f(X) = F(X, 1)$. -/
  poly : R[X]
/-- Canonical homogenization of a univariate polynomial $f \in R[X]$ at its natural degree. -/
@[expose] noncomputable def BinaryForm.ofPoly {R : Type*} [Semiring R] (f : R[X]) : BinaryForm R :=
  ⟨f.natDegree, f⟩
/-- Scalar multiplication of a binary form preserving its formal degree. -/
@[expose] noncomputable def BinaryForm.smul {R : Type*} [Semiring R] (c : R) (F : BinaryForm R) :
    BinaryForm R := ⟨F.deg, C c * F.poly⟩
/-- Product of two binary forms with additive formal degrees. -/
@[expose] noncomputable def BinaryForm.mul {R : Type*} [Semiring R] (F G : BinaryForm R) :
    BinaryForm R := ⟨F.deg + G.deg, F.poly * G.poly⟩
/-- Coefficient-wise base change of a binary form along a ring homomorphism $\varphi : R \to S$. -/
@[expose] noncomputable def BinaryForm.map {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (F : BinaryForm R) : BinaryForm S := ⟨F.deg, F.poly.map φ⟩
/-- Homogeneous evaluation $F(x, y) := \sum_{i=0}^{d} a_i x^i y^{d-i}$ of a binary form. -/
@[expose] noncomputable def BinaryForm.evalHom {R : Type*} [CommSemiring R] (F : BinaryForm R)
    (x y : R) : R := ∑ i ∈ range (F.deg + 1), F.poly.coeff i * x ^ i * y ^ (F.deg - i)
/-- Homogeneous degree-$d$ scaling $F(tx, ty) = t^d F(x, y)$, dehomogenization $F(x, 1) = f(x)$
when $\deg f \le d$, and canonical `BinaryForm.ofPoly` evaluation. -/
theorem BinaryForm.evalHom_properties {R : Type*} [CommSemiring R] (F : BinaryForm R) (x y t : R) :
    F.evalHom (t * x) (t * y) = t ^ F.deg * F.evalHom x y ∧
      (F.poly.natDegree ≤ F.deg → F.evalHom x 1 = F.poly.eval x) ∧
      (BinaryForm.ofPoly F.poly).evalHom x 1 = F.poly.eval x := by
  have h1 : ∀ G : BinaryForm R, G.poly.natDegree ≤ G.deg → G.evalHom x 1 = G.poly.eval x :=
    fun G hdeg ↦ by
      simp only [evalHom, one_pow, mul_one, eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  refine ⟨?_, h1 F, h1 (BinaryForm.ofPoly F.poly) le_rfl⟩
  simp only [evalHom, mul_sum]; refine sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ F.deg := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [mul_pow, mul_pow, show t ^ F.deg = t ^ i * t ^ (F.deg - i) by
    rw [← pow_add, Nat.add_sub_of_le hle]]; ring
/-- Homogeneous Sylvester resultant $\mathrm{Res}_{m, n}(F, G)$ of two binary forms. -/
@[expose] noncomputable def BinaryForm.homResultant {R : Type*} [CommRing R] (F G : BinaryForm R) :
    R := F.poly.resultant G.poly F.deg G.deg
/-- Bihomogeneity, skew-symmetry, multiplicativity, functoriality, and agreement with
`Polynomial.resultant` on `BinaryForm.ofPoly`. -/
theorem BinaryForm.homResultant_properties {R S : Type*} [CommRing R] [CommRing S]
    (F F₁ F₂ G : BinaryForm R) (a b : R) (φ : R →+* S) :
    (F.smul a).homResultant (G.smul b) = a ^ G.deg * b ^ F.deg * F.homResultant G ∧
      F.homResultant G = (-1 : R) ^ (F.deg * G.deg) * G.homResultant F ∧
      (F₁.poly.natDegree ≤ F₁.deg → F₂.poly.natDegree ≤ F₂.deg → G.poly.natDegree ≤ G.deg →
        (F₁.mul F₂).homResultant G = F₁.homResultant G * F₂.homResultant G) ∧
      (F.map φ).homResultant (G.map φ) = φ (F.homResultant G) ∧
      (BinaryForm.ofPoly F.poly).homResultant (BinaryForm.ofPoly G.poly) =
        F.poly.resultant G.poly :=
  ⟨by simp only [homResultant, smul, resultant_C_mul_left, resultant_C_mul_right]; ring,
    resultant_comm F.poly G.poly F.deg G.deg,
    fun h1 h2 hg ↦ resultant_mul_left_of_natDegree_le h1 h2 hg,
    resultant_map_map F.poly G.poly F.deg G.deg φ, rfl⟩
/-- Projective chordal distance on $\mathbb{P}^1(\mathbb{C})$:
$d_{\mathrm{FS}}(\alpha, \beta) := |\alpha - \beta| / (\sqrt{1+|\alpha|^2}\sqrt{1+|\beta|^2})$
(denominator is strictly $\ge 1$). -/
@[expose] noncomputable def chordalDist (α β : ℂ) : ℝ :=
  ‖α - β‖ / (Real.sqrt (1 + ‖α‖ ^ 2) * Real.sqrt (1 + ‖β‖ ^ 2))
private lemma sqrt_one_add_norm_sq_pos (z : ℂ) : 0 < Real.sqrt (1 + ‖z‖ ^ 2) :=
  Real.sqrt_pos.mpr (by positivity)
private lemma complex_lagrange_id (α β : ℂ) :
    ‖α - β‖ ^ 2 + ‖1 + α * star β‖ ^ 2 = (1 + ‖α‖ ^ 2) * (1 + ‖β‖ ^ 2) := by
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hsq, hsq, hsq, hsq]; simp only [Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, RCLike.star_def,
    Complex.conj_re, Complex.conj_im]; ring
/-- Fundamental properties of `chordalDist`: nonnegativity, symmetry, separation, Lagrange identity,
unit upper bound, and antipodal sharpness $d_{\mathrm{FS}}(\alpha, \beta) = 1 \iff 1 +
\alpha\bar{\beta} = 0$. -/
theorem chordalDist_properties (α β : ℂ) :
    0 ≤ chordalDist α β ∧ chordalDist α β = chordalDist β α ∧ (chordalDist α β = 0 ↔ α = β) ∧
      chordalDist α β ^ 2 + ‖1 + α * star β‖ ^ 2 / ((1 + ‖α‖ ^ 2) * (1 + ‖β‖ ^ 2)) = 1 ∧
      chordalDist α β ≤ 1 ∧ (chordalDist α β = 1 ↔ 1 + α * star β = 0) := by
  have hα : 0 < 1 + ‖α‖ ^ 2 := by positivity
  have hβ : 0 < 1 + ‖β‖ ^ 2 := by positivity
  have hden := mul_pos (sqrt_one_add_norm_sq_pos α) (sqrt_one_add_norm_sq_pos β)
  have hnn : 0 ≤ chordalDist α β := div_nonneg (norm_nonneg _) hden.le
  have hlag : chordalDist α β ^ 2 + ‖1 + α * star β‖ ^ 2 / ((1 + ‖α‖ ^ 2) * (1 + ‖β‖ ^ 2)) = 1 := by
    rw [chordalDist, div_pow, mul_pow, Real.sq_sqrt hα.le, Real.sq_sqrt hβ.le, ← add_div,
      complex_lagrange_id, div_self (mul_pos hα hβ).ne']
  have hle1 : chordalDist α β ≤ 1 := by
    have : 0 ≤ ‖1 + α * star β‖ ^ 2 / ((1 + ‖α‖ ^ 2) * (1 + ‖β‖ ^ 2)) := by positivity
    nlinarith
  refine ⟨hnn, by simp only [chordalDist, norm_sub_rev, mul_comm],
    by rw [chordalDist, div_eq_zero_iff, or_iff_left hden.ne', norm_eq_zero, sub_eq_zero],
    hlag, hle1, ⟨fun h1 ↦ ?_, fun h0 ↦ by
      rw [h0, norm_zero, zero_pow two_ne_zero, zero_div, add_zero] at hlag; nlinarith⟩⟩
  have h0 : ‖1 + α * star β‖ ^ 2 / ((1 + ‖α‖ ^ 2) * (1 + ‖β‖ ^ 2)) = 0 := by
    rw [h1, one_pow] at hlag; linarith
  rwa [div_eq_zero_iff, or_iff_left (mul_pos hα hβ).ne', sq_eq_zero_iff, norm_eq_zero] at h0
/-- Local archimedean Fubini–Study polynomial measure on $\mathbb{C}[X]$:
$M_{\mathrm{FS}}(f) := |a_d| \prod_{\alpha \in \mathrm{roots}(f)} \sqrt{1 + |\alpha|^2}$. -/
@[expose] noncomputable def polyFSMeasure (f : ℂ[X]) : ℝ :=
  ‖f.leadingCoeff‖ * (f.roots.map fun α ↦ Real.sqrt (1 + ‖α‖ ^ 2)).prod
/-- Nonnegativity, positivity, scaling, linear-form evaluation, and multiplicativity of
`polyFSMeasure`. -/
theorem polyFSMeasure_properties (f g : ℂ[X]) (a b : ℂ) :
    0 ≤ polyFSMeasure f ∧ (0 < polyFSMeasure f ↔ f ≠ 0) ∧ polyFSMeasure (C a) = ‖a‖ ∧
      polyFSMeasure (C a * f) = ‖a‖ * polyFSMeasure f ∧
      polyFSMeasure (C b * X - C a) = Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) ∧
      polyFSMeasure (f * g) = polyFSMeasure f * polyFSMeasure g := by
  have hpos : ∀ p : ℂ[X], 0 < (p.roots.map fun α ↦ Real.sqrt (1 + ‖α‖ ^ 2)).prod := fun p ↦
    Multiset.prod_pos fun _ hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨α, _, rfl⟩; exact sqrt_one_add_norm_sq_pos α
  have hC : ∀ c : ℂ, polyFSMeasure (C c) = ‖c‖ := fun c ↦ by simp [polyFSMeasure, roots_C]
  have hmul : ∀ p q : ℂ[X], polyFSMeasure (p * q) = polyFSMeasure p * polyFSMeasure q :=
    fun p q ↦ by
      rcases eq_or_ne p 0 with rfl | hp; · simp [polyFSMeasure]
      rcases eq_or_ne q 0 with rfl | hq; · simp [polyFSMeasure]
      rw [polyFSMeasure, polyFSMeasure, polyFSMeasure, leadingCoeff_mul, norm_mul,
        roots_mul (mul_ne_zero hp hq), Multiset.map_add, Multiset.prod_add]; ring
  refine ⟨mul_nonneg (norm_nonneg _) (hpos f).le,
    by rw [polyFSMeasure, mul_pos_iff_of_pos_right (hpos f), norm_pos_iff, leadingCoeff_ne_zero],
    hC a, by rw [hmul, hC], ?_, hmul f g⟩
  rcases eq_or_ne b 0 with rfl | hb
  · rw [map_zero, zero_mul, zero_sub, show -C a = C (-a) by simp, hC, norm_neg, norm_zero,
      zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]
  · rw [show C b * X - C a = C b * (X - C (a / b)) by rw [mul_sub, ← C_mul, mul_div_cancel₀ _ hb],
      hmul, hC, show polyFSMeasure (X - C (a / b)) = Real.sqrt (1 + ‖a / b‖ ^ 2) by
        simp [polyFSMeasure, roots_X_sub_C],
      ← Real.sqrt_sq (norm_nonneg b), ← Real.sqrt_mul (sq_nonneg _)]
    congr 1; rw [mul_add, mul_one, norm_div, div_pow,
      mul_div_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)),
      Real.sq_sqrt (sq_nonneg _), add_comm]
/-- Sharp local comparison between `Polynomial.mahlerMeasure` and `polyFSMeasure`:
$M(f) \le M_{\mathrm{FS}}(f) \le (\sqrt{2})^{\deg f}\, M(f)$. -/
theorem polyFSMeasure_mahler_comparison (f : ℂ[X]) : f.mahlerMeasure ≤ polyFSMeasure f ∧
      polyFSMeasure f ≤ (Real.sqrt 2) ^ f.natDegree * f.mahlerMeasure := by
  rcases eq_or_ne f 0 with rfl | hf; · simp [polyFSMeasure]
  rw [f.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, polyFSMeasure]
  refine ⟨mul_le_mul_of_nonneg_left (Multiset.prod_map_le_prod_map₀ _ _
      (fun _ _ ↦ le_max_of_le_left zero_le_one) fun α _ ↦
        max_le (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖α‖]))
          (Real.le_sqrt_of_sq_le (by linarith))) (norm_nonneg _), ?_⟩
  have hle := Multiset.prod_map_le_prod_map₀ (fun α : ℂ ↦ Real.sqrt (1 + ‖α‖ ^ 2))
    (fun α : ℂ ↦ Real.sqrt 2 * max 1 ‖α‖) (fun _ _ ↦ (sqrt_one_add_norm_sq_pos _).le)
    fun α (_ : α ∈ f.roots) ↦ by
      rw [← Real.sqrt_sq (le_max_of_le_left zero_le_one), ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by
        have := le_max_left (1 : ℝ) ‖α‖; have := le_max_right (1 : ℝ) ‖α‖
        nlinarith [norm_nonneg α])
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
    (IsAlgClosed.splits f).natDegree_eq_card_roots.symm] at hle
  exact (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans_eq (by ring)
end BinaryFormsAndChordal

/-! ### Section 2: Exact Archimedean Chordal Resultant & Discriminant Formulas over $\mathbb{C}$ -/
section ArchimedeanResultantAndDiscriminant
private lemma finset_prod_le_prod {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact mul_le_mul (hfg a (mem_insert_self a s))
      (ih (fun i hi ↦ hf0 i (mem_insert_of_mem hi)) (fun i hi ↦ hfg i (mem_insert_of_mem hi)))
      (prod_nonneg fun i hi ↦ hf0 i (mem_insert_of_mem hi))
      ((hf0 a (mem_insert_self a s)).trans (hfg a (mem_insert_self a s)))
private lemma finset_prod_le_one {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  simpa using finset_prod_le_prod hf0 hf1
private lemma multiset_prod_le_one {s : Multiset ℝ}
    (h0 : ∀ x ∈ s, 0 ≤ x) (h1 : ∀ x ∈ s, x ≤ 1) : s.prod ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    have := h0 a (Multiset.mem_cons_self a s); have := h1 a (Multiset.mem_cons_self a s)
    have := Multiset.prod_nonneg fun x hx ↦ h0 x (Multiset.mem_cons_of_mem hx)
    have := ih (fun x hx ↦ h0 x (Multiset.mem_cons_of_mem hx))
      (fun x hx ↦ h1 x (Multiset.mem_cons_of_mem hx)); nlinarith
private lemma multiset_chordal_prod_le_one (s : Multiset (ℂ × ℂ)) :
    (s.map fun pq ↦ chordalDist pq.1 pq.2).prod ≤ 1 := multiset_prod_le_one
    (fun _ hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨_, _, rfl⟩; exact (chordalDist_properties _ _).1)
    (fun _ hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨_, _, rfl⟩; exact (chordalDist_properties _ _).2.2.2.2.1)
private lemma multiset_prod_mul_pair {s t : Multiset ℂ} (u v : ℂ → ℝ) :
    ((s ×ˢ t).map fun pq : ℂ × ℂ ↦ u pq.1 * v pq.2).prod =
      (s.map u).prod ^ Multiset.card t * (t.map v).prod ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.cons_product, Multiset.map_add, Multiset.prod_add, ih, Multiset.card_cons,
      Multiset.map_cons, Multiset.prod_cons, pow_succ, Multiset.map_map,
      show (t.map ((fun pq : ℂ × ℂ ↦ u pq.1 * v pq.2) ∘ Prod.mk a)) =
        t.map fun w ↦ u a * v w from rfl,
      Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]; ring
private lemma norm_resultant_eq_prod_roots_sub_aux {f g : ℂ[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    ‖f.resultant g‖ = ‖f.leadingCoeff‖ ^ g.natDegree * ‖g.leadingCoeff‖ ^ f.natDegree *
        ((f.roots ×ˢ g.roots).map fun pq ↦ ‖pq.1 - pq.2‖).prod := by
  have hfc := inv_ne_zero (leadingCoeff_ne_zero.mpr hf)
  have hgc := inv_ne_zero (leadingCoeff_ne_zero.mpr hg)
  let fm := C f.leadingCoeff⁻¹ * f; let gm := C g.leadingCoeff⁻¹ * g
  have hres : f.resultant g =
      f.leadingCoeff ^ g.natDegree * (g.leadingCoeff ^ f.natDegree * fm.resultant gm) := by
    conv_lhs =>
      rw [show f = C f.leadingCoeff * fm by
            simp [fm, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hf)],
          show g = C g.leadingCoeff * gm by
            simp [gm, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hg)]]
    rw [natDegree_C_mul (leadingCoeff_ne_zero.mpr hf),
      natDegree_C_mul (leadingCoeff_ne_zero.mpr hg),
      resultant_C_mul_left, resultant_C_mul_right, natDegree_C_mul hfc, natDegree_C_mul hgc]
  rw [hres, norm_mul, norm_mul, norm_pow, norm_pow, ← mul_assoc, resultant_eq_prod_roots_sub fm gm
      (by change (C f.leadingCoeff⁻¹ * f).Monic; rw [mul_comm]; exact monic_mul_leadingCoeff_inv hf)
      (by change (C g.leadingCoeff⁻¹ * g).Monic; rw [mul_comm]; exact monic_mul_leadingCoeff_inv hg)
      (IsAlgClosed.splits fm) (IsAlgClosed.splits gm),
    roots_C_mul f hfc, roots_C_mul g hgc, Multiset.norm_prod_map]
/-- **Exact Archimedean Chordal Resultant Identity**:
$|\mathrm{Res}(f, g)| = M_{\mathrm{FS}}(f)^{\deg g}\, M_{\mathrm{FS}}(g)^{\deg f}
\prod_{(\alpha, \beta) \in \mathrm{roots}(f) \times \mathrm{roots}(g)}
d_{\mathrm{FS}}(\alpha, \beta)$. -/
theorem norm_resultant_eq_polyFSMeasure_mul_chordal {f g : ℂ[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    ‖f.resultant g‖ = polyFSMeasure f ^ g.natDegree * polyFSMeasure g ^ f.natDegree *
        ((f.roots ×ˢ g.roots).map fun pq ↦ chordalDist pq.1 pq.2).prod := by
  rw [norm_resultant_eq_prod_roots_sub_aux hf hg]
  conv_lhs =>
    rw [show ((f.roots ×ˢ g.roots).map fun pq ↦ ‖pq.1 - pq.2‖) = (f.roots ×ˢ g.roots).map fun pq ↦
          (Real.sqrt (1 + ‖pq.1‖ ^ 2) * Real.sqrt (1 + ‖pq.2‖ ^ 2)) * chordalDist pq.1 pq.2 from
      Multiset.map_congr rfl fun pq _ ↦ by
        rw [chordalDist, mul_div_cancel₀ _
          (mul_pos (sqrt_one_add_norm_sq_pos pq.1) (sqrt_one_add_norm_sq_pos pq.2)).ne']]
  rw [Multiset.prod_map_mul,
    multiset_prod_mul_pair (fun z ↦ Real.sqrt (1 + ‖z‖ ^ 2)) (fun w ↦ Real.sqrt (1 + ‖w‖ ^ 2)),
    (IsAlgClosed.splits f).natDegree_eq_card_roots.symm,
    (IsAlgClosed.splits g).natDegree_eq_card_roots.symm,
    polyFSMeasure, polyFSMeasure, mul_pow, mul_pow]; ring
/-- **Sharp Local Fubini–Study, Mahler, and Chordal Root-Separation Resultant Bounds** over
$\mathbb{C}$. -/
theorem norm_resultant_bounds_complex {f g : ℂ[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    ‖f.resultant g‖ ≤ polyFSMeasure f ^ g.natDegree * polyFSMeasure g ^ f.natDegree ∧
      ‖f.resultant g‖ ≤ 2 ^ (f.natDegree * g.natDegree) * f.mahlerMeasure ^ g.natDegree *
          g.mahlerMeasure ^ f.natDegree ∧ (∀ α β : ℂ, f.IsRoot α → g.IsRoot β → ‖f.resultant g‖ ≤
          polyFSMeasure f ^ g.natDegree * polyFSMeasure g ^ f.natDegree * chordalDist α β) := by
  have hnn : 0 ≤ polyFSMeasure f ^ g.natDegree * polyFSMeasure g ^ f.natDegree :=
    mul_nonneg (pow_nonneg (polyFSMeasure_properties f g 0 0).1 _)
      (pow_nonneg (polyFSMeasure_properties g f 0 0).1 _)
  have hFS : ‖f.resultant g‖ ≤ polyFSMeasure f ^ g.natDegree * polyFSMeasure g ^ f.natDegree := by
    rw [norm_resultant_eq_polyFSMeasure_mul_chordal hf hg]
    nlinarith [multiset_chordal_prod_le_one (f.roots ×ˢ g.roots)]
  refine ⟨hFS, ?_, fun α β hα hβ ↦ ?_⟩
  · have h1 := mul_le_mul
      (pow_le_pow_left₀ (polyFSMeasure_properties f g 0 0).1
        (polyFSMeasure_mahler_comparison f).2 g.natDegree)
      (pow_le_pow_left₀ (polyFSMeasure_properties g f 0 0).1
        (polyFSMeasure_mahler_comparison g).2 f.natDegree)
      (pow_nonneg (polyFSMeasure_properties g f 0 0).1 _)
      (pow_nonneg (mul_nonneg (pow_nonneg (Real.sqrt_nonneg 2) _) f.mahlerMeasure_nonneg) _)
    refine hFS.trans (h1.trans_eq ?_)
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm g.natDegree f.natDegree]
    have hsq2 : (Real.sqrt 2) ^ (f.natDegree * g.natDegree) *
        (Real.sqrt 2) ^ (f.natDegree * g.natDegree) = (2 : ℝ) ^ (f.natDegree * g.natDegree) := by
      rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
    linear_combination f.mahlerMeasure ^ g.natDegree * g.mahlerMeasure ^ f.natDegree * hsq2
  · rw [norm_resultant_eq_polyFSMeasure_mul_chordal hf hg]
    have hmem : (α, β) ∈ f.roots ×ˢ g.roots :=
      Multiset.mem_product.mpr ⟨(mem_roots hf).mpr hα, (mem_roots hg).mpr hβ⟩
    rw [← Multiset.cons_erase hmem, Multiset.map_cons, Multiset.prod_cons]
    have := multiset_chordal_prod_le_one ((f.roots ×ˢ g.roots).erase (α, β))
    have := mul_nonneg hnn (chordalDist_properties α β).1; nlinarith
private lemma prod_lt_mul_symm {d : ℕ} (u : Fin d → ℝ) :
    (∏ i : Fin d, ∏ j ∈ Ioi i, (u i * u j)) = (∏ k : Fin d, u k) ^ (d - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, prod_eq_one (s := Ioi (Fin.last d))
      fun j hj ↦ absurd (Fin.le_last j) (mem_Ioi.mp hj).not_ge, mul_one]
    have hsplit_i : ∀ i : Fin d, ∏ j ∈ Ioi i.castSucc, (u i.castSucc * u j) =
        (∏ j ∈ Ioi i, (u i.castSucc * u j.castSucc)) * (u i.castSucc * u (Fin.last d)) := by
      intro i
      have heq : Ioi i.castSucc =
          insert (Fin.last d) ((Ioi i).map ⟨Fin.castSucc, Fin.castSucc_injective d⟩) := by
        ext j; cases j using Fin.lastCases with
        | last => simp [Fin.castSucc_lt_last]
        | cast k =>
          simp only [mem_Ioi, mem_insert, mem_map, Function.Embedding.coeFn_mk,
            Fin.castSucc_lt_castSucc_iff, (Fin.castSucc_lt_last k).ne, false_or, Fin.castSucc_inj,
            exists_eq_right]
      rw [heq, prod_insert (by
        simp only [mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
        exact fun k _ h ↦ (Fin.castSucc_lt_last k).ne h), prod_map, mul_comm]; rfl
    simp_rw [hsplit_i]; rw [prod_mul_distrib, prod_mul_distrib, ih (fun k ↦ u k.castSucc),
      prod_const, card_fin]
    cases d with
    | zero => simp
    | succ d' =>
      rw [show (d' + 1 + 1) - 1 = d' + 1 by rfl, show (d' + 1) - 1 = d' by rfl, mul_pow,
        pow_succ (∏ x : Fin (d' + 1), u x.castSucc) d']; ring
/-- **Exact Archimedean Chordal Discriminant Identity**: for any $f \in \mathbb{C}[X]$ of
degree $d \ge 1$ and root enumeration $r : \mathrm{Fin}\,d \to \mathbb{C}$,
$|\mathrm{disc}(f)| = M_{\mathrm{FS}}(f)^{2d - 2} \prod_{i < j} d_{\mathrm{FS}}(r_i, r_j)^2$. -/
theorem norm_discr_eq_polyFSMeasure_mul_chordal {f : ℂ[X]} (hd : 1 ≤ f.natDegree)
    {r : Fin f.natDegree → ℂ} (hr : IsRootEnumeration f r) : ‖f.discr‖ =
      polyFSMeasure f ^ (2 * f.natDegree - 2) *
        ∏ i : Fin f.natDegree, ∏ j ∈ Ioi i, chordalDist (r i) (r j) ^ 2 := by
  have hFS : polyFSMeasure f =
      ‖f.leadingCoeff‖ * ∏ k : Fin f.natDegree, Real.sqrt (1 + ‖r k‖ ^ 2) := by
    rw [polyFSMeasure, show f.roots = univ.val.map r by
      simpa using isRootEnumeration_iff.mp hr, Multiset.map_map]; rfl
  have hdiscr := discr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq hr
  change f.discr = f.leadingCoeff ^ (2 * f.natDegree - 2) *
    ∏ i : Fin f.natDegree, ∏ j ∈ Ioi i, (r i - r j) ^ 2 at hdiscr
  rw [hdiscr, norm_mul, norm_pow, norm_prod]; simp_rw [norm_prod, norm_pow]
  have hsplit : (∏ i : Fin f.natDegree, ∏ j ∈ Ioi i, ‖r i - r j‖ ^ 2) =
      (∏ i : Fin f.natDegree, ∏ j ∈ Ioi i, ((1 + ‖r i‖ ^ 2) * (1 + ‖r j‖ ^ 2))) *
        ∏ i : Fin f.natDegree, ∏ j ∈ Ioi i, chordalDist (r i) (r j) ^ 2 := by
    simp_rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦ by
      rw [chordalDist, div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        mul_div_cancel₀ _ (by positivity)]
  have hsq : (∏ k : Fin f.natDegree, Real.sqrt (1 + ‖r k‖ ^ 2)) ^ 2 =
      ∏ k : Fin f.natDegree, (1 + ‖r k‖ ^ 2) := by
    rw [← prod_pow]; exact prod_congr rfl fun k _ ↦ Real.sq_sqrt (by positivity)
  rw [hsplit, prod_lt_mul_symm (fun k ↦ 1 + ‖r k‖ ^ 2), hFS, mul_pow,
    show 2 * f.natDegree - 2 = 2 * (f.natDegree - 1) by omega, pow_mul, pow_mul, hsq]; ring
/-- **Sharp Local Fubini–Study and Mahler Discriminant Bounds** over $\mathbb{C}$:
for $f \in \mathbb{C}[X]$ of degree $d \ge 1$,
$|\mathrm{disc}(f)| \le M_{\mathrm{FS}}(f)^{2d - 2}$ and
$|\mathrm{disc}(f)| \le d^d\, M(f)^{2d - 2}$. -/
theorem norm_discr_bounds_complex {f : ℂ[X]} (hd : 1 ≤ f.natDegree) :
    ‖f.discr‖ ≤ polyFSMeasure f ^ (2 * f.natDegree - 2) ∧
      ‖f.discr‖ ≤ (f.natDegree : ℝ) ^ f.natDegree * f.mahlerMeasure ^ (2 * f.natDegree - 2) := by
  have hf : f ≠ 0 := by rintro rfl; simp at hd
  obtain ⟨r, hr⟩ := (exists_isRootEnumeration_iff_splits
    (show (f.map (algebraMap ℂ ℂ)).natDegree = Fintype.card (Fin f.natDegree) by simp)).mpr
    (by simpa using IsAlgClosed.splits f)
  refine ⟨?_, norm_discr_le_pow_mul_mahlerMeasure_pow hf hd rfl⟩
  rw [norm_discr_eq_polyFSMeasure_mul_chordal hd hr]
  have hprod : (∏ i : Fin f.natDegree, ∏ j ∈ Ioi i, chordalDist (r i) (r j) ^ 2) ≤ 1 :=
    finset_prod_le_one (fun _ _ ↦ prod_nonneg fun _ _ ↦ sq_nonneg _)
      fun i _ ↦ finset_prod_le_one (fun _ _ ↦ sq_nonneg _) fun j _ ↦ by
        have := chordalDist_properties (r i) (r j); nlinarith
  nlinarith [pow_nonneg (polyFSMeasure_properties f f 0 0).1 (2 * f.natDegree - 2)]
end ArchimedeanResultantAndDiscriminant

/-! ### Section 3: Nonarchimedean Gauss-Norm Bounds and Global Arakelov Height Formulas -/
section GlobalArakelovHeights
variable {K : Type*} [Field K] [NumberField K]
private lemma hasFiniteMulSupport_pow {ι : Type*} {f : ι → ℝ}
    (hf : Function.HasFiniteMulSupport f) (n : ℕ) : Function.HasFiniteMulSupport fun i ↦ f i ^ n :=
  hf.comp (g := fun x : ℝ ↦ x ^ n) (one_pow _)
private lemma finprod_pos_of_pos {ι : Type*} {f : ι → ℝ}
    (hfin : Function.HasFiniteMulSupport f) (hpos : ∀ i, 0 < f i) : 0 < ∏ᶠ i, f i := by
  rw [finprod_eq_prod f hfin]; exact prod_pos fun i _ ↦ hpos i
private lemma finprod_le_finprod_of_nonneg {ι : Type*} {f g : ι → ℝ}
    (hf : Function.HasFiniteMulSupport f) (hg : Function.HasFiniteMulSupport g)
    (hf0 : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) : ∏ᶠ i, f i ≤ ∏ᶠ i, g i := by
  classical
  let s := hf.toFinset ∪ hg.toFinset
  rw [finprod_eq_prod_of_mulSupport_subset f (s := s) (fun i hi ↦
      mem_union_left _ (hf.mem_toFinset.mpr hi)),
    finprod_eq_prod_of_mulSupport_subset g (s := s) (fun i hi ↦
      mem_union_right _ (hg.mem_toFinset.mpr hi))]
  exact finset_prod_le_prod (fun i _ ↦ hf0 i) (fun i _ ↦ hfg i)
private lemma finitePlace_coeff_le_gaussNorm (v : FinitePlace K) (f : K[X]) (k : ℕ) :
    v (f.coeff k) ≤ f.gaussNorm v.val 1 := by
  have h := f.le_gaussNorm v.val zero_le_one k; rw [one_pow, mul_one] at h; exact h
private lemma finitePlace_natCast_le_one (v : FinitePlace K) (n : ℕ) : v (n : K) ≤ 1 := by
  simpa using FinitePlace.apply_le_one v (n : 𝓞 K)
private lemma finitePlace_sum_le_of_forall {ι : Type*} (v : FinitePlace K) (s : Finset ι)
    (f : ι → K) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i ∈ s, v (f i) ≤ B) : v (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (FinitePlace.add_le v _ _).trans
      (max_le (hf a (mem_insert_self a s)) (ih fun i hi ↦ hf i (mem_insert_of_mem hi)))
private lemma finitePlace_det_le_prod_col {n : ℕ} (v : FinitePlace K)
    (A : Matrix (Fin n) (Fin n) K) (C : Fin n → ℝ) (hC0 : ∀ j, 0 ≤ C j)
    (hAC : ∀ i j, v (A i j) ≤ C j) : v A.det ≤ ∏ j : Fin n, C j := by
  rw [Matrix.det_apply]
  refine finitePlace_sum_le_of_forall v univ _ (prod_nonneg fun j _ ↦ hC0 j) fun σ _ ↦ ?_
  have hsign : v (Equiv.Perm.sign σ • ∏ j : Fin n, A (σ j) j) = ∏ j : Fin n, v (A (σ j) j) := by
    rw [Units.smul_def, zsmul_eq_mul, map_mul, map_prod]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
  rw [hsign]; exact finset_prod_le_prod (fun j _ ↦ v.val.nonneg _) fun j _ ↦ hAC (σ j) j
/-- **Nonarchimedean Ultrametric Sylvester Resultant Bound**: at every finite place $v$ of a
number field $K$, $|{\mathrm{Res}}_{m, n}(f, g)|_v \le \|f\|_v^n \, \|g\|_v^m$. -/
theorem finitePlace_resultant_le_gaussNorm (v : FinitePlace K) (f g : K[X]) (m n : ℕ) :
    v (f.resultant g m n) ≤ f.gaussNorm v.val 1 ^ n * g.gaussNorm v.val 1 ^ m := by
  let C : Fin (m + n) → ℝ :=
    Fin.append (fun _ : Fin m ↦ g.gaussNorm v.val 1) (fun _ : Fin n ↦ f.gaussNorm v.val 1)
  refine (finitePlace_det_le_prod_col v (f.sylvester g m n) C
    (fun j ↦ j.addCases (fun _ ↦ by simpa [C] using g.gaussNorm_nonneg v.val zero_le_one)
      (fun _ ↦ by simpa [C] using f.gaussNorm_nonneg v.val zero_le_one)) fun i j ↦ by
      cases j using Fin.addCases with
      | left j₁ =>
        simp only [sylvester, Matrix.of_apply, Fin.addCases_left, C, Fin.append_left]
        split_ifs; · exact finitePlace_coeff_le_gaussNorm v g _
        · rw [map_zero]; exact g.gaussNorm_nonneg v.val zero_le_one
      | right j₁ =>
        simp only [sylvester, Matrix.of_apply, Fin.addCases_right, C, Fin.append_right]
        split_ifs; · exact finitePlace_coeff_le_gaussNorm v f _
        · rw [map_zero]; exact f.gaussNorm_nonneg v.val zero_le_one).trans_eq ?_
  rw [Fin.prod_univ_add]
  simp only [C, Fin.append_left, Fin.append_right, prod_const, card_fin, mul_comm]
/-- **Nonarchimedean Ultrametric Discriminant Bound**: at every finite place $v$ of a number field
$K$, for any $f \in K[X]$ of degree $d \ge 1$, $|\mathrm{disc}(f)|_v \le \|f\|_v^{2d - 2}$. -/
theorem finitePlace_discr_le_gaussNorm (v : FinitePlace K) {f : K[X]} (hd : 1 ≤ f.natDegree) :
    v f.discr ≤ f.gaussNorm v.val 1 ^ (2 * f.natDegree - 2) := by
  have hn0 : f.natDegree ≠ 0 := by omega
  let i₀ : Fin (f.natDegree - 1 + f.natDegree) := ⟨2 * f.natDegree - 2, by omega⟩
  let R : Fin (f.natDegree - 1 + f.natDegree) → ℝ :=
    fun i ↦ if i = i₀ then 1 else f.gaussNorm v.val 1
  have hAR : ∀ i j, v (f.sylvesterDeriv i j) ≤ R i := fun i j ↦ by
    dsimp only [R]; rw [sylvesterDeriv, dite_eq_right hn0]
    by_cases hi : i = i₀
    · subst hi; simp only [↓reduceIte]; change v (((f.derivative.sylvester f (f.natDegree - 1)
        f.natDegree).updateRow i₀ _) i₀ j) ≤ 1
      rw [Matrix.updateRow_self]; split_ifs <;> first | simp | exact finitePlace_natCast_le_one v _
    · simp only [hi, ↓reduceIte]
      change v (((f.derivative.sylvester f (f.natDegree - 1) f.natDegree).updateRow i₀ _) i j) ≤ _
      rw [Matrix.updateRow_ne hi]
      cases j using Fin.addCases with
      | left j₁ =>
        simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
        split_ifs; · exact finitePlace_coeff_le_gaussNorm v f _
        · rw [map_zero]; exact f.gaussNorm_nonneg v.val zero_le_one
      | right j₁ =>
        simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
        split_ifs
        · rw [coeff_derivative, map_mul,
            show ((i - j₁ : ℕ) : K) + 1 = ((i - j₁ + 1 : ℕ) : K) by push_cast; rfl]
          exact (mul_le_mul (finitePlace_coeff_le_gaussNorm v f _) (finitePlace_natCast_le_one v _)
            (v.val.nonneg _) (f.gaussNorm_nonneg v.val zero_le_one)).trans_eq (mul_one _)
        · rw [map_zero]; exact f.gaussNorm_nonneg v.val zero_le_one
  rw [Polynomial.discr, map_mul, map_pow, map_neg_eq_map, map_one, one_pow, mul_one,
    ← Matrix.det_transpose]
  refine (finitePlace_det_le_prod_col v f.sylvesterDeriv.transpose R
    (fun i ↦ by dsimp [R]; split_ifs; · exact zero_le_one
                · exact f.gaussNorm_nonneg v.val zero_le_one) fun i j ↦ hAR j i).trans_eq ?_
  rw [← mul_prod_erase univ R (mem_univ i₀), show R i₀ = 1 by simp [R], one_mul,
    prod_congr (g := fun _ ↦ f.gaussNorm v.val 1) rfl fun i hi ↦ by simp [R, (mem_erase.mp hi).1],
    prod_const, card_erase_of_mem (mem_univ i₀), card_fin]; congr 1; omega
private lemma gaussNorm_eq_iSup_coeff (v : FinitePlace K) (f : K[X]) :
    f.gaussNorm v.val 1 = ⨆ i : Fin (f.natDegree + 1), v (f.coeff i) := by
  refine le_antisymm ?_ (Real.iSup_le (fun i ↦ finitePlace_coeff_le_gaussNorm v f i)
    (f.gaussNorm_nonneg v.val zero_le_one))
  obtain ⟨k, hk⟩ := f.exists_eq_gaussNorm v.val 1; rw [hk, one_pow, mul_one]
  by_cases hle : k ≤ f.natDegree
  · exact Finite.le_ciSup_of_le (f := fun i : Fin (f.natDegree + 1) ↦ v (f.coeff i))
      ⟨k, Nat.lt_succ_of_le hle⟩ le_rfl
  · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hle), map_zero]
    exact Real.iSup_nonneg_of_nonnegHomClass v _
private lemma hasFiniteMulSupport_gaussNorm {f : K[X]} (hf : f ≠ 0) :
    Function.HasFiniteMulSupport fun v : FinitePlace K ↦ f.gaussNorm v.val 1 := by
  have hvec : (fun i : Fin (f.natDegree + 1) ↦ f.coeff i) ≠ 0 := fun h ↦
    leadingCoeff_ne_zero.mpr hf (congrFun h (Fin.last f.natDegree))
  simpa [gaussNorm_eq_iSup_coeff] using FinitePlace.hasFiniteMulSupport_iSup hvec
private lemma gaussNorm_pos_of_ne_zero (v : FinitePlace K) {f : K[X]} (hf : f ≠ 0) :
    0 < f.gaussNorm v.val 1 := (v.val.pos (leadingCoeff_ne_zero.mpr hf)).trans_le
    (finitePlace_coeff_le_gaussNorm v f f.natDegree)
/-- Finite-place Gauss-norm product $\prod_{v \nmid \infty} \|f\|_v$ of $f \in K[X]$. -/
@[expose] noncomputable def polyFiniteNormProd (f : K[X]) : ℝ :=
  ∏ᶠ v : FinitePlace K, f.gaussNorm v.val 1
/-- Relative Fubini–Study multiplicative measure of $f \in K[X]$ over a number field $K$. -/
@[expose] noncomputable def polyFSRelHeight (f : K[X]) : ℝ :=
  (∏ w : InfinitePlace K, polyFSMeasure (f.map w.embedding) ^ w.mult) * polyFiniteNormProd f
/-- Relative Mahler multiplicative measure of $f \in K[X]$ over a number field $K$. -/
@[expose] noncomputable def polyMahlerRelHeight (f : K[X]) : ℝ :=
  (∏ w : InfinitePlace K, (f.map w.embedding).mahlerMeasure ^ w.mult) * polyFiniteNormProd f
/-- Global scale-invariant **Fubini–Study height** $h_{\mathrm{FS}}(f)$ of $f \in K[X]$. -/
@[expose] noncomputable def polyFSHeight (f : K[X]) : ℝ :=
  ((finrank ℚ K : ℝ))⁻¹ * Real.log (polyFSRelHeight f)
/-- Global scale-invariant **Mahler height** $h_M(f)$ of $f \in K[X]$. -/
@[expose] noncomputable def polyMahlerHeight (f : K[X]) : ℝ :=
  ((finrank ℚ K : ℝ))⁻¹ * Real.log (polyMahlerRelHeight f)
private lemma polyFiniteNormProd_pos {f : K[X]} (hf : f ≠ 0) : 0 < polyFiniteNormProd f :=
  finprod_pos_of_pos (hasFiniteMulSupport_gaussNorm hf) fun v ↦ gaussNorm_pos_of_ne_zero v hf
private lemma polyFSRelHeight_pos {f : K[X]} (hf : f ≠ 0) : 0 < polyFSRelHeight f :=
  mul_pos (prod_pos fun _ _ ↦ pow_pos ((polyFSMeasure_properties _ 0 0 0).2.1.mpr
    (Polynomial.map_ne_zero hf)) _) (polyFiniteNormProd_pos hf)
private lemma polyMahlerRelHeight_pos {f : K[X]} (hf : f ≠ 0) : 0 < polyMahlerRelHeight f :=
  mul_pos (prod_pos fun _ _ ↦ pow_pos (mahlerMeasure_pos_of_ne_zero (Polynomial.map_ne_zero hf)) _)
    (polyFiniteNormProd_pos hf)
private lemma polyFiniteNormProd_mul {f g : K[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    polyFiniteNormProd (f * g) = polyFiniteNormProd f * polyFiniteNormProd g := by
  simp only [polyFiniteNormProd]
  rw [← finprod_mul_distrib (hasFiniteMulSupport_gaussNorm hf) (hasFiniteMulSupport_gaussNorm hg)]
  exact finprod_congr fun v ↦ gaussNorm_mul (FinitePlace.add_le v) zero_lt_one f g
private lemma polyFiniteNormProd_C (c : K) : polyFiniteNormProd (C c) = ∏ᶠ v : FinitePlace K, v c :=
  finprod_congr fun v ↦ gaussNorm_C v.val 1 c
private lemma finprod_v_pow_mul {c r : K} (hc : c ≠ 0) (hr : r ≠ 0) (k : ℕ) :
    (∏ᶠ v : FinitePlace K, v (c ^ k * r)) =
      (∏ᶠ v : FinitePlace K, v c) ^ k * ∏ᶠ v : FinitePlace K, v r := by
  simp_rw [map_mul, map_pow]
  rw [finprod_mul_distrib (hasFiniteMulSupport_pow (FinitePlace.hasFiniteMulSupport hc) k)
      (FinitePlace.hasFiniteMulSupport hr), ← finprod_pow (FinitePlace.hasFiniteMulSupport hc) k]
private lemma natDegree_linear_sub {R : Type*} [CommRing R] (a : R) {b : R}
    (hb : b ≠ 0) : (C b * X - C a).natDegree = 1 := by
  have hcb : (C b * X).natDegree = 1 := natDegree_C_mul_X _ hb
  rw [sub_eq_add_neg, ← map_neg, natDegree_add_eq_left_of_natDegree_lt]
  · exact hcb
  · rw [natDegree_C, hcb]; omega
/-- **Global Polynomial Height Properties**: for nonzero $f, g \in K[X]$ and $c \in K^\times$:
nonnegativity, scale invariance, exact additivity on products, and sharp comparison
$h_M(f) \le h_{\mathrm{FS}}(f) \le h_M(f) + \frac{\deg f}{2}\log 2$. -/
theorem polyFSHeight_and_mahler_properties {f g : K[X]} (hf : f ≠ 0) (hg : g ≠ 0)
    {c : K} (hc : c ≠ 0) : 0 ≤ polyMahlerHeight f ∧ polyMahlerHeight f ≤ polyFSHeight f ∧
      polyFSHeight f ≤ polyMahlerHeight f + ((f.natDegree : ℝ) / 2) * Real.log 2 ∧
      polyFSHeight (C c * f) = polyFSHeight f ∧ polyMahlerHeight (C c * f) = polyMahlerHeight f ∧
      polyFSHeight (f * g) = polyFSHeight f + polyFSHeight g ∧
      polyMahlerHeight (f * g) = polyMahlerHeight f + polyMahlerHeight g := by
  have hdK : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hFS_C : polyFSRelHeight (C c) = 1 := by
    simp only [polyFSRelHeight, polyFiniteNormProd_C, Polynomial.map_C,
      (polyFSMeasure_properties 0 0 _ 0).2.2.1, InfinitePlace.norm_embedding_eq]
    exact prod_abs_eq_one hc
  have hM_C : polyMahlerRelHeight (C c) = 1 := by
    simp only [polyMahlerRelHeight, polyFiniteNormProd_C, Polynomial.map_C, mahlerMeasure_const,
      InfinitePlace.norm_embedding_eq]; exact prod_abs_eq_one hc
  have hFS_mul : ∀ p q : K[X], p ≠ 0 → q ≠ 0 →
      polyFSRelHeight (p * q) = polyFSRelHeight p * polyFSRelHeight q := fun p q hp hq ↦ by
    simp only [polyFSRelHeight, Polynomial.map_mul, (polyFSMeasure_properties _ _ 0 0).2.2.2.2.2,
      mul_pow, prod_mul_distrib, polyFiniteNormProd_mul hp hq]; ring
  have hM_mul : ∀ p q : K[X], p ≠ 0 → q ≠ 0 →
      polyMahlerRelHeight (p * q) = polyMahlerRelHeight p * polyMahlerRelHeight q :=
    fun p q hp hq ↦ by
      simp only [polyMahlerRelHeight, Polynomial.map_mul, mahlerMeasure_mul, mul_pow,
        prod_mul_distrib, polyFiniteNormProd_mul hp hq]; ring
  refine ⟨mul_nonneg (inv_nonneg.mpr hdK.le) (Real.log_nonneg (by
      have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
      rw [← prod_abs_eq_one hlc, polyMahlerRelHeight, polyFiniteNormProd]
      exact mul_le_mul (finset_prod_le_prod (fun w _ ↦ pow_nonneg (w.val.nonneg _) _) fun w _ ↦
          pow_le_pow_left₀ (show 0 ≤ w f.leadingCoeff from w.val.nonneg _) (by
            rw [← InfinitePlace.norm_embedding_eq,
              ← leadingCoeff_map_of_injective w.embedding.injective]
            exact leadingCoeff_le_mahlerMeasure _) _)
        (finprod_le_finprod_of_nonneg (FinitePlace.hasFiniteMulSupport hlc)
          (hasFiniteMulSupport_gaussNorm hf) (fun v ↦ v.val.nonneg _)
          fun v ↦ finitePlace_coeff_le_gaussNorm v f f.natDegree)
        (finprod_nonneg fun v ↦ v.val.nonneg _)
        (prod_nonneg fun _ _ ↦ pow_nonneg (mahlerMeasure_nonneg _) _))),
    mul_le_mul_of_nonneg_left (Real.log_le_log (polyMahlerRelHeight_pos hf)
      (mul_le_mul_of_nonneg_right (finset_prod_le_prod (fun _ _ ↦ pow_nonneg
        (mahlerMeasure_nonneg _) _) fun w _ ↦ pow_le_pow_left₀ (mahlerMeasure_nonneg _)
        (polyFSMeasure_mahler_comparison _).1 _) (polyFiniteNormProd_pos hf).le))
      (inv_nonneg.mpr hdK.le), ?_,
    by rw [polyFSHeight, hFS_mul _ f (C_ne_zero.mpr hc) hf, hFS_C, one_mul, polyFSHeight],
    by rw [polyMahlerHeight, hM_mul _ f (C_ne_zero.mpr hc) hf, hM_C, one_mul, polyMahlerHeight],
    by rw [polyFSHeight, polyFSHeight, polyFSHeight, hFS_mul f g hf hg,
        Real.log_mul (polyFSRelHeight_pos hf).ne' (polyFSRelHeight_pos hg).ne', mul_add],
    by rw [polyMahlerHeight, polyMahlerHeight, polyMahlerHeight, hM_mul f g hf hg,
        Real.log_mul (polyMahlerRelHeight_pos hf).ne' (polyMahlerRelHeight_pos hg).ne', mul_add]⟩
  have hFS_le_M : polyFSRelHeight f ≤
      ((Real.sqrt 2) ^ f.natDegree) ^ finrank ℚ K * polyMahlerRelHeight f := by
    have h1 : ∏ w : InfinitePlace K, polyFSMeasure (f.map w.embedding) ^ w.mult ≤
        ∏ w : InfinitePlace K,
          (((Real.sqrt 2) ^ f.natDegree) ^ w.mult * (f.map w.embedding).mahlerMeasure ^ w.mult) :=
      finset_prod_le_prod (fun _ _ ↦ pow_nonneg (polyFSMeasure_properties _ 0 0 0).1 _)
        fun w _ ↦ by
          rw [← mul_pow]; refine pow_le_pow_left₀ (polyFSMeasure_properties _ 0 0 0).1 ?_ _
          simpa [natDegree_map_eq_of_injective w.embedding.injective] using
            (polyFSMeasure_mahler_comparison (f.map w.embedding)).2
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq] at h1
    simpa [polyFSRelHeight, polyMahlerRelHeight, mul_assoc] using
      mul_le_mul_of_nonneg_right h1 (polyFiniteNormProd_pos hf).le
  have hlog := Real.log_le_log (polyFSRelHeight_pos hf) hFS_le_M
  rw [Real.log_mul (by positivity) (polyMahlerRelHeight_pos hf).ne', Real.log_pow, Real.log_pow,
    Real.log_sqrt (by norm_num)] at hlog
  rw [polyFSHeight, polyMahlerHeight]
  refine (mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hdK.le)).trans_eq ?_
  field_simp [hdK.ne']; ring
/-- **Exact Agreement with Module 1 `pointFSHeight`**: for any nonzero projective point
$[a : b] \in \mathbb{P}^1(K)$, the Fubini–Study polynomial height of $bX - a$ equals
`pointFSHeight [a : b]`. -/
theorem polyFSHeight_linear_eq_pointFSHeight {a b : K} (hab : (![a, b] : Fin 2 → K) ≠ 0) :
    polyFSHeight (C b * X - C a) = pointFSHeight (Projectivization.mk K ![a, b] hab) := by
  have hrel : polyFSRelHeight (C b * X - C a) = arakelovMulHeight (![a, b] : Fin 2 → K) := by
    rw [polyFSRelHeight, polyFiniteNormProd, arakelovMulHeight_eq hab]; congr 1
    · refine prod_congr rfl fun w _ ↦ ?_
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        (polyFSMeasure_properties 0 0 _ _).2.2.2.2.1]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ w.mult, ← Real.rpow_mul (by positivity)]
      have hsum : (∑ i ∈ @univ (Fin 2) (Fintype.ofFinite _), ‖w.embedding (![a, b] i)‖ ^ 2) =
          ‖w.embedding a‖ ^ 2 + ‖w.embedding b‖ ^ 2 := by
        convert Fin.sum_univ_two (f := fun i : Fin 2 ↦ ‖w.embedding (![a, b] i)‖ ^ 2) <;> rfl
      rw [hsum]; congr 1; ring
    · refine finprod_congr fun v ↦ ?_
      rcases eq_or_ne b 0 with rfl | hb
      · rw [map_zero, zero_mul, zero_sub, show -C a = C (-a) by simp, gaussNorm_C v.val 1 (-a),
          map_neg_eq_map]; change v a = _; have hva : 0 ≤ v a := v.val.nonneg a
        exact le_antisymm (Finite.le_ciSup_of_le (f := fun i : Fin 2 ↦ v (![a, 0] i)) 0 le_rfl)
          (Real.iSup_le (fun i ↦ by fin_cases i <;> simp [hva]) hva)
      · rw [gaussNorm_eq_iSup_coeff, natDegree_linear_sub a hb]
        have hc0 : (C b * X - C a).coeff 0 = -a := by simp
        have hc1 : (C b * X - C a).coeff 1 = b := by simp
        refine le_antisymm (Real.iSup_le (fun i ↦ ?_) (Real.iSup_nonneg_of_nonnegHomClass v _))
          (Real.iSup_le (fun i ↦ ?_) (Real.iSup_nonneg_of_nonnegHomClass v _))
        · fin_cases i
          · simpa [hc0] using Finite.le_ciSup_of_le (f := fun j : Fin 2 ↦ v (![a, b] j)) 0 le_rfl
          · simpa [hc1] using Finite.le_ciSup_of_le (f := fun j : Fin 2 ↦ v (![a, b] j)) 1 le_rfl
        · fin_cases i
          · change v a ≤ _; conv_lhs => rw [← map_neg_eq_map, ← hc0]
            exact Finite.le_ciSup_of_le (f := fun j : Fin 2 ↦ v ((C b * X - C a).coeff j)) 0 le_rfl
          · change v b ≤ _; conv_lhs => rw [← hc1]
            exact Finite.le_ciSup_of_le (f := fun j : Fin 2 ↦ v ((C b * X - C a).coeff j)) 1 le_rfl
  have hdK : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  rw [polyFSHeight, hrel, pointFSHeight_mk hab, arakelovMulHeight_of_ne_zero hab, Real.log_pow]
  field_simp [hdK.ne']
/-- Nonarchimedean (finite-place) Arakelov resultant height of $f, g \in K[X]$. -/
@[expose] noncomputable def resultantFiniteHeight (f g : K[X]) : ℝ :=
  ((finrank ℚ K : ℝ))⁻¹ * Real.log (polyFiniteNormProd f ^ g.natDegree *
    polyFiniteNormProd g ^ f.natDegree / ∏ᶠ v : FinitePlace K, v (f.resultant g))
/-- Archimedean chordal Green pairing of $f, g \in K[X]$. -/
@[expose] noncomputable def resultantArchGreen (f g : K[X]) : ℝ :=
  ((finrank ℚ K : ℝ))⁻¹ * ∑ w : InfinitePlace K, (w.mult : ℝ) *
    (-Real.log (((f.map w.embedding).roots ×ˢ (g.map w.embedding).roots).map
      fun pq ↦ chordalDist pq.1 pq.2).prod)
/-- **Exact Global Arakelov Resultant Height Formula and Sharp Bounds** over any `NumberField K`:
exact decomposition $h_{\mathrm{fin}}(\mathrm{Res}(f, g)) + g_\infty(f, g) =
\deg(g) h_{\mathrm{FS}}(f) + \deg(f) h_{\mathrm{FS}}(g)$, nonnegativity of both summands, sharp
Fubini–Study and Mahler upper bounds, and global chordal root-separation lower bounds. -/
theorem resultant_arakelov_height_formula {f g : K[X]} (hf : f ≠ 0) (hg : g ≠ 0)
    (hres : f.resultant g ≠ 0) : resultantFiniteHeight f g + resultantArchGreen f g =
        (g.natDegree : ℝ) * polyFSHeight f + (f.natDegree : ℝ) * polyFSHeight g ∧
      0 ≤ resultantFiniteHeight f g ∧ 0 ≤ resultantArchGreen f g ∧ resultantFiniteHeight f g ≤
        (g.natDegree : ℝ) * polyFSHeight f + (f.natDegree : ℝ) * polyFSHeight g ∧
      resultantFiniteHeight f g ≤
        (g.natDegree : ℝ) * polyMahlerHeight f + (f.natDegree : ℝ) * polyMahlerHeight g +
          ((f.natDegree * g.natDegree : ℕ) : ℝ) * Real.log 2 ∧ (∀ (w₀ : InfinitePlace K) (α β : ℂ),
        (f.map w₀.embedding).IsRoot α → (g.map w₀.embedding).IsRoot β →
        -((w₀.mult : ℝ) / (finrank ℚ K : ℝ) * Real.log (chordalDist α β)) ≤
          (g.natDegree : ℝ) * polyFSHeight f + (f.natDegree : ℝ) * polyFSHeight g -
            resultantFiniteHeight f g) := by
  let ch : InfinitePlace K → ℝ := fun w ↦
    (((f.map w.embedding).roots ×ˢ (g.map w.embedding).roots).map
      fun pq ↦ chordalDist pq.1 pq.2).prod
  let Nf := polyFiniteNormProd f; let Ng := polyFiniteNormProd g
  let Rf := ∏ᶠ v : FinitePlace K, v (f.resultant g)
  have hdK : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hfin_pos : 0 < Rf :=
    finprod_pos_of_pos (FinitePlace.hasFiniteMulSupport hres) fun v ↦ v.val.pos hres
  have hres_map : ∀ w : InfinitePlace K,
      ‖(f.map w.embedding).resultant (g.map w.embedding)‖ = w (f.resultant g) := fun w ↦ by
    rw [resultant_map_of_natDegree_eq w.embedding
      (natDegree_map_eq_of_injective w.embedding.injective f)
      (natDegree_map_eq_of_injective w.embedding.injective g), InfinitePlace.norm_embedding_eq]
  have hch_pos : ∀ w : InfinitePlace K, 0 < ch w := fun w ↦ by
    have hne : 0 < ‖(f.map w.embedding).resultant (g.map w.embedding)‖ := by
      rw [hres_map w, ← InfinitePlace.norm_embedding_eq]
      exact norm_pos_iff.mpr ((map_ne_zero_iff w.embedding w.embedding.injective).mpr hres)
    rw [norm_resultant_eq_polyFSMeasure_mul_chordal (Polynomial.map_ne_zero hf)
      (Polynomial.map_ne_zero hg)] at hne
    exact pos_of_mul_pos_right hne (mul_nonneg (pow_nonneg (polyFSMeasure_properties _ 0 0 0).1 _)
      (pow_nonneg (polyFSMeasure_properties _ 0 0 0).1 _))
  have hpf := prod_abs_eq_one hres
  have hloc : ∀ w : InfinitePlace K, w (f.resultant g) ^ w.mult =
      (polyFSMeasure (f.map w.embedding) ^ w.mult) ^ g.natDegree *
        (polyFSMeasure (g.map w.embedding) ^ w.mult) ^ f.natDegree * ch w ^ w.mult := fun w ↦ by
    rw [← hres_map w, norm_resultant_eq_polyFSMeasure_mul_chordal (Polynomial.map_ne_zero hf)
      (Polynomial.map_ne_zero hg), natDegree_map_eq_of_injective w.embedding.injective,
      natDegree_map_eq_of_injective w.embedding.injective, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
      mul_comm g.natDegree w.mult, mul_comm f.natDegree w.mult, pow_mul, pow_mul]
  simp_rw [hloc, prod_mul_distrib, prod_pow] at hpf
  have hratio : polyFSRelHeight f ^ g.natDegree * polyFSRelHeight g ^ f.natDegree =
      (Nf ^ g.natDegree * Ng ^ f.natDegree / Rf) * (∏ w : InfinitePlace K, ch w ^ w.mult)⁻¹ := by
    have hch_ne : (∏ w : InfinitePlace K, ch w ^ w.mult) ≠ 0 :=
      (prod_pos fun w _ ↦ pow_pos (hch_pos w) _).ne'
    simp only [polyFSRelHeight, mul_pow]; field_simp [hfin_pos.ne', hch_ne]
    linear_combination (Nf ^ g.natDegree * Ng ^ f.natDegree) * hpf
  have hfin_nn : 0 ≤ resultantFiniteHeight f g := by
    have hs1 := hasFiniteMulSupport_pow (hasFiniteMulSupport_gaussNorm hf) g.natDegree
    have hs2 := hasFiniteMulSupport_pow (hasFiniteMulSupport_gaussNorm hg) f.natDegree
    refine mul_nonneg (inv_nonneg.mpr hdK.le) (Real.log_nonneg ?_)
    rw [one_le_div hfin_pos, polyFiniteNormProd, polyFiniteNormProd,
      finprod_pow (hasFiniteMulSupport_gaussNorm hf) g.natDegree,
      finprod_pow (hasFiniteMulSupport_gaussNorm hg) f.natDegree, ← finprod_mul_distrib hs1 hs2]
    exact finprod_le_finprod_of_nonneg (FinitePlace.hasFiniteMulSupport hres) (hs1.mul hs2)
      (fun v ↦ v.val.nonneg _) fun v ↦ finitePlace_resultant_le_gaussNorm v f g _ _
  have harch_nn : 0 ≤ resultantArchGreen f g :=
    mul_nonneg (inv_nonneg.mpr hdK.le) (sum_nonneg fun w _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (neg_nonneg.mpr (Real.log_nonpos (hch_pos w).le (multiset_chordal_prod_le_one _))))
  have heq : resultantFiniteHeight f g + resultantArchGreen f g =
      (g.natDegree : ℝ) * polyFSHeight f + (f.natDegree : ℝ) * polyFSHeight g := by
    have hlog := congrArg Real.log hratio
    rw [Real.log_mul (pow_pos (polyFSRelHeight_pos hf) _).ne'
        (pow_pos (polyFSRelHeight_pos hg) _).ne', Real.log_pow, Real.log_pow,
      Real.log_mul (div_pos (mul_pos (pow_pos (polyFiniteNormProd_pos hf) _)
        (pow_pos (polyFiniteNormProd_pos hg) _)) hfin_pos).ne'
        (inv_pos.mpr (prod_pos fun w _ ↦ pow_pos (hch_pos w) _)).ne',
      Real.log_inv, Real.log_prod fun w _ ↦ (pow_pos (hch_pos w) _).ne'] at hlog
    simp_rw [Real.log_pow] at hlog
    rw [resultantFiniteHeight, resultantArchGreen, polyFSHeight, polyFSHeight]
    change _ + ((finrank ℚ K : ℝ))⁻¹ * ∑ w : InfinitePlace K, (w.mult : ℝ) * (-Real.log (ch w)) = _
    rw [show ∑ w : InfinitePlace K, (w.mult : ℝ) * (-Real.log (ch w)) =
          -∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (ch w) by
        rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ ↦ by ring, ← mul_add, ← hlog]; ring
  refine ⟨heq, hfin_nn, harch_nn, by linarith, ?_, fun w₀ α β hα hβ ↦ ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left
      (polyFSHeight_and_mahler_properties hf hg (one_ne_zero (α := K))).2.2.1
      (Nat.cast_nonneg (α := ℝ) g.natDegree)
    have h2 := mul_le_mul_of_nonneg_left
      (polyFSHeight_and_mahler_properties hg hf (one_ne_zero (α := K))).2.2.1
      (Nat.cast_nonneg (α := ℝ) f.natDegree)
    push_cast; linarith
  · have hmem : (α, β) ∈ (f.map w₀.embedding).roots ×ˢ (g.map w₀.embedding).roots :=
      Multiset.mem_product.mpr ⟨(mem_roots (Polynomial.map_ne_zero hf)).mpr hα,
        (mem_roots (Polynomial.map_ne_zero hg)).mpr hβ⟩
    have hch_le : ch w₀ ≤ chordalDist α β := by
      dsimp only [ch]; rw [← Multiset.cons_erase hmem, Multiset.map_cons, Multiset.prod_cons]
      nlinarith [multiset_chordal_prod_le_one
        (((f.map w₀.embedding).roots ×ˢ (g.map w₀.embedding).roots).erase (α, β)),
        (chordalDist_properties α β).1]
    have hmul : ((finrank ℚ K : ℝ))⁻¹ * ((w₀.mult : ℝ) * (-Real.log (chordalDist α β))) ≤
        resultantArchGreen f g := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
        (neg_le_neg (Real.log_le_log (hch_pos w₀) hch_le)) (Nat.cast_nonneg w₀.mult)).trans
        (single_le_sum (fun w _ ↦ mul_nonneg (Nat.cast_nonneg w.mult)
          (neg_nonneg.mpr (Real.log_nonpos (hch_pos w).le (multiset_chordal_prod_le_one _))))
          (mem_univ w₀))) (inv_nonneg.mpr hdK.le)
    rw [show -((w₀.mult : ℝ) / (finrank ℚ K : ℝ) * Real.log (chordalDist α β)) =
      ((finrank ℚ K : ℝ))⁻¹ * ((w₀.mult : ℝ) * (-Real.log (chordalDist α β))) by ring]
    linarith
/-- Scale invariance, symmetry, and bilinearity of `resultantFiniteHeight` and
`resultantArchGreen` over any number field $K$. -/
theorem resultantHeight_scale_symm_bilinear {f₁ f₂ g : K[X]}
    (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hg : g ≠ 0)
    (hres₁ : f₁.resultant g ≠ 0) (hres₂ : f₂.resultant g ≠ 0) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    resultantFiniteHeight (C a * f₁) (C b * g) = resultantFiniteHeight f₁ g ∧
      resultantArchGreen (C a * f₁) (C b * g) = resultantArchGreen f₁ g ∧
      resultantFiniteHeight f₁ g = resultantFiniteHeight g f₁ ∧
      resultantArchGreen f₁ g = resultantArchGreen g f₁ ∧ resultantFiniteHeight (f₁ * f₂) g =
        resultantFiniteHeight f₁ g + resultantFiniteHeight f₂ g ∧ resultantArchGreen (f₁ * f₂) g =
        resultantArchGreen f₁ g + resultantArchGreen f₂ g := by
  let N := @polyFiniteNormProd K _ _
  let Rf : K[X] → ℝ := fun p ↦ ∏ᶠ v : FinitePlace K, v (p.resultant g)
  have hres_mul : (f₁ * f₂).resultant g = f₁.resultant g * f₂.resultant g := by
    simpa [natDegree_mul hf₁ hf₂] using resultant_mul_left f₁ f₂ g g.natDegree le_rfl
  have hbil_fin : resultantFiniteHeight (f₁ * f₂) g =
      resultantFiniteHeight f₁ g + resultantFiniteHeight f₂ g := by
    have hden : Rf (f₁ * f₂) = Rf f₁ * Rf f₂ := by
      dsimp only [Rf]; simp_rw [hres_mul, map_mul]
      exact finprod_mul_distrib (FinitePlace.hasFiniteMulSupport hres₁)
        (FinitePlace.hasFiniteMulSupport hres₂)
    have hp : ∀ {p : K[X]}, p ≠ 0 → p.resultant g ≠ 0 →
        0 < N p ^ g.natDegree * N g ^ p.natDegree / Rf p := fun hp0 hpr ↦
      div_pos (mul_pos (pow_pos (polyFiniteNormProd_pos hp0) _)
        (pow_pos (polyFiniteNormProd_pos hg) _))
        (finprod_pos_of_pos (FinitePlace.hasFiniteMulSupport hpr) fun v ↦ v.val.pos hpr)
    have hNmul : N (f₁ * f₂) = N f₁ * N f₂ := polyFiniteNormProd_mul hf₁ hf₂
    rw [resultantFiniteHeight, resultantFiniteHeight, resultantFiniteHeight]
    change _ * Real.log (N (f₁ * f₂) ^ g.natDegree * N g ^ (f₁ * f₂).natDegree / Rf (f₁ * f₂)) =
      _ * Real.log (N f₁ ^ g.natDegree * N g ^ f₁.natDegree / Rf f₁) +
      _ * Real.log (N f₂ ^ g.natDegree * N g ^ f₂.natDegree / Rf f₂)
    rw [hden, natDegree_mul hf₁ hf₂, hNmul, mul_pow, pow_add,
      show (N f₁ ^ g.natDegree * N f₂ ^ g.natDegree) * (N g ^ f₁.natDegree * N g ^ f₂.natDegree) /
          (Rf f₁ * Rf f₂) = (N f₁ ^ g.natDegree * N g ^ f₁.natDegree / Rf f₁) *
          (N f₂ ^ g.natDegree * N g ^ f₂.natDegree / Rf f₂) by ring,
      Real.log_mul (hp hf₁ hres₁).ne' (hp hf₂ hres₂).ne', mul_add]
  refine ⟨?_, ?_, ?_, ?_, hbil_fin, ?_⟩
  · have hres_sc : (C a * f₁).resultant (C b * g) =
        a ^ g.natDegree * (b ^ f₁.natDegree * f₁.resultant g) := by
      change (C a * f₁).resultant (C b * g) (C a * f₁).natDegree (C b * g).natDegree = _
      rw [natDegree_C_mul ha, natDegree_C_mul hb, resultant_C_mul_left, resultant_C_mul_right]
    have ha_pos : (0 : ℝ) < (∏ᶠ v : FinitePlace K, v a) ^ g.natDegree :=
      pow_pos (finprod_pos_of_pos (FinitePlace.hasFiniteMulSupport ha) fun v ↦ v.val.pos ha) _
    have hb_pos : (0 : ℝ) < (∏ᶠ v : FinitePlace K, v b) ^ f₁.natDegree :=
      pow_pos (finprod_pos_of_pos (FinitePlace.hasFiniteMulSupport hb) fun v ↦ v.val.pos hb) _
    rw [resultantFiniteHeight, resultantFiniteHeight, hres_sc,
      finprod_v_pow_mul ha (mul_ne_zero (pow_ne_zero _ hb) hres₁), finprod_v_pow_mul hb hres₁,
      natDegree_C_mul ha, natDegree_C_mul hb, polyFiniteNormProd_mul (C_ne_zero.mpr ha) hf₁,
      polyFiniteNormProd_mul (C_ne_zero.mpr hb) hg, polyFiniteNormProd_C, polyFiniteNormProd_C,
      mul_pow, mul_pow]; congr 2; field_simp [ha_pos.ne', hb_pos.ne']
  · simp only [resultantArchGreen, Polynomial.map_mul, Polynomial.map_C]
    congr 1; refine sum_congr rfl fun w _ ↦ ?_
    rw [roots_C_mul _ ((map_ne_zero_iff w.embedding w.embedding.injective).mpr ha),
      roots_C_mul _ ((map_ne_zero_iff w.embedding w.embedding.injective).mpr hb)]
  · simp only [resultantFiniteHeight]; rw [resultant_comm f₁ g]
    simp_rw [show ∀ v : FinitePlace K,
      v ((-1 : K) ^ (f₁.natDegree * g.natDegree) * g.resultant f₁) = v (g.resultant f₁) from
      fun v ↦ by rw [map_mul, map_pow, map_neg_eq_map, map_one, one_pow, one_mul],
      mul_comm (polyFiniteNormProd f₁ ^ g.natDegree)]
  · simp only [resultantArchGreen]; congr 1; refine sum_congr rfl fun w _ ↦ ?_
    congr 3; rw [← Multiset.map_swap_product (f₁.map w.embedding).roots (g.map w.embedding).roots,
      Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun (pq : ℂ × ℂ) _ ↦
      (chordalDist_properties pq.1 pq.2).2.1)
  · have h1 := (resultant_arakelov_height_formula hf₁ hg hres₁).1
    have h2 := (resultant_arakelov_height_formula hf₂ hg hres₂).1
    have h12 := (resultant_arakelov_height_formula (mul_ne_zero hf₁ hf₂) hg
      (by rw [hres_mul]; exact mul_ne_zero hres₁ hres₂)).1
    rw [natDegree_mul hf₁ hf₂, (polyFSHeight_and_mahler_properties hf₁ hf₂ ha).2.2.2.2.2.1,
      hbil_fin] at h12; push_cast at h12; linarith
/-- Nonarchimedean (finite-place) Arakelov discriminant height of $f \in K[X]$. -/
@[expose] noncomputable def discrFiniteHeight (f : K[X]) : ℝ := ((finrank ℚ K : ℝ))⁻¹ *
    Real.log (polyFiniteNormProd f ^ (2 * f.natDegree - 2) / ∏ᶠ v : FinitePlace K, v f.discr)
/-- Archimedean Arakelov discriminant Green contribution of $f \in K[X]$. -/
@[expose] noncomputable def discrArchGreen (f : K[X]) : ℝ :=
  ((finrank ℚ K : ℝ))⁻¹ * ∑ w : InfinitePlace K, (w.mult : ℝ) *
    Real.log (polyFSMeasure (f.map w.embedding) ^ (2 * f.natDegree - 2) / ‖w.embedding f.discr‖)
/-- **Exact Global Arakelov Discriminant Height Formula and Sharp Bounds** over any
`NumberField K`: for $f \in K[X]$ with $\deg f \ge 1$ and $\mathrm{disc}(f) \neq 0$, proves
$h_{\mathrm{fin}}(\mathrm{disc}(f)) + g_\infty(\mathrm{disc}(f)) =
(2\deg f - 2) h_{\mathrm{FS}}(f)$, nonnegativity of both summands, sharp Fubini–Study and Mahler
upper bounds, and scale invariance under $f \mapsto cf$ ($c \in K^\times$). -/
theorem discr_arakelov_height_formula {f : K[X]} (hd : 1 ≤ f.natDegree) (hdiscr : f.discr ≠ 0)
    {c : K} (hc : c ≠ 0) :
    discrFiniteHeight f + discrArchGreen f = ((2 * f.natDegree - 2 : ℕ) : ℝ) * polyFSHeight f ∧
      0 ≤ discrFiniteHeight f ∧ 0 ≤ discrArchGreen f ∧
      discrFiniteHeight f ≤ ((2 * f.natDegree - 2 : ℕ) : ℝ) * polyFSHeight f ∧ discrFiniteHeight f ≤
        ((2 * f.natDegree - 2 : ℕ) : ℝ) * polyMahlerHeight f +
          (f.natDegree : ℝ) * Real.log (f.natDegree : ℝ) ∧
      discrFiniteHeight (C c * f) = discrFiniteHeight f ∧
      discrArchGreen (C c * f) = discrArchGreen f := by
  let m := 2 * f.natDegree - 2
  let M : InfinitePlace K → ℝ := fun w ↦ polyFSMeasure (f.map w.embedding)
  let D := ∏ᶠ v : FinitePlace K, v f.discr
  have hf : f ≠ 0 := by rintro rfl; simp at hd
  have hdK : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hfin_pos : 0 < D :=
    finprod_pos_of_pos (FinitePlace.hasFiniteMulSupport hdiscr) fun v ↦ v.val.pos hdiscr
  have hloc : ∀ w : InfinitePlace K, ‖w.embedding f.discr‖ ≤ M w ^ m ∧
      ‖w.embedding f.discr‖ ≤ (f.natDegree : ℝ) ^ f.natDegree *
        (f.map w.embedding).mahlerMeasure ^ m := fun w ↦ by
    dsimp only [m, M]
    rw [← discr_map_of_natDegree_eq w.embedding (natDegree_map_eq_of_injective w.embedding.injective
      f), ← natDegree_map_eq_of_injective w.embedding.injective f]
    exact norm_discr_bounds_complex (by rw [natDegree_map_eq_of_injective w.embedding.injective]
                                        exact hd)
  have hfin_nn : 0 ≤ discrFiniteHeight f := by
    refine mul_nonneg (inv_nonneg.mpr hdK.le) (Real.log_nonneg ?_)
    rw [one_le_div hfin_pos, polyFiniteNormProd, finprod_pow (hasFiniteMulSupport_gaussNorm hf) m]
    exact finprod_le_finprod_of_nonneg (FinitePlace.hasFiniteMulSupport hdiscr)
      (hasFiniteMulSupport_pow (hasFiniteMulSupport_gaussNorm hf) m)
      (fun v ↦ v.val.nonneg _) fun v ↦ finitePlace_discr_le_gaussNorm v hd
  have harch_nn : 0 ≤ discrArchGreen f := mul_nonneg (inv_nonneg.mpr hdK.le) (sum_nonneg fun w _ ↦
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ((one_le_div
        (norm_pos_iff.mpr ((map_ne_zero_iff _ w.embedding.injective).mpr hdiscr))).mpr
        (hloc w).1)))
  have heq : discrFiniteHeight f + discrArchGreen f = (m : ℝ) * polyFSHeight f := by
    have hpf' : (∏ w : InfinitePlace K, ‖w.embedding f.discr‖ ^ w.mult) * D = 1 := by
      simpa only [InfinitePlace.norm_embedding_eq] using prod_abs_eq_one hdiscr
    have hw_ne : (∏ w : InfinitePlace K, ‖w.embedding f.discr‖ ^ w.mult) ≠ 0 :=
      (prod_pos fun w _ ↦ pow_pos (norm_pos_iff.mpr ((map_ne_zero_iff _
        w.embedding.injective).mpr hdiscr)) _).ne'
    have hprod_eq : polyFSRelHeight f ^ m = (polyFiniteNormProd f ^ m / D) *
        ∏ w : InfinitePlace K, (M w ^ m / ‖w.embedding f.discr‖) ^ w.mult := by
      have hnum : (∏ w : InfinitePlace K, (M w ^ m) ^ w.mult) =
          (∏ w : InfinitePlace K, M w ^ w.mult) ^ m := by
        rw [← prod_pow]; exact prod_congr rfl fun w _ ↦ by rw [← pow_mul, mul_comm, pow_mul]
      simp only [polyFSRelHeight, mul_pow, div_pow, prod_div_distrib, hnum]
      field_simp [hfin_pos.ne', hw_ne]
      linear_combination (polyFiniteNormProd f ^ m * (∏ w : InfinitePlace K, M w ^ w.mult) ^ m) *
        hpf'
    have hq_pos : ∀ w : InfinitePlace K, 0 < M w ^ m / ‖w.embedding f.discr‖ := fun w ↦
      div_pos (pow_pos ((polyFSMeasure_properties _ 0 0 0).2.1.mpr (Polynomial.map_ne_zero hf)) _)
        (norm_pos_iff.mpr ((map_ne_zero_iff _ w.embedding.injective).mpr hdiscr))
    have hlog := congrArg Real.log hprod_eq
    rw [Real.log_pow, Real.log_mul (div_pos (pow_pos (polyFiniteNormProd_pos hf) _) hfin_pos).ne'
        (prod_pos fun w _ ↦ pow_pos (hq_pos w) _).ne',
      Real.log_prod fun w _ ↦ (pow_pos (hq_pos w) _).ne'] at hlog
    simp_rw [Real.log_pow] at hlog
    rw [discrFiniteHeight, discrArchGreen, polyFSHeight, ← mul_add, ← hlog]; ring
  refine ⟨heq, hfin_nn, harch_nn, by linarith, ?_, ?_, ?_⟩
  · have hpf := prod_abs_eq_one hdiscr
    have hprod_M : ∏ w : InfinitePlace K, w f.discr ^ w.mult ≤
        ((f.natDegree : ℝ) ^ f.natDegree) ^ finrank ℚ K *
          (∏ w : InfinitePlace K, (f.map w.embedding).mahlerMeasure ^ w.mult) ^ m := by
      have h1 : ∏ w : InfinitePlace K, w f.discr ^ w.mult ≤
          ∏ w : InfinitePlace K, (((f.natDegree : ℝ) ^ f.natDegree) ^ w.mult *
            ((f.map w.embedding).mahlerMeasure ^ w.mult) ^ m) :=
        finset_prod_le_prod (fun w _ ↦ pow_nonneg (w.val.nonneg _) _) fun w _ ↦ by
          rw [← pow_mul ((f.map w.embedding).mahlerMeasure) w.mult m, mul_comm w.mult, pow_mul,
            ← mul_pow]
          exact pow_le_pow_left₀ (show 0 ≤ w f.discr from w.val.nonneg _) (by
            simpa only [InfinitePlace.norm_embedding_eq] using (hloc w).2) _
      rwa [prod_mul_distrib, prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, prod_pow] at h1
    have hdiv_le : polyFiniteNormProd f ^ m / D ≤
        ((f.natDegree : ℝ) ^ f.natDegree) ^ finrank ℚ K * polyMahlerRelHeight f ^ m := by
      rw [div_le_iff₀ hfin_pos, polyMahlerRelHeight, mul_pow]
      have hle := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod_M hfin_pos.le)
        (pow_nonneg (polyFiniteNormProd_pos hf).le m)
      rw [hpf, mul_one] at hle; exact hle.trans_eq (by ring)
    have hlog := Real.log_le_log (div_pos (pow_pos (polyFiniteNormProd_pos hf) _) hfin_pos) hdiv_le
    have hd_pos : (0 : ℝ) < ((f.natDegree : ℝ) ^ f.natDegree) ^ finrank ℚ K := by
      have : (0 : ℝ) < f.natDegree := Nat.cast_pos.mpr (by omega); positivity
    rw [Real.log_mul hd_pos.ne' (pow_pos (polyMahlerRelHeight_pos hf) _).ne',
      Real.log_pow, Real.log_pow, Real.log_pow] at hlog
    rw [discrFiniteHeight, polyMahlerHeight]
    refine (mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hdK.le)).trans_eq ?_
    field_simp [hdK.ne']; ring
  · have hc_pos : (0 : ℝ) < (∏ᶠ v : FinitePlace K, v c) ^ m :=
      pow_pos (finprod_pos_of_pos (FinitePlace.hasFiniteMulSupport hc) fun v ↦ v.val.pos hc) _
    rw [discrFiniteHeight, discrFiniteHeight, natDegree_C_mul hc, discr_C_mul c hc,
      polyFiniteNormProd_mul (C_ne_zero.mpr hc) hf, polyFiniteNormProd_C, mul_pow,
      finprod_v_pow_mul hc hdiscr, mul_div_mul_left _ _ hc_pos.ne']
  · simp only [discrArchGreen, natDegree_C_mul hc, discr_C_mul c hc]
    congr 1; refine sum_congr rfl fun w _ ↦ ?_
    rw [Polynomial.map_mul, Polynomial.map_C,
      (polyFSMeasure_properties (f.map w.embedding) 0 (w.embedding c) 0).2.2.2.1, mul_pow, map_mul,
      map_pow, norm_mul, norm_pow, mul_div_mul_left _ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr
        ((map_ne_zero_iff _ w.embedding.injective).mpr hc)))]
private lemma rat_finprod_finitePlace_eq_inv_abs {q : ℚ} (hq : q ≠ 0) :
    (∏ᶠ v : FinitePlace ℚ, v q) = |(q : ℝ)|⁻¹ := by
  have hw : (default : InfinitePlace ℚ).IsReal := by
    rw [Subsingleton.elim default Rat.infinitePlace]; exact Rat.isReal_infinitePlace
  have hpf := prod_abs_eq_one hq
  simp only [univ_unique, prod_singleton, InfinitePlace.mult, hw, ↓reduceIte, pow_one,
    ← InfinitePlace.norm_embedding_eq] at hpf
  rw [show (default : InfinitePlace ℚ).embedding q = (q : ℂ) from map_ratCast _ q,
    Complex.norm_ratCast] at hpf; exact eq_inv_of_mul_eq_one_right hpf
private lemma int_map_natDegree (f : ℤ[X]) : (f.map (Int.castRingHom ℚ)).natDegree = f.natDegree :=
  natDegree_map_eq_of_injective (RingHom.injective_int _) f
private lemma rat_polyFiniteNormProd_int_eq_one {f : ℤ[X]}
    (hprim : univ.gcd (fun i : Fin (f.natDegree + 1) ↦ f.coeff i) = 1) :
    polyFiniteNormProd (f.map (Int.castRingHom ℚ)) = 1 := by
  have hdeg := int_map_natDegree f
  refine finprod_eq_one_of_forall_eq_one fun v ↦ ?_
  rw [gaussNorm_eq_iSup_coeff, show (⨆ i : Fin ((f.map (Int.castRingHom ℚ)).natDegree + 1),
        v ((f.map (Int.castRingHom ℚ)).coeff i)) =
      ⨆ i : Fin (f.natDegree + 1), v ((f.coeff i : ℤ) : ℚ) from
    le_antisymm (Real.iSup_le (fun i ↦ by
        simpa [coeff_map] using Finite.le_ciSup_of_le
          (f := fun j : Fin (f.natDegree + 1) ↦ v ((f.coeff j : ℤ) : ℚ)) ⟨i, by omega⟩ le_rfl)
      (Real.iSup_nonneg_of_nonnegHomClass v _))
      (Real.iSup_le (fun i ↦ by
        simpa [coeff_map] using Finite.le_ciSup_of_le
          (f := fun j : Fin ((f.map (Int.castRingHom ℚ)).natDegree + 1) ↦
            v ((f.map (Int.castRingHom ℚ)).coeff j)) ⟨i, by omega⟩ le_rfl)
      (Real.iSup_nonneg_of_nonnegHomClass v _))]
  exact Rat.iSup_finitePlace_apply_eq_one_of_gcd_eq_one v hprim
/-- **Primitive Integer Specialization**: for primitive $f, g \in \mathbb{Z}[X]$ cast to
$\mathbb{Q}[X]$, the global Fubini–Study, Mahler, resultant, and discriminant heights evaluate
explicitly to $\log M_{\mathrm{FS}}(f_{\mathbb{C}})$, $\log M(f_{\mathbb{C}})$,
$\log|\mathrm{Res}(f, g)|$, and $\log|\mathrm{disc}(f)|$. -/
theorem heights_int_primitive_eval {f g : ℤ[X]}
    (hfprim : univ.gcd (fun i : Fin (f.natDegree + 1) ↦ f.coeff i) = 1)
    (hgprim : univ.gcd (fun i : Fin (g.natDegree + 1) ↦ g.coeff i) = 1) :
    let fQ := f.map (Int.castRingHom ℚ); let gQ := g.map (Int.castRingHom ℚ)
    let fC := f.map (Int.castRingHom ℂ)
    polyFSHeight fQ = Real.log (polyFSMeasure fC) ∧
      polyMahlerHeight fQ = Real.log fC.mahlerMeasure ∧
      (f.resultant g ≠ 0 → resultantFiniteHeight fQ gQ = Real.log |(f.resultant g : ℝ)|) ∧
      (f.discr ≠ 0 → discrFiniteHeight fQ = Real.log |(f.discr : ℝ)|) := by
  intro fQ gQ fC
  have hw : (default : InfinitePlace ℚ).IsReal := by
    rw [Subsingleton.elim default Rat.infinitePlace]; exact Rat.isReal_infinitePlace
  have hmapC : fQ.map (default : InfinitePlace ℚ).embedding = fC := by
    rw [Polynomial.map_map]; congr 1; exact RingHom.ext_int _ _
  have hf1 := rat_polyFiniteNormProd_int_eq_one hfprim
  have hg1 := rat_polyFiniteNormProd_int_eq_one hgprim
  refine ⟨by rw [polyFSHeight, polyFSRelHeight, hf1]; simp only [mul_one, finrank_self,
      Nat.cast_one, inv_one, one_mul, univ_unique, prod_singleton, InfinitePlace.mult, hw,
      ↓reduceIte, pow_one, hmapC],
    by rw [polyMahlerHeight, polyMahlerRelHeight, hf1]; simp only [mul_one, finrank_self,
      Nat.cast_one, inv_one, one_mul, univ_unique, prod_singleton, InfinitePlace.mult, hw,
      ↓reduceIte, pow_one, hmapC], fun hres ↦ ?_, fun hdiscr ↦ ?_⟩
  · have hresQ : fQ.resultant gQ = (f.resultant g : ℚ) := by
      simpa only [Int.coe_castRingHom] using resultant_map_of_natDegree_eq (Int.castRingHom ℚ)
        (int_map_natDegree f) (int_map_natDegree g)
    rw [resultantFiniteHeight, hf1, hg1, one_pow, one_pow, mul_one,
      rat_finprod_finitePlace_eq_inv_abs (by rw [hresQ]; exact Int.cast_ne_zero.mpr hres),
      div_inv_eq_mul, one_mul, hresQ, finrank_self, Nat.cast_one, inv_one, one_mul,
      Rat.cast_intCast]
  · have hdiscrQ : fQ.discr = (f.discr : ℚ) := by
      simpa only [Int.coe_castRingHom] using
        discr_map_of_natDegree_eq (Int.castRingHom ℚ) (int_map_natDegree f)
    rw [discrFiniteHeight, hf1, one_pow,
      rat_finprod_finitePlace_eq_inv_abs (by rw [hdiscrQ]; exact Int.cast_ne_zero.mpr hdiscr),
      div_inv_eq_mul, one_mul, hdiscrQ, finrank_self, Nat.cast_one, inv_one, one_mul,
      Rat.cast_intCast]
end GlobalArakelovHeights

/-! ### Section 4: Direct Bridge to Module 1 (`ArithmeticBezoutBound`) -/
section BezoutBridge
variable {K : Type*} [Field K] [NumberField K]
/-- Canonical effective $0$-cycle (hypersurface divisor in $\mathbb{P}^1_K$) associated to a
polynomial $f \in K[X]$, carrying its degree and Fubini–Study height into Module 1's
`ProjectiveCycle 1`. -/
@[expose] noncomputable def polyDivisorCycle (f : K[X]) : ProjectiveCycle 1 :=
  ⟨0, f.natDegree, polyFSHeight f⟩
/-- Compatibility of `polyDivisorCycle` with Module 1's `pointCycle` on linear forms and with
`EffectiveProjectiveCycle.add` on polynomial products. -/
theorem polyDivisorCycle_compat {f g : K[X]} (hf : f ≠ 0) (hg : g ≠ 0) {a b : K} (hb : b ≠ 0) :
    have hab : (![a, b] : Fin 2 → K) ≠ 0 := fun h ↦ hb (by simpa using congrFun h 1)
    polyDivisorCycle (C b * X - C a) = pointCycle (Projectivization.mk K ![a, b] hab) ∧
      (EffectiveProjectiveCycle.single 1 (polyDivisorCycle (f * g))).totalDeg =
        ((EffectiveProjectiveCycle.single 1 (polyDivisorCycle f)).add
          (EffectiveProjectiveCycle.single 1 (polyDivisorCycle g))).totalDeg ∧
      (EffectiveProjectiveCycle.single 1 (polyDivisorCycle (f * g))).totalFSHeight =
        ((EffectiveProjectiveCycle.single 1 (polyDivisorCycle f)).add
          (EffectiveProjectiveCycle.single 1 (polyDivisorCycle g))).totalFSHeight := by
  intro hab
  refine ⟨by change ProjectiveCycle.mk 0 (C b * X - C a).natDegree (polyFSHeight (C b * X - C a)) =
               ProjectiveCycle.mk 0 1 (pointFSHeight (Projectivization.mk K ![a, b] hab))
             rw [natDegree_linear_sub a hb, polyFSHeight_linear_eq_pointFSHeight hab],
    by rw [(EffectiveProjectiveCycle.total_add_smul_nonneg _ _ 0).1]
       change 1 * (f * g).natDegree + 0 = (1 * f.natDegree + 0) + (1 * g.natDegree + 0)
       simp [natDegree_mul hf hg],
    by rw [(EffectiveProjectiveCycle.total_add_smul_nonneg _ _ 0).2.1]
       change ((1 : ℕ) : ℝ) * polyFSHeight (f * g) + 0 =
         (((1 : ℕ) : ℝ) * polyFSHeight f + 0) + (((1 : ℕ) : ℝ) * polyFSHeight g + 0)
       simp [(polyFSHeight_and_mahler_properties hf hg hb).2.2.2.2.2.1]⟩
/-- **Resultant–Bézout Comparison Theorem**: for positive-degree coprime divisors $Y = V(F)$,
$Z = V(G)$ in $\mathbb{P}^1_K$ ($\mathrm{Res}(f, g) \neq 0$), the resultant height satisfies the
exact Arakelov decomposition and strictly sharpens the Bézout bound with $c(1)$. -/
theorem resultant_bezout_comparison {f g : K[X]} (hfdeg : 1 ≤ f.natDegree)
    (hgdeg : 1 ≤ g.natDegree) (hres : f.resultant g ≠ 0) :
    let Y : ProjectiveCycle 1 := polyDivisorCycle f; let Z : ProjectiveCycle 1 := polyDivisorCycle g
    resultantFiniteHeight f g + resultantArchGreen f g =
        (Z.deg : ℝ) * Y.fsHeight + (Y.deg : ℝ) * Z.fsHeight ∧ resultantFiniteHeight f g <
        (Z.deg : ℝ) * Y.fsHeight + (Y.deg : ℝ) * Z.fsHeight +
          bezoutDimConst 1 * ((Y.deg * Z.deg : ℕ) : ℝ) ∧ resultantFiniteHeight f g <
        (Z.deg : ℝ) * polyMahlerHeight f + (Y.deg : ℝ) * polyMahlerHeight g +
          bezoutDimConst 1 * ((Y.deg * Z.deg : ℕ) : ℝ) := by
  intro Y Z; have hmain := resultant_arakelov_height_formula (by rintro rfl; simp at hfdeg)
    (by rintro rfl; simp at hgdeg) hres
  have hdeg_pos : (0 : ℝ) < ((f.natDegree * g.natDegree : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have hlog2_lt : Real.log 2 < bezoutDimConst 1 := by
    have : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [(bezoutDimConst_closed_form_and_values 1).2.2.1]; linarith
  refine ⟨hmain.1,
    by have := mul_pos (bezoutDimConst_pos 1).2 hdeg_pos
       dsimp only [Y, Z, polyDivisorCycle]; linarith [hmain.2.2.2.1],
    by have : ((f.natDegree * g.natDegree : ℕ) : ℝ) * Real.log 2 <
         bezoutDimConst 1 * ((f.natDegree * g.natDegree : ℕ) : ℝ) := by nlinarith
       dsimp only [Y, Z, polyDivisorCycle]; linarith [hmain.2.2.2.2.1]⟩
end BezoutBridge

/-! ### Section 5: Concrete Closed $0$-Binder Ground Realizations & Sharpness Counterexamples -/
section GroundRealizationsAndSharpness
private lemma fsMeasure_X_add_C (a : ℂ) : polyFSMeasure (X + C a) = Real.sqrt (1 + ‖a‖ ^ 2) := by
  simpa [sub_neg_eq_add, add_comm] using (polyFSMeasure_properties 0 0 (-a) 1).2.2.2.2.1
private lemma fsMeasure_X_sub_C (a : ℂ) : polyFSMeasure (X - C a) = Real.sqrt (1 + ‖a‖ ^ 2) := by
  simpa [add_comm] using (polyFSMeasure_properties 0 0 a 1).2.2.2.2.1
private lemma int_prim_of_coeff_natAbs_eq_one {f : ℤ[X]} {k : ℕ} (hk : k ≤ f.natDegree)
    (h1 : (f.coeff k).natAbs = 1) : univ.gcd (fun i : Fin (f.natDegree + 1) ↦ f.coeff i) = 1 := by
  have hna := Int.natAbs_dvd_natAbs.mpr (gcd_dvd
    (mem_univ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (f.natDegree + 1)))
    (f := fun i : Fin (f.natDegree + 1) ↦ f.coeff i))
  rw [h1] at hna; exact (Int.natAbs_eq_iff.mp (Nat.eq_one_of_dvd_one hna)).resolve_right (by
    intro h; have := Int.finsetGcd_nonneg (s := univ)
      (f := fun i : Fin (f.natDegree + 1) ↦ f.coeff i); omega)
private lemma rat_map_resultant_eq (f g : ℤ[X]) :
    (f.map (Int.castRingHom ℚ)).resultant (g.map (Int.castRingHom ℚ)) = (f.resultant g : ℚ) := by
  simpa only [Int.coe_castRingHom] using resultant_map_of_natDegree_eq (Int.castRingHom ℚ)
    (int_map_natDegree f) (int_map_natDegree g)
private lemma rat_map_discr_eq (f : ℤ[X]) : (f.map (Int.castRingHom ℚ)).discr = (f.discr : ℚ) := by
  simpa only [Int.coe_castRingHom] using
    discr_map_of_natDegree_eq (Int.castRingHom ℚ) (int_map_natDegree f)
private lemma int_discr_deg2 (f : ℤ[X]) (hd : f.natDegree = 2) :
    f.discr = f.coeff 1 ^ 2 - 4 * f.coeff 0 * f.coeff 2 := discr_of_degree_eq_two (by
    rw [degree_eq_natDegree (show f ≠ 0 from fun h ↦ by rw [h] at hd; simp at hd), hd]; rfl)
private lemma ne_zero_of_natDegree_pos {R : Type*} [Semiring R] {f : R[X]} (h : 1 ≤ f.natDegree) :
    f ≠ 0 := by rintro rfl; simp at h
private lemma real_log_four : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; ring
private lemma real_log_nine : Real.log 9 = 2 * Real.log 3 := by
  rw [show (9 : ℝ) = 3 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; ring
private lemma rat_arch_res_eq {f g : ℚ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    (hres : f.resultant g ≠ 0) : resultantArchGreen f g = (g.natDegree : ℝ) * polyFSHeight f +
      (f.natDegree : ℝ) * polyFSHeight g - resultantFiniteHeight f g := by
  linarith [(resultant_arakelov_height_formula (ne_zero_of_natDegree_pos hf)
    (ne_zero_of_natDegree_pos hg) hres).1]
private lemma rat_arch_discr_eq {f : ℚ[X]} (hd : 1 ≤ f.natDegree) (hdiscr : f.discr ≠ 0) :
    discrArchGreen f = ((2 * f.natDegree - 2 : ℕ) : ℝ) * polyFSHeight f - discrFiniteHeight f := by
  linarith [(discr_arakelov_height_formula hd hdiscr (one_ne_zero (α := ℚ))).1]
private lemma rat_pm_one_heights : polyFSHeight (X - C 1 : ℚ[X]) = (1 / 2 : ℝ) * Real.log 2 ∧
      polyFSHeight (X + C 1 : ℚ[X]) = (1 / 2 : ℝ) * Real.log 2 ∧
      polyMahlerHeight (X - C 1 : ℚ[X]) = 0 ∧ polyMahlerHeight (X + C 1 : ℚ[X]) = 0 := by
  let pM : ℤ[X] := X - C 1; let pP : ℤ[X] := X + C 1
  have hpM := int_prim_of_coeff_natAbs_eq_one (f := pM) (Nat.zero_le _) (by simp [pM])
  have hpP := int_prim_of_coeff_natAbs_eq_one (f := pP) (Nat.zero_le _) (by simp [pP])
  have hM := heights_int_primitive_eval hpM hpP; have hP := heights_int_primitive_eval hpP hpM
  rw [show pM.map (Int.castRingHom ℚ) = X - C 1 by simp [pM],
    show pM.map (Int.castRingHom ℂ) = X - C 1 by simp [pM]] at hM
  rw [show pP.map (Int.castRingHom ℚ) = X + C 1 by simp [pP],
    show pP.map (Int.castRingHom ℂ) = X + C 1 by simp [pP]] at hP
  refine ⟨by rw [hM.1, fsMeasure_X_sub_C]; norm_num; rw [Real.log_sqrt (by norm_num)]; ring,
    by rw [hP.1, fsMeasure_X_add_C]; norm_num; rw [Real.log_sqrt (by norm_num)]; ring,
    by rw [hM.2.1, mahlerMeasure_X_sub_C]; norm_num,
    by rw [hP.2.1, mahlerMeasure_X_add_C]; norm_num⟩
/-- **Ground Realization 1 (Quadratic–Linear Resultant over $\mathbb{Z}$ / $\mathbb{Q}$)**:
$f = 2X^2 - 3X + 1$, $g = X + 1$ give $\mathrm{Res} = 6$, $\mathrm{disc}(f) = 1$, exact
Fubini–Study/Mahler heights and Green pairings, and strict Bézout bound with $c(1)$. -/
theorem resultant_quadratic_linear_ground :
    let f : ℤ[X] := C 2 * X ^ 2 - C 3 * X + C 1; let g : ℤ[X] := X + C 1
    let fQ := f.map (Int.castRingHom ℚ); let gQ := g.map (Int.castRingHom ℚ)
    (BinaryForm.ofPoly f).homResultant (BinaryForm.ofPoly g) = 6 ∧ f.discr = 1 ∧
      polyFSHeight fQ = (1 / 2 : ℝ) * Real.log 10 ∧ polyFSHeight gQ = (1 / 2 : ℝ) * Real.log 2 ∧
      polyMahlerHeight fQ = Real.log 2 ∧ polyMahlerHeight gQ = 0 ∧
      resultantFiniteHeight fQ gQ = Real.log 6 ∧
      resultantArchGreen fQ gQ = (1 / 2 : ℝ) * Real.log (10 / 9) ∧
      discrFiniteHeight fQ = 0 ∧ discrArchGreen fQ = Real.log 10 ∧ resultantFiniteHeight fQ gQ <
        (gQ.natDegree : ℝ) * polyFSHeight fQ + (fQ.natDegree : ℝ) * polyFSHeight gQ +
          bezoutDimConst 1 * ((fQ.natDegree * gQ.natDegree : ℕ) : ℝ) := by
  intro f g fQ gQ; have hf_fac : f = (C 2 * X - C 1) * (X - C 1) := by dsimp [f]; simp; ring
  have hfdeg : f.natDegree = 2 := by
    rw [hf_fac, natDegree_mul (fun h ↦ by have := congrArg (fun p ↦ p.coeff 0) h; simp at this)
      (X_sub_C_ne_zero 1), natDegree_linear_sub (1 : ℤ) (by decide : (2 : ℤ) ≠ 0),
      natDegree_X_sub_C]
  have hgdeg : g.natDegree = 1 := natDegree_X_add_C 1
  have hfdQ : fQ.natDegree = 2 := (int_map_natDegree f).trans hfdeg
  have hgdQ : gQ.natDegree = 1 := (int_map_natDegree g).trans hgdeg
  have hfprim := int_prim_of_coeff_natAbs_eq_one (f := f) (Nat.zero_le _) (by simp [f])
  have hgprim := int_prim_of_coeff_natAbs_eq_one (f := g) (Nat.zero_le _) (by simp [g])
  have hres : f.resultant g = 6 := by
    change f.resultant g f.natDegree g.natDegree = 6
    rw [resultant_comm, hgdeg, hfdeg, show g = X - C (-1) by simp [g],
      resultant_X_sub_C_left f 2 (-1) hfdeg.le]; simp [f]
  have hdiscr : f.discr = 1 := by
    rw [int_discr_deg2 f hfdeg]; simp [f, coeff_X, coeff_X_pow, coeff_one]
  have hpf := heights_int_primitive_eval hfprim hgprim
  have hfC : f.map (Int.castRingHom ℂ) = (C 2 * X - C 1) * (X - C 1) := by
    change mapRingHom (Int.castRingHom ℂ) f = _; rw [hf_fac]; simp [map_sub, map_mul, map_ofNat]
  have hgQ_eq : gQ = X + C 1 := by simp [gQ, g]
  have hFS_f : polyFSHeight fQ = (1 / 2 : ℝ) * Real.log 10 := by
    rw [hpf.1, hfC, (polyFSMeasure_properties _ _ 0 0).2.2.2.2.2,
      (polyFSMeasure_properties 0 0 1 2).2.2.2.2.1, fsMeasure_X_sub_C 1]
    norm_num; rw [← Real.sqrt_mul (by norm_num), Real.log_sqrt (by norm_num)]; norm_num; ring
  have hFS_g : polyFSHeight gQ = (1 / 2 : ℝ) * Real.log 2 := by
    rw [hgQ_eq]; exact rat_pm_one_heights.2.1
  have hfin_res : resultantFiniteHeight fQ gQ = Real.log 6 := by
    rw [hpf.2.2.1 (by omega), hres]; norm_num
  have hresQ_ne : fQ.resultant gQ ≠ 0 := by rw [rat_map_resultant_eq, hres]; norm_num
  have hfin_discr : discrFiniteHeight fQ = 0 := by rw [hpf.2.2.2 (by omega), hdiscr]; norm_num
  refine ⟨hres, hdiscr, hFS_f, hFS_g,
    by rw [hpf.2.1, hfC, mahlerMeasure_mul, mahlerMeasure_X_sub_C,
        show (C (2 : ℂ) * X - C 1) = C 2 * X + C (-1) by simp [sub_eq_add_neg],
        mahlerMeasure_C_mul_X_add_C]; norm_num,
    by rw [hgQ_eq]; exact rat_pm_one_heights.2.2.2, hfin_res,
    by rw [rat_arch_res_eq (by omega) (by omega) hresQ_ne, hfin_res, hfdQ, hgdQ, hFS_f, hFS_g,
        Real.log_div (by norm_num) (by norm_num), real_log_nine,
        show Real.log 6 = Real.log 2 + Real.log 3 by
          rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]]
       norm_num; ring, hfin_discr,
    by rw [rat_arch_discr_eq (by omega) (by rw [rat_map_discr_eq, hdiscr]; norm_num),
        hfin_discr, hfdQ, hFS_f]; norm_num; ring,
    (resultant_bezout_comparison (by omega : 1 ≤ fQ.natDegree)
      (by omega : 1 ≤ gQ.natDegree) hresQ_ne).2.1⟩
/-- **Ground Realization 2 (Two Irreducible Quadratics over $\mathbb{Z}$ / $\mathbb{Q}$)**:
$f = X^2 + 1$, $g = X^2 - 2$: $\mathrm{Res} = 9$, $\mathrm{disc}(f) = -4$, $\mathrm{disc}(g) = 8$,
and exact Fubini–Study/Mahler heights and Green pairings. -/
theorem resultant_two_quadratics_ground :
    let f : ℤ[X] := X ^ 2 + C 1; let g : ℤ[X] := X ^ 2 - C 2
    let fQ := f.map (Int.castRingHom ℚ); let gQ := g.map (Int.castRingHom ℚ)
    f.resultant g = 9 ∧ f.discr = -4 ∧ g.discr = 8 ∧
      polyFSHeight fQ = Real.log 2 ∧ polyFSHeight gQ = Real.log 3 ∧
      polyMahlerHeight fQ = 0 ∧ polyMahlerHeight gQ = Real.log 2 ∧
      resultantFiniteHeight fQ gQ = Real.log 9 ∧ resultantArchGreen fQ gQ = Real.log 4 ∧
      discrFiniteHeight fQ = Real.log 4 ∧ discrArchGreen fQ = 0 ∧
      discrFiniteHeight gQ = Real.log 8 ∧ discrArchGreen gQ = Real.log (9 / 8) := by
  intro f g fQ gQ; have hfdeg : f.natDegree = 2 := natDegree_X_pow_add_C
  have hgdeg : g.natDegree = 2 := natDegree_X_pow_sub_C (n := 2) (a := (2 : ℤ))
  have hfdQ : fQ.natDegree = 2 := (int_map_natDegree f).trans hfdeg
  have hgdQ : gQ.natDegree = 2 := (int_map_natDegree g).trans hgdeg
  have hfprim := int_prim_of_coeff_natAbs_eq_one (f := f) (Nat.zero_le _) (by simp [f])
  have hgprim := int_prim_of_coeff_natAbs_eq_one (f := g) (by omega : 2 ≤ g.natDegree)
    (by simp [g, coeff_X_pow])
  have hres : f.resultant g = 9 := by
    change f.resultant g f.natDegree g.natDegree = 9
    rw [hfdeg, hgdeg, show g = C (-3 : ℤ) + f * 1 by simp [f, g]; ring,
      resultant_add_mul_right f (C (-3 : ℤ)) 1 2 2 (by simp) hfdeg.le, show (2 : ℕ) = 0 + 2 by rfl,
      resultant_add_right_deg f (C (-3 : ℤ)) 2 0 2 (by simp), resultant_C_zero_right]
    simp [f, coeff_X_pow, coeff_one]
  have hdiscr_f : f.discr = -4 := by rw [int_discr_deg2 f hfdeg]; simp [f, coeff_X_pow, coeff_one]
  have hdiscr_g : g.discr = 8 := by rw [int_discr_deg2 g hgdeg]; simp [g, coeff_X_pow]
  have hpf := heights_int_primitive_eval hfprim hgprim
  have hpg := heights_int_primitive_eval hgprim hfprim
  have hfC : f.map (Int.castRingHom ℂ) = (X - C Complex.I) * (X + C Complex.I) := by
    rw [show (X - C Complex.I) * (X + C Complex.I) = X ^ 2 - C (Complex.I * Complex.I) by
      rw [C_mul]; ring, Complex.I_mul_I]; simp [f]
  have hgC : g.map (Int.castRingHom ℂ) = (X - C (Real.sqrt 2 : ℂ)) * (X + C (Real.sqrt 2 : ℂ)) := by
    rw [show (X - C (Real.sqrt 2 : ℂ)) * (X + C (Real.sqrt 2 : ℂ)) =
      X ^ 2 - C ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) by rw [C_mul]; ring,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    dsimp only [g]; rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    norm_num
  have hFS_f : polyFSHeight fQ = Real.log 2 := by
    rw [hpf.1, hfC, (polyFSMeasure_properties _ _ 0 0).2.2.2.2.2,
      fsMeasure_X_sub_C, fsMeasure_X_add_C, Complex.norm_I]; norm_num
  have hFS_g : polyFSHeight gQ = Real.log 3 := by
    rw [hpg.1, hgC, (polyFSMeasure_properties _ _ 0 0).2.2.2.2.2,
      fsMeasure_X_sub_C, fsMeasure_X_add_C, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num)]; norm_num
  have hfin_res : resultantFiniteHeight fQ gQ = Real.log 9 := by
    rw [hpf.2.2.1 (by omega), hres]; norm_num
  have hfin_df : discrFiniteHeight fQ = Real.log 4 := by
    rw [hpf.2.2.2 (by omega), hdiscr_f]; norm_num
  have hfin_dg : discrFiniteHeight gQ = Real.log 8 := by
    rw [hpg.2.2.2 (by omega), hdiscr_g]; norm_num
  refine ⟨hres, hdiscr_f, hdiscr_g, hFS_f, hFS_g,
    by rw [hpf.2.1, hfC, mahlerMeasure_mul, mahlerMeasure_X_sub_C, mahlerMeasure_X_add_C,
        Complex.norm_I]; norm_num,
    by rw [hpg.2.1, hgC, mahlerMeasure_mul, mahlerMeasure_X_sub_C, mahlerMeasure_X_add_C,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2),
        max_eq_right (Real.le_sqrt_of_sq_le (by norm_num)), Real.mul_self_sqrt (by norm_num)],
    hfin_res,
    by rw [rat_arch_res_eq (by omega) (by omega) (by rw [rat_map_resultant_eq, hres]; norm_num),
        hfin_res, hfdQ, hgdQ, hFS_f, hFS_g, real_log_nine, real_log_four]; norm_num, hfin_df,
    by rw [rat_arch_discr_eq (by omega) (by rw [rat_map_discr_eq, hdiscr_f]; norm_num),
        hfin_df, hfdQ, hFS_f, real_log_four]; norm_num, hfin_dg,
    by rw [rat_arch_discr_eq (by omega) (by rw [rat_map_discr_eq, hdiscr_g]; norm_num),
        hfin_dg, hgdQ, hFS_g, Real.log_div (by norm_num) (by norm_num), real_log_nine]
       norm_num⟩
/-- **Sharpness & Boundary Counterexample Suite**: antipodal resultant sharpness ($X \mp 1$),
discriminant sharpness ($X^2 - 1$), non-integral normalization necessity ($X - \frac{1}{2}$,
$X - \frac{1}{3}$), and coprimality/separability necessity ($\mathrm{Res} = 0$, $\mathrm{disc} =
0$). -/
theorem resultant_sharpness_and_counterexamples :
    let linM : ℚ[X] := X - C 1; let linP : ℚ[X] := X + C 1
    let quadD : ℚ[X] := X ^ 2 - C 1
    let nonIntF : ℚ[X] := X - C (1 / 2 : ℚ); let nonIntG : ℚ[X] := X - C (1 / 3 : ℚ)
    (chordalDist 1 (-1) = 1 ∧
      resultantFiniteHeight linM linP = Real.log 2 ∧ resultantArchGreen linM linP = 0 ∧
      resultantFiniteHeight linM linP =
        (linP.natDegree : ℝ) * polyFSHeight linM + (linM.natDegree : ℝ) * polyFSHeight linP ∧
      resultantFiniteHeight linM linP = (linP.natDegree : ℝ) * polyMahlerHeight linM +
          (linM.natDegree : ℝ) * polyMahlerHeight linP +
          ((linM.natDegree * linP.natDegree : ℕ) : ℝ) * Real.log 2) ∧
    (discrFiniteHeight quadD = Real.log 4 ∧ discrArchGreen quadD = 0 ∧
      discrFiniteHeight quadD = ((2 * quadD.natDegree - 2 : ℕ) : ℝ) * polyFSHeight quadD ∧
      discrFiniteHeight quadD = ((2 * quadD.natDegree - 2 : ℕ) : ℝ) * polyMahlerHeight quadD +
          (quadD.natDegree : ℝ) * Real.log (quadD.natDegree : ℝ)) ∧
    (nonIntF.resultant nonIntG = 1 / 6 ∧ Real.log |(nonIntF.resultant nonIntG : ℝ)| < 0 ∧
      resultantFiniteHeight nonIntF nonIntG = 0) ∧
    (linM.resultant quadD = 0 ∧ ((X - C 1 : ℚ[X]) ^ 2).discr = 0) := by
  intro linM linP quadD nonIntF nonIntG; let linMZ : ℤ[X] := X - C 1
  let linPZ : ℤ[X] := X + C 1; let quadDZ : ℤ[X] := X ^ 2 - C 1
  have hlinM_map : linMZ.map (Int.castRingHom ℚ) = linM := by simp [linMZ, linM]
  have hlinP_map : linPZ.map (Int.castRingHom ℚ) = linP := by simp [linPZ, linP]
  have hquadD_map : quadDZ.map (Int.castRingHom ℚ) = quadD := by simp [quadDZ, quadD]
  have hlinM_deg : linMZ.natDegree = 1 := natDegree_X_sub_C 1
  have hlinP_deg : linPZ.natDegree = 1 := natDegree_X_add_C 1
  have hquadD_deg : quadDZ.natDegree = 2 := natDegree_X_pow_sub_C 1
  have hlinM_p := int_prim_of_coeff_natAbs_eq_one (f := linMZ) (Nat.zero_le _) (by simp [linMZ])
  have hlinP_p := int_prim_of_coeff_natAbs_eq_one (f := linPZ) (Nat.zero_le _) (by simp [linPZ])
  have hquadD_p := int_prim_of_coeff_natAbs_eq_one (f := quadDZ) (Nat.zero_le _) (by simp [quadDZ])
  have hres12 : linMZ.resultant linPZ = 2 := by
    change linMZ.resultant linPZ linMZ.natDegree linPZ.natDegree = 2
    rw [hlinM_deg, hlinP_deg, resultant_X_sub_C_left linPZ 1 1 hlinP_deg.le]; simp [linPZ]
  have hdiscrQ : quadDZ.discr = 4 := by
    rw [int_discr_deg2 quadDZ hquadD_deg]; simp [quadDZ, coeff_X_pow, coeff_one]
  have hpM := heights_int_primitive_eval hlinM_p hlinP_p
  have hpD := heights_int_primitive_eval hquadD_p hlinM_p
  rw [hlinM_map, hlinP_map] at hpM; rw [hquadD_map, hlinM_map] at hpD
  have hpm := rat_pm_one_heights
  have hfin12 : resultantFiniteHeight linM linP = Real.log 2 := by
    rw [hpM.2.2.1 (by omega), hres12]; norm_num
  have hlinM_Qdeg : linM.natDegree = 1 := natDegree_X_sub_C 1
  have hlinP_Qdeg : linP.natDegree = 1 := natDegree_X_add_C 1
  have hquadD_Qdeg : quadD.natDegree = 2 := natDegree_X_pow_sub_C 1
  have hquad_fac : quadD = linM * linP := by simp [quadD, linM, linP]; ring
  have hFS_D : polyFSHeight quadD = Real.log 2 := by
    rw [hquad_fac, (polyFSHeight_and_mahler_properties (X_sub_C_ne_zero (1 : ℚ))
      (X_add_C_ne_zero (1 : ℚ)) one_ne_zero).2.2.2.2.2.1, hpm.1, hpm.2.1]; ring
  have hM_D : polyMahlerHeight quadD = 0 := by
    rw [hquad_fac, (polyFSHeight_and_mahler_properties (X_sub_C_ne_zero (1 : ℚ))
      (X_add_C_ne_zero (1 : ℚ)) one_ne_zero).2.2.2.2.2.2, hpm.2.2.1, hpm.2.2.2]; ring
  have hfinD : discrFiniteHeight quadD = Real.log 4 := by
    rw [hpD.2.2.2 (by omega), hdiscrQ]; norm_num
  have hnonInt_res : nonIntF.resultant nonIntG = 1 / 6 := by
    have hd1 : nonIntF.natDegree = 1 := natDegree_X_sub_C _
    have hd2 : nonIntG.natDegree = 1 := natDegree_X_sub_C _
    change nonIntF.resultant nonIntG nonIntF.natDegree nonIntG.natDegree = 1 / 6
    rw [hd1, hd2, resultant_X_sub_C_left nonIntG 1 (1 / 2 : ℚ) hd2.le]; simp [nonIntG]; norm_num
  refine ⟨⟨(chordalDist_properties 1 (-1)).2.2.2.2.2.mpr (by simp), hfin12,
      by rw [rat_arch_res_eq (by omega) (by omega)
          (by rw [← hlinM_map, ← hlinP_map, rat_map_resultant_eq, hres12]; norm_num),
          hfin12, hlinM_Qdeg, hlinP_Qdeg, hpm.1, hpm.2.1]; norm_num; ring,
      by rw [hfin12, hlinM_Qdeg, hlinP_Qdeg, hpm.1, hpm.2.1]; norm_num; ring,
      by rw [hfin12, hlinM_Qdeg, hlinP_Qdeg, hpm.2.2.1, hpm.2.2.2]; norm_num⟩, ⟨hfinD,
      by rw [rat_arch_discr_eq (by omega)
          (by rw [← hquadD_map, rat_map_discr_eq, hdiscrQ]; norm_num),
          hfinD, hquadD_Qdeg, hFS_D, real_log_four]; norm_num,
      by rw [hfinD, hquadD_Qdeg, hFS_D, real_log_four]; norm_num,
      by rw [hfinD, hquadD_Qdeg, hM_D, real_log_four]; norm_num⟩,
    ⟨hnonInt_res, by rw [hnonInt_res]; norm_num; exact Real.log_neg (by norm_num) (by norm_num),
      by let f2Z : ℤ[X] := C 2 * X - C 1; let g3Z : ℤ[X] := C 3 * X - C 1
         have hf2p := int_prim_of_coeff_natAbs_eq_one (f := f2Z) (Nat.zero_le _) (by simp [f2Z])
         have hg3p := int_prim_of_coeff_natAbs_eq_one (f := g3Z) (Nat.zero_le _) (by simp [g3Z])
         have hf2Q : f2Z.map (Int.castRingHom ℚ) = C 2 * nonIntF := by
           dsimp only [f2Z, nonIntF]; rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
             Polynomial.map_C, Polynomial.map_X, mul_sub, ← C_mul]; norm_num
         have hg3Q : g3Z.map (Int.castRingHom ℚ) = C 3 * nonIntG := by
           dsimp only [g3Z, nonIntG]; rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
             Polynomial.map_C, Polynomial.map_X, mul_sub, ← C_mul]; norm_num
         have hres23 : f2Z.resultant g3Z = 1 := by
           exact_mod_cast (show (f2Z.resultant g3Z : ℚ) = 1 by
             rw [← rat_map_resultant_eq, hf2Q, hg3Q, natDegree_C_mul (by norm_num : (2 : ℚ) ≠ 0),
               natDegree_C_mul (by norm_num : (3 : ℚ) ≠ 0), resultant_C_mul_left,
               resultant_C_mul_right, show nonIntF.resultant nonIntG nonIntF.natDegree
                 nonIntG.natDegree = 1 / 6 from hnonInt_res, natDegree_X_sub_C, natDegree_X_sub_C]
             norm_num)
         have hsc := (resultantHeight_scale_symm_bilinear (X_sub_C_ne_zero (1 / 2 : ℚ))
           (X_sub_C_ne_zero (1 / 2 : ℚ)) (X_sub_C_ne_zero (1 / 3 : ℚ))
           (by rw [hnonInt_res]; norm_num) (by rw [hnonInt_res]; norm_num)
           (by norm_num : (2 : ℚ) ≠ 0) (by norm_num : (3 : ℚ) ≠ 0)).1
         rw [← hsc, ← hf2Q, ← hg3Q, (heights_int_primitive_eval hf2p hg3p).2.2.1 (by omega), hres23]
         norm_num⟩,
    ⟨by change linM.resultant quadD linM.natDegree quadD.natDegree = 0
        rw [hlinM_Qdeg, hquadD_Qdeg, resultant_X_sub_C_left quadD 2 (1 : ℚ) hquadD_Qdeg.le]
        simp [quadD],
      by rw [show ((X - C 1 : ℚ[X]) ^ 2) = X ^ 2 - 2 * X + 1 by simp only [map_one]; ring]
         have hd2 : (X ^ 2 - 2 * X + 1 : ℚ[X]).degree = 2 := by
           rw [show (X ^ 2 - 2 * X + 1 : ℚ[X]) = (X - C 1) ^ 2 by simp only [map_one]; ring,
             degree_pow, degree_X_sub_C]; rfl
         rw [discr_of_degree_eq_two hd2]; simp [coeff_X, coeff_X_pow, coeff_one]; norm_num⟩⟩
end GroundRealizationsAndSharpness

end PaperLib.AlgebraicGeometry.Arithmetic.Arakelov
