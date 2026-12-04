module

public import PaperLib.Geometry.RealAlgebraic.AdditiveCoordPDE

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import TauCeti.Algebra.MvPolynomial.Equiv
import TauCeti.Algebra.MvPolynomial.Sum
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Additive Coordinate PDE Necessity and Slicing to Four Variables

This module establishes the necessity of the fourth-order/second-order coordinate ratio PDE
`PaperLib.RealAlgebraic.additiveRatioPDE` for local real-analytic additive coordinate
representations of hypersurfaces in $\mathbb{R}^4$, together with a Bézout-type polynomial slicing
lemma reducing $s$-variable hypersurfaces ($s \ge 4$) not annihilated by
`PaperLib.RealAlgebraic.additiveRatioPDE` to four-variable slices whose irreducible factors all
fail to admit local real-analytic additive coordinate representations.

All theorems use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.RealAlgebraic.dvd_additiveRatioPDE_of_hasAnalyticAdditiveCoordRep_four`: an
  irreducible four-variable real polynomial with all first partial derivatives nonzero whose zero
  locus admits a local real-analytic additive coordinate representation divides
  `additiveRatioPDE 0 1 2 3 g`.
- `PaperLib.RealAlgebraic.not_hasAnalyticAdditiveCoordRep_four_of_not_dvd_additiveRatioPDE`:
  permutation form refuting `HasAnalyticAdditiveCoordRep 4 {x | eval x g = 0}` whenever
  `¬ (g ∣ additiveRatioPDE i₀ i₁ i₂ i₃ g)` for four distinct indices.
- `PaperLib.RealAlgebraic.exists_badSlice_poly_of_not_dvd_additiveRatioPDE`: for an irreducible
  $s$-variable polynomial $F$ with all first partial derivatives nonzero and
  `¬ (F ∣ additiveRatioPDE i₀ i₁ i₂ i₃ F)`, there exists a nonzero polynomial
  $h \in \mathbb{R}[Y_0, \dots, Y_{m-1}]$ ($m = s - 4$) such that every slice $a$ with $h(a) \ne 0$
  gives a nonzero four-variable specialization $G_a$ all of whose irreducible divisors have nonzero
  first partial derivatives and fail `HasAnalyticAdditiveCoordRep`.
- `PaperLib.RealAlgebraic.not_hasAnalyticAdditiveCoordRep_bilinear_four`: concrete sharpness
  witness showing that $\{X_0 X_1 + X_2 X_3 - 1 = 0\} \subseteq \mathbb{R}^4$ admits no local
  real-analytic additive coordinate representation.

## References

* O. E. Raz, M. Sharir, and F. de Zeeuw, *The Elekes–Szabó Theorem in Four Dimensions*,
  Israel Journal of Mathematics **227**(2) (2018), 663–690.
-/

public section

open Filter Function MvPolynomial Set Topology
open PaperLib.Geometry.RealAlgebraic

namespace PaperLib.RealAlgebraic

section Helpers

/-- Clearing denominators in a Bézout relation over `FractionRing (MvPolynomial σ ℝ)` for a
primitive irreducible polynomial `f` not dividing `g`. -/
private lemma exists_bezout_C_of_isPrimitive_not_dvd {σ : Type*}
    {f g : Polynomial (MvPolynomial σ ℝ)} (hf_irr : Irreducible f)
    (hf_prim : f.IsPrimitive) (hndvd : ¬ (f ∣ g)) :
    ∃ (A B : Polynomial (MvPolynomial σ ℝ)) (H : MvPolynomial σ ℝ),
      H ≠ 0 ∧ A * f + B * g = Polynomial.C H := by
  let R := MvPolynomial σ ℝ
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  have hf_map_irr : Irreducible (f.map ι) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := K) hf_prim).mp
      hf_irr
  have hndvd_K : ¬ (f.map ι ∣ g.map ι) := by
    rwa [← Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map K hf_prim]
  obtain ⟨A_K, B_K, hAB⟩ := hf_map_irr.coprime_iff_not_dvd.mpr hndvd_K
  obtain ⟨b₁, hb₁, hA⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) A_K
  obtain ⟨b₂, hb₂, hB⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) B_K
  let A₀ := IsLocalization.integerNormalization (nonZeroDivisors R) A_K
  let B₀ := IsLocalization.integerNormalization (nonZeroDivisors R) B_K
  refine ⟨Polynomial.C b₂ * A₀, Polynomial.C b₁ * B₀, b₁ * b₂, ?_, ?_⟩
  · exact mul_ne_zero (nonZeroDivisors.ne_zero hb₁) (nonZeroDivisors.ne_zero hb₂)
  · apply Polynomial.map_injective ι (IsFractionRing.injective R K)
    have hsmul₁ : b₁ • A_K = Polynomial.C (ι b₁) * A_K := by
      rw [Algebra.smul_def, Polynomial.algebraMap_apply]
    have hsmul₂ : b₂ • B_K = Polynomial.C (ι b₂) * B_K := by
      rw [Algebra.smul_def, Polynomial.algebraMap_apply]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
    rw [hA, hB, hsmul₁, hsmul₂, map_mul]
    calc
      (Polynomial.C (ι b₂) * (Polynomial.C (ι b₁) * A_K)) * f.map ι +
          (Polynomial.C (ι b₁) * (Polynomial.C (ι b₂) * B_K)) * g.map ι
        = Polynomial.C (ι b₁ * ι b₂) * (A_K * f.map ι + B_K * g.map ι) := by
          rw [map_mul]; ring
      _ = Polynomial.C (ι b₁ * ι b₂) := by rw [hAB, mul_one]

/-- Choosing a nonzero coefficient in `MvPolynomial (Fin m) ℝ` of a nonzero polynomial in
`MvPolynomial (τ ⊕ Fin m) ℝ` guarantees nonzero specialization outside its vanishing locus. -/
private lemma exists_nonzero_coeff_sumAlgEquiv {τ : Type*} {m : ℕ}
    {H : MvPolynomial (τ ⊕ Fin m) ℝ} (hH : H ≠ 0) :
    ∃ h : MvPolynomial (Fin m) ℝ, h ≠ 0 ∧
      ∀ a : Fin m → ℝ, MvPolynomial.eval a h ≠ 0 →
        MvPolynomial.aeval (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ a)) H ≠ 0 := by
  let H' : MvPolynomial τ (MvPolynomial (Fin m) ℝ) := MvPolynomial.sumAlgEquiv ℝ τ (Fin m) H
  have hH' : H' ≠ 0 := fun h0 ↦ hH ((MvPolynomial.sumAlgEquiv ℝ τ (Fin m)).map_eq_zero_iff.mp h0)
  have hex : ∃ μ : τ →₀ ℕ, H'.coeff μ ≠ 0 := by
    by_contra hnone; push Not at hnone
    exact hH' (MvPolynomial.ext _ _ fun μ ↦ by simp [hnone μ])
  obtain ⟨μ, hμ⟩ := hex
  refine ⟨H'.coeff μ, hμ, fun a ha hzero ↦ ?_⟩
  have hcomp :
      (MvPolynomial.aeval (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ a)) :
        MvPolynomial (τ ⊕ Fin m) ℝ →ₐ[ℝ] MvPolynomial τ ℝ) =
      (MvPolynomial.mapAlgHom (MvPolynomial.aeval a)).comp
        (MvPolynomial.sumAlgEquiv ℝ τ (Fin m)).toAlgHom := by
    apply MvPolynomial.algHom_ext
    rintro (t | k) <;> simp
  have hcoeff :
      (MvPolynomial.aeval (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ a)) H).coeff μ =
        MvPolynomial.eval a (H'.coeff μ) := by
    rw [AlgHom.congr_fun hcomp H, AlgHom.comp_apply, MvPolynomial.mapAlgHom_apply,
      MvPolynomial.coeff_map, MvPolynomial.coe_aeval_eq_eval]
    rfl
  rw [hzero] at hcoeff
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoeff
  exact ha hcoeff.symm

/-- Variable equivalence splitting `Fin (n + 1) ⊕ Fin m` along coordinate `Sum.inl p`. -/
private def splitSumOptionEquiv (m n : ℕ) (p : Fin (n + 1)) :
    (Fin (n + 1) ⊕ Fin m) ≃ Option (Fin n ⊕ Fin m) where
  toFun
    | Sum.inl i => (_root_.finSuccEquiv' p i).map Sum.inl
    | Sum.inr k => some (Sum.inr k)
  invFun
    | none => Sum.inl p
    | some (Sum.inl j) => Sum.inl (p.succAbove j)
    | some (Sum.inr k) => Sum.inr k
  left_inv := by
    rintro (i | k)
    · obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove p i <;> simp
    · rfl
  right_inv := by
    rintro (_ | (j | k)) <;> simp

@[simp]
private lemma splitSumOptionEquiv_inl_self (m n : ℕ) (p : Fin (n + 1)) :
    splitSumOptionEquiv m n p (Sum.inl p) = none := by
  simp [splitSumOptionEquiv]

@[simp]
private lemma splitSumOptionEquiv_inl_succAbove (m n : ℕ) (p : Fin (n + 1)) (j : Fin n) :
    splitSumOptionEquiv m n p (Sum.inl (p.succAbove j)) = some (Sum.inl j) := by
  simp [splitSumOptionEquiv]

@[simp]
private lemma splitSumOptionEquiv_inr (m n : ℕ) (p : Fin (n + 1)) (k : Fin m) :
    splitSumOptionEquiv m n p (Sum.inr k) = some (Sum.inr k) :=
  rfl

/-- Algebra equivalence viewing `MvPolynomial (Fin (n + 1) ⊕ Fin m) ℝ` as univariate polynomials
in `X (Sum.inl p)` over `MvPolynomial (Fin n ⊕ Fin m) ℝ`. -/
private noncomputable def polySplitAlgEquiv (m n : ℕ) (p : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1) ⊕ Fin m) ℝ ≃ₐ[ℝ]
      Polynomial (MvPolynomial (Fin n ⊕ Fin m) ℝ) :=
  (MvPolynomial.renameEquiv ℝ (splitSumOptionEquiv m n p)).trans
    (MvPolynomial.optionEquivLeft ℝ (Fin n ⊕ Fin m))

@[simp]
private lemma polySplitAlgEquiv_X_inl_self (m n : ℕ) (p : Fin (n + 1)) :
    polySplitAlgEquiv m n p (X (Sum.inl p)) = Polynomial.X := by
  simp [polySplitAlgEquiv, MvPolynomial.optionEquivLeft_X_none]

@[simp]
private lemma polySplitAlgEquiv_X_inl_succAbove (m n : ℕ) (p : Fin (n + 1)) (j : Fin n) :
    polySplitAlgEquiv m n p (X (Sum.inl (p.succAbove j))) = Polynomial.C (X (Sum.inl j)) := by
  simp [polySplitAlgEquiv, MvPolynomial.optionEquivLeft_X_some]

@[simp]
private lemma polySplitAlgEquiv_X_inr (m n : ℕ) (p : Fin (n + 1)) (k : Fin m) :
    polySplitAlgEquiv m n p (X (Sum.inr k)) = Polynomial.C (X (Sum.inr k)) := by
  simp [polySplitAlgEquiv, MvPolynomial.optionEquivLeft_X_some]

@[simp]
private lemma polySplitAlgEquiv_C (m n : ℕ) (p : Fin (n + 1)) (r : ℝ) :
    polySplitAlgEquiv m n p (C r) = Polynomial.C (C r) := by
  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, Polynomial.algebraMap_apply,
    MvPolynomial.algebraMap_eq]

private lemma polySplitAlgEquiv_pderiv (m n : ℕ) (p : Fin (n + 1))
    (G : MvPolynomial (Fin (n + 1) ⊕ Fin m) ℝ) :
    polySplitAlgEquiv m n p (MvPolynomial.pderiv (Sum.inl p) G) =
      (polySplitAlgEquiv m n p G).derivative := by
  induction G using MvPolynomial.induction_on with
  | C r => rw [MvPolynomial.pderiv_C, map_zero, polySplitAlgEquiv_C, Polynomial.derivative_C]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f idx hf =>
    cases idx with
    | inl i =>
      obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove p i
      · simp [Derivation.leibniz, hf, Polynomial.derivative_mul, mul_comm]
      · have hne : p.succAbove j ≠ p := Fin.succAbove_ne p j
        simp [Derivation.leibniz, hf, Polynomial.derivative_mul, hne, mul_comm]
    | inr k =>
      simp [Derivation.leibniz, hf, Polynomial.derivative_mul, mul_comm]

private lemma finSuccEquiv'_aeval_sumElim (m n : ℕ) (p : Fin (n + 1)) (a : Fin m → ℝ)
    (G : MvPolynomial (Fin (n + 1) ⊕ Fin m) ℝ) :
    MvPolynomial.finSuccEquiv' ℝ p
        (MvPolynomial.aeval (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ a)) G) =
      (polySplitAlgEquiv m n p G).map
        (MvPolynomial.aeval (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ a))).toRingHom := by
  induction G using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.finSuccEquiv'_C,
      polySplitAlgEquiv_C, Polynomial.map_C]
    change Polynomial.C (C r) =
      Polynomial.C (MvPolynomial.aeval (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ a)) (C r))
    rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  | add f g hf hg => simp only [map_add, Polynomial.map_add, hf, hg]
  | mul_X f idx hf =>
    simp only [map_mul, Polynomial.map_mul, hf]
    congr 1
    cases idx with
    | inl i =>
      obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove p i <;> simp
    | inr k => simp

end Helpers

section FourVariablePDE

private lemma deriv_ne_zero_helper_mapsTo {U V : Set ℝ} {π ψ : ℝ → ℝ}
    (hbij : Set.BijOn π U V) (hinv : Set.InvOn ψ π U V) :
    Set.MapsTo ψ V U := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ := hbij.surjOn hv
  rwa [hinv.1 hu]

/-- **Necessity of the ratio PDE in four variables.** If $g \in \mathbb{R}[X_0, X_1, X_2, X_3]$
is irreducible with $\partial_r g \ne 0$ for all $r$ and $\{g = 0\} \subseteq \mathbb{R}^4$
admits a local real-analytic additive coordinate representation, then
$g \mid \mathrm{additiveRatioPDE}(0, 1, 2, 3, g)$. -/
theorem dvd_additiveRatioPDE_of_hasAnalyticAdditiveCoordRep_four
    {g : MvPolynomial (Fin 4) ℝ} (hg : Irreducible g)
    (hderiv : ∀ r : Fin 4, MvPolynomial.pderiv r g ≠ 0)
    (hrep : HasAnalyticAdditiveCoordRep 4 {x : Fin 4 → ℝ | MvPolynomial.eval x g = 0}) :
    g ∣ additiveRatioPDE (0 : Fin 4) 1 2 3 g := by
  rcases hrep with ⟨U, V, hU, hV, h0, π, ψ, hπ, hψ, hbij, hinv, hiff⟩
  have hmaps : ∀ i : Fin 4, Set.MapsTo (ψ i) V (U i) :=
    fun i ↦ deriv_ne_zero_helper_mapsTo (hbij i) (hinv i)
  let y : Fin 4 → ℝ := fun i ↦ ψ i 0
  have hyU : ∀ i : Fin 4, y i ∈ U i := fun i ↦ hmaps i h0
  have hπy : ∀ i : Fin 4, π i (y i) = 0 := fun i ↦ (hinv i).2 h0
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hV 0 h0
  have hδi : ∀ i : Fin 4, ∃ δ > 0, Metric.ball (y i) δ ⊆ U i ∩ {t | |π i t| < r / 3} := by
    intro i
    have hnhds_ball : {t | |π i t| < r / 3} ∈ 𝓝 (y i) := by
      have hcont : ContinuousAt (fun t ↦ |π i t|) (y i) :=
        continuous_abs.continuousAt.comp (hπ i (y i) (hyU i)).continuousAt
      have hmem : Set.Iio (r / 3) ∈ 𝓝 |π i (y i)| := by
        rw [hπy i, abs_zero]
        exact Iio_mem_nhds (div_pos hr_pos (by norm_num))
      exact hcont.preimage_mem_nhds hmem
    exact Metric.mem_nhds_iff.mp (Filter.inter_mem ((hU i).mem_nhds (hyU i)) hnhds_ball)
  choose δi hδi_pos hδi_sub using hδi
  let δ : ℝ := min (δi 0) (min (δi 1) (min (δi 2) (δi 3)))
  have hδ_pos : 0 < δ :=
    lt_min (hδi_pos 0) (lt_min (hδi_pos 1) (lt_min (hδi_pos 2) (hδi_pos 3)))
  have hδ_le : ∀ i : Fin 4, δ ≤ δi i := fun i ↦ by
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let I : Fin 4 → Set ℝ := fun i ↦ Set.Ioo (y i - δ) (y i + δ)
  have hI_sub : ∀ i : Fin 4, ∀ t ∈ I i, t ∈ U i ∧ |π i t| < r / 3 := by
    intro i t ht
    refine hδi_sub i ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [ht.2, hδ_le i], by linarith [ht.1, hδ_le i]⟩
  let Ω : Set (Fin 3 → ℝ) := Set.pi Set.univ fun k : Fin 3 ↦ I k.castSucc
  have hΩ_open : IsOpen Ω := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hΩ_ne : Ω.Nonempty := ⟨fun k ↦ y k.castSucc, fun k _ ↦ ⟨by linarith, by linarith⟩⟩
  let v₀ : (Fin 3 → ℝ) → ℝ := fun u ↦ -(π 0 (u 0) + π 1 (u 1) + π 2 (u 2))
  have hv₀_mem : ∀ u ∈ Ω, v₀ u ∈ V := by
    intro u hu
    have h0' : |π 0 (u 0)| < r / 3 := (hI_sub 0 (u 0) (hu 0 (Set.mem_univ 0))).2
    have h1' : |π 1 (u 1)| < r / 3 := (hI_sub 1 (u 1) (hu 1 (Set.mem_univ 1))).2
    have h2' : |π 2 (u 2)| < r / 3 := (hI_sub 2 (u 2) (hu 2 (Set.mem_univ 2))).2
    apply hr_ball
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    dsimp only [v₀]
    rw [abs_neg]
    calc |π 0 (u 0) + π 1 (u 1) + π 2 (u 2)|
        ≤ |π 0 (u 0) + π 1 (u 1)| + |π 2 (u 2)| := abs_add_le _ _
      _ ≤ (|π 0 (u 0)| + |π 1 (u 1)|) + |π 2 (u 2)| := by gcongr; exact abs_add_le _ _
      _ < r := by linarith
  let η : (Fin 3 → ℝ) → ℝ := fun u ↦ ψ 3 (v₀ u)
  let Φ : (Fin 3 → ℝ) → Fin 4 → ℝ :=
    fun u ↦ Fin.insertNth (α := fun _ ↦ ℝ) (3 : Fin 4) (η u) u
  have hΦ_last (w : Fin 3 → ℝ) (z : ℝ) :
      Fin.insertNth (α := fun _ ↦ ℝ) (3 : Fin 4) z w 3 = z :=
    Fin.insertNth_apply_same (α := fun _ ↦ ℝ) 3 z w
  have hΦ_cast (w : Fin 3 → ℝ) (z : ℝ) (k : Fin 3) :
      Fin.insertNth (α := fun _ ↦ ℝ) (3 : Fin 4) z w k.castSucc = w k := by
    rw [← Fin.succAbove_last_apply (n := 3) k, show (Fin.last 3 : Fin 4) = 3 from rfl,
      Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ)]
  have hΦ_eval_g : ∀ u ∈ Ω, MvPolynomial.eval (Φ u) g = 0 := by
    intro u hu
    have hΦU : ∀ i : Fin 4, Φ u i ∈ U i := fun i ↦
      Fin.lastCases
        (by simpa [Φ, show (Fin.last 3 : Fin 4) = 3 from rfl, hΦ_last] using hmaps 3 (hv₀_mem u hu))
        (fun k ↦ by simpa [Φ, hΦ_cast] using (hI_sub k.castSucc (u k) (hu k (Set.mem_univ k))).1)
        i
    refine (hiff (Φ u) hΦU).mp ?_
    rw [Fin.sum_univ_four]
    change π 0 (Φ u 0) + π 1 (Φ u 1) + π 2 (Φ u 2) + π 3 (Φ u 3) = 0
    have h0' : Φ u 0 = u 0 := hΦ_cast u (η u) 0
    have h1' : Φ u 1 = u 1 := hΦ_cast u (η u) 1
    have h2' : Φ u 2 = u 2 := hΦ_cast u (η u) 2
    have h3' : Φ u 3 = η u := hΦ_last u (η u)
    rw [h0', h1', h2', h3', (hinv 3).2 (hv₀_mem u hu)]
    dsimp only [v₀]
    ring
  let dψ : (Fin 3 → ℝ) → ℝ := fun u ↦ deriv (ψ 3) (v₀ u)
  let dπ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun u k ↦ deriv (π k.castSucc) (u k)
  have hchain : ∀ (P : MvPolynomial (Fin 4) ℝ) (u : Fin 3 → ℝ), u ∈ Ω → ∀ k : Fin 3,
      HasDerivAt (fun t ↦ MvPolynomial.eval (Φ (Function.update u k t)) P)
        (MvPolynomial.eval (Φ u) (MvPolynomial.pderiv k.castSucc P) +
          MvPolynomial.eval (Φ u) (MvPolynomial.pderiv 3 P) * (-(dψ u * dπ u k)))
        (u k) := by
    intro P u hu k
    have hv₀_eq (t : ℝ) :
        v₀ (Function.update u k t) =
          -(π k.castSucc t + ∑ j ∈ Finset.univ.erase k, π j.castSucc (u j)) := by
      have hsum3 (w : Fin 3 → ℝ) :
          π 0 (w 0) + π 1 (w 1) + π 2 (w 2) = ∑ j : Fin 3, π j.castSucc (w j) := by
        rw [Fin.sum_univ_three]; rfl
      dsimp only [v₀]
      rw [hsum3, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
      congr 2
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hπ_at : HasDerivAt (π k.castSucc) (dπ u k) (u k) :=
      ((hπ k.castSucc (u k)
        (hI_sub k.castSucc (u k) (hu k (Set.mem_univ k))).1).differentiableAt).hasDerivAt
    have hv₀_deriv : HasDerivAt (fun t ↦ v₀ (Function.update u k t)) (-dπ u k) (u k) :=
      (hπ_at.add_const _).neg.congr_of_eventuallyEq (Filter.Eventually.of_forall hv₀_eq)
    have hψ_at : HasDerivAt (ψ 3) (dψ u) (v₀ u) :=
      ((hψ 3 (v₀ u) (hv₀_mem u hu)).differentiableAt).hasDerivAt
    have hη_deriv :
        HasDerivAt (fun t ↦ η (Function.update u k t)) (-(dψ u * dπ u k)) (u k) :=
      (hψ_at.comp_of_eq (u k) hv₀_deriv (by simp)).congr_deriv (by ring)
    let w : Fin 4 → ℝ := Pi.single k.castSucc 1 + Pi.single 3 (-(dψ u * dπ u k))
    have hΦ_deriv : HasDerivAt (fun t ↦ Φ (Function.update u k t)) w (u k) := by
      rw [hasDerivAt_pi]
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · have hkne : (k.castSucc : Fin 4) ≠ 3 := Fin.castSucc_ne_last k
        have hw3 : w (Fin.last 3) = -(dψ u * dπ u k) := by
          simp [w, show (Fin.last 3 : Fin 4) = 3 from rfl, hkne.symm]
        rw [hw3]
        exact hη_deriv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
          simp [Φ, show (Fin.last 3 : Fin 4) = 3 from rfl])
      · have hfun : (fun t ↦ Φ (Function.update u k t) j.castSucc) =
            fun t ↦ Function.update u k t j := funext fun t ↦ hΦ_cast _ _ j
        rw [hfun]
        have hjne3 : j.castSucc ≠ (3 : Fin 4) := Fin.castSucc_ne_last j
        by_cases hjk : j = k
        · subst hjk
          rw [show w j.castSucc = 1 by simp [w, hjne3]]
          exact (hasDerivAt_id (u j)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun t ↦ Function.update_self j t u)
        · have hjne : j.castSucc ≠ k.castSucc := fun h ↦ hjk (Fin.castSucc_injective 3 h)
          rw [show w j.castSucc = 0 by simp [w, hjne, hjne3]]
          exact (hasDerivAt_const (u k) (u j)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun t ↦ Function.update_of_ne hjk t u)
    have hfderiv := MvPolynomial.hasFDerivAt_eval P (Φ u)
    rw [← Function.update_eq_self k u] at hfderiv
    have hcomp := hfderiv.comp_hasDerivAt (u k) hΦ_deriv
    rw [Function.update_eq_self] at hcomp
    refine hcomp.congr_deriv ?_
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, w,
      Pi.add_apply, Pi.single_apply, mul_add]
    rw [Finset.sum_add_distrib, Finset.sum_eq_single k.castSucc, Finset.sum_eq_single (3 : Fin 4)]
    · simp
    · intro j _ hj3; simp [hj3]
    · intro h3; exact absurd (Finset.mem_univ (3 : Fin 4)) h3
    · intro j _ hjk; simp [hjk]
    · intro hk; exact absurd (Finset.mem_univ k.castSucc) hk
  have hfirst : ∀ u ∈ Ω, ∀ k : Fin 3,
      MvPolynomial.eval (Φ u) (MvPolynomial.pderiv k.castSucc g) =
        MvPolynomial.eval (Φ u) (MvPolynomial.pderiv 3 g) * dψ u * dπ u k := by
    intro u hu k
    have hd := hchain g u hu k
    have hev : (fun t ↦ MvPolynomial.eval (Φ (Function.update u k t)) g) =ᶠ[𝓝 (u k)] 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds (hu k (Set.mem_univ k))] with t ht
      apply hΦ_eval_g
      intro j _
      by_cases hjk : j = k
      · subst hjk; rw [Function.update_self]; exact ht
      · rw [Function.update_of_ne hjk]; exact hu j (Set.mem_univ j)
    have heq := hd.unique ((hasDerivAt_const (u k) (0 : ℝ)).congr_of_eventuallyEq hev)
    linarith
  have hratio : ∀ u ∈ Ω,
      dπ u 1 * MvPolynomial.eval (Φ u) (MvPolynomial.pderiv 0 g) -
        dπ u 0 * MvPolynomial.eval (Φ u) (MvPolynomial.pderiv 1 g) = 0 := by
    intro u hu
    have h0' := hfirst u hu 0
    have h1' := hfirst u hu 1
    rw [show (0 : Fin 3).castSucc = 0 from rfl] at h0'
    rw [show (1 : Fin 3).castSucc = 1 from rfl] at h1'
    rw [h0', h1']
    ring
  have hpde_zero : ∀ u ∈ Ω, MvPolynomial.eval (Φ u) (additiveRatioPDE (0 : Fin 4) 1 2 3 g) = 0 := by
    intro u hu
    have hd0 := hchain (MvPolynomial.pderiv 0 g) u hu 2
    have hd1 := hchain (MvPolynomial.pderiv 1 g) u hu 2
    have hlin := (hd0.const_mul (dπ u 1)).sub (hd1.const_mul (dπ u 0))
    have hev : (fun t ↦ dπ u 1 * MvPolynomial.eval (Φ (Function.update u 2 t))
        (MvPolynomial.pderiv 0 g) - dπ u 0 * MvPolynomial.eval (Φ (Function.update u 2 t))
        (MvPolynomial.pderiv 1 g)) =ᶠ[𝓝 (u 2)] 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds (hu 2 (Set.mem_univ 2))] with t ht
      have hu' : Function.update u 2 t ∈ Ω := by
        intro j _
        by_cases hj2 : j = 2
        · subst hj2; rw [Function.update_self]; exact ht
        · rw [Function.update_of_ne hj2]; exact hu j (Set.mem_univ j)
      have h0eq : dπ (Function.update u 2 t) 0 = dπ u 0 := by simp [dπ, Function.update_of_ne]
      have h1eq : dπ (Function.update u 2 t) 1 = dπ u 1 := by simp [dπ, Function.update_of_ne]
      have hr := hratio (Function.update u 2 t) hu'
      rwa [h0eq, h1eq] at hr
    have hder_eq := hlin.unique ((hasDerivAt_const (u 2) (0 : ℝ)).congr_of_eventuallyEq hev)
    have hg0 := hfirst u hu 0
    have hg1 := hfirst u hu 1
    have hg2 := hfirst u hu 2
    rw [show (0 : Fin 3).castSucc = 0 from rfl] at hg0
    rw [show (1 : Fin 3).castSucc = 1 from rfl] at hg1
    rw [show (2 : Fin 3).castSucc = 2 from rfl] at hg2 hder_eq
    let g₃ := MvPolynomial.eval (Φ u) (MvPolynomial.pderiv 3 g)
    let g₀₂ := MvPolynomial.eval (Φ u) (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 0 g))
    let g₀₃ := MvPolynomial.eval (Φ u) (MvPolynomial.pderiv 3 (MvPolynomial.pderiv 0 g))
    let g₁₂ := MvPolynomial.eval (Φ u) (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 1 g))
    let g₁₃ := MvPolynomial.eval (Φ u) (MvPolynomial.pderiv 3 (MvPolynomial.pderiv 1 g))
    rw [additiveRatioPDE_def]
    simp only [map_sub, map_mul]
    rw [hg0, hg1, hg2]
    have hfac :
        g₃ * ((g₃ * dψ u * dπ u 1) * g₀₂ - (g₃ * dψ u * dπ u 0) * g₁₂) -
            (g₃ * dψ u * dπ u 2) * ((g₃ * dψ u * dπ u 1) * g₀₃ - (g₃ * dψ u * dπ u 0) * g₁₃) =
          g₃ ^ 2 * dψ u * (dπ u 1 * (g₀₂ + g₀₃ * -(dψ u * dπ u 2)) -
            dπ u 0 * (g₁₂ + g₁₃ * -(dψ u * dπ u 2))) := by
      ring
    change g₃ * ((g₃ * dψ u * dπ u 1) * g₀₂ - (g₃ * dψ u * dπ u 0) * g₁₂) -
        (g₃ * dψ u * dπ u 2) * ((g₃ * dψ u * dπ u 1) * g₀₃ - (g₃ * dψ u * dπ u 0) * g₁₃) = 0
    rw [hfac, hder_eq, mul_zero]
  by_contra hndvd
  let e : MvPolynomial (Fin 4) ℝ ≃ₐ[ℝ] Polynomial (MvPolynomial (Fin 3) ℝ) :=
    MvPolynomial.finSuccEquiv' ℝ (3 : Fin 4)
  let g_u : Polynomial (MvPolynomial (Fin 3) ℝ) := e g
  let P_u : Polynomial (MvPolynomial (Fin 3) ℝ) := e (additiveRatioPDE (0 : Fin 4) 1 2 3 g)
  have hg_u_irr : Irreducible g_u := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hg
  have hg_u_deriv : g_u.derivative ≠ 0 := by
    intro h0
    apply hderiv 3
    apply e.injective
    rw [map_zero]
    rwa [MvPolynomial.finSuccEquiv'_pderiv]
  have hg_u_prim : g_u.IsPrimitive :=
    hg_u_irr.isPrimitive (Polynomial.derivative_ne_zero.mp hg_u_deriv)
  have hndvd_u : ¬ (g_u ∣ P_u) := by
    rintro ⟨q, hq⟩
    apply hndvd
    refine ⟨e.symm q, e.injective ?_⟩
    simpa [g_u, P_u] using hq
  obtain ⟨A, B, R₀, hR₀_nz, hAB⟩ :=
    exists_bezout_C_of_isPrimitive_not_dvd hg_u_irr hg_u_prim hndvd_u
  have hR₀_vanish : ∀ u ∈ Ω, MvPolynomial.eval u R₀ = 0 := by
    intro u hu
    have hev_map := congrArg (fun Q : Polynomial (MvPolynomial (Fin 3) ℝ) ↦
      Polynomial.eval (η u) (Q.map (MvPolynomial.eval u))) hAB
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C] at hev_map
    have hg_ev : Polynomial.eval (η u) (g_u.map (MvPolynomial.eval u)) = 0 := by
      have hev := MvPolynomial.polynomial_eval_map_finSuccEquiv' (RingHom.id ℝ)
        (3 : Fin 4) u (η u) g
      change Polynomial.eval (η u) (g_u.map (MvPolynomial.eval u)) =
        MvPolynomial.eval (Φ u) g at hev
      rw [hev]
      exact hΦ_eval_g u hu
    have hP_ev : Polynomial.eval (η u) (P_u.map (MvPolynomial.eval u)) = 0 := by
      have hev := MvPolynomial.polynomial_eval_map_finSuccEquiv' (RingHom.id ℝ) (3 : Fin 4) u (η u)
        (additiveRatioPDE (0 : Fin 4) 1 2 3 g)
      change Polynomial.eval (η u) (P_u.map (MvPolynomial.eval u)) =
        MvPolynomial.eval (Φ u) (additiveRatioPDE (0 : Fin 4) 1 2 3 g) at hev
      rw [hev]
      exact hpde_zero u hu
    rw [hg_ev, hP_ev, mul_zero, mul_zero, add_zero] at hev_map
    exact hev_map.symm
  exact hR₀_nz (eval_eq_zero_of_isOpen hΩ_open hΩ_ne hR₀_vanish)

/-- **Permutation form of ratio-PDE necessity in four variables.** If $i_0, i_1, i_2, i_3$ are
the four coordinates of `Fin 4` in any order and $g \in \mathbb{R}[X_0, X_1, X_2, X_3]$ is
irreducible with all first partial derivatives nonzero and
$\neg (g \mid \mathrm{additiveRatioPDE}(i_0, i_1, i_2, i_3, g))$, then $\{g = 0\}$ admits no
local real-analytic additive coordinate representation. -/
theorem not_hasAnalyticAdditiveCoordRep_four_of_not_dvd_additiveRatioPDE
    {i₀ i₁ i₂ i₃ : Fin 4}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h03 : i₀ ≠ i₃)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    {g : MvPolynomial (Fin 4) ℝ} (hg : Irreducible g)
    (hderiv : ∀ r : Fin 4, MvPolynomial.pderiv r g ≠ 0)
    (hndvd : ¬ (g ∣ additiveRatioPDE i₀ i₁ i₂ i₃ g)) :
    ¬ HasAnalyticAdditiveCoordRep 4 {x : Fin 4 → ℝ | MvPolynomial.eval x g = 0} := by
  let f : Fin 4 → Fin 4 := ![i₀, i₁, i₂, i₃]
  have hf_inj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp [f, h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm,
        h12.symm, h13.symm, h23.symm] at hab ⊢
  let e : Equiv.Perm (Fin 4) := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj)
  have he0 : e.symm i₀ = 0 := e.symm_apply_eq.mpr rfl
  have he1 : e.symm i₁ = 1 := e.symm_apply_eq.mpr rfl
  have he2 : e.symm i₂ = 2 := e.symm_apply_eq.mpr rfl
  have he3 : e.symm i₃ = 3 := e.symm_apply_eq.mpr rfl
  let g' : MvPolynomial (Fin 4) ℝ := MvPolynomial.rename e.symm g
  have hg'_irr : Irreducible g' :=
    (MulEquiv.irreducible_iff (MvPolynomial.renameEquiv ℝ e.symm).toMulEquiv).mpr hg
  have hg'_deriv : ∀ r : Fin 4, MvPolynomial.pderiv r g' ≠ 0 := by
    intro r hr
    have hren : MvPolynomial.pderiv r g' =
        MvPolynomial.rename e.symm (MvPolynomial.pderiv (e r) g) := by
      rw [← MvPolynomial.pderiv_rename e.symm.injective (e r) g]
      simp [g']
    rw [hren] at hr
    exact hderiv (e r) ((MvPolynomial.renameEquiv ℝ e.symm).injective (by simpa using hr))
  have hg'_ndvd : ¬ (g' ∣ additiveRatioPDE (0 : Fin 4) 1 2 3 g') := by
    intro hdvd
    apply hndvd
    have hren_pde : MvPolynomial.rename e.symm (additiveRatioPDE i₀ i₁ i₂ i₃ g) =
        additiveRatioPDE (0 : Fin 4) 1 2 3 g' := by
      rw [rename_additiveRatioPDE, he0, he1, he2, he3]
    rw [← hren_pde] at hdvd
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨MvPolynomial.rename e q, (MvPolynomial.renameEquiv ℝ e.symm).injective ?_⟩
    simpa [g', MvPolynomial.rename_rename] using hq
  intro hrep
  have hpre : {x : Fin 4 → ℝ | MvPolynomial.eval x g' = 0} =
      (fun x : Fin 4 → ℝ ↦ x ∘ e.symm) ⁻¹' {x : Fin 4 → ℝ | MvPolynomial.eval x g = 0} := by
    ext x; simp [g', MvPolynomial.eval_rename]
  have hrep' : HasAnalyticAdditiveCoordRep 4 {x : Fin 4 → ℝ | MvPolynomial.eval x g' = 0} := by
    rw [hpre]
    exact (hasAnalyticAdditiveCoordRep_preimage_comp_equiv e.symm).mpr hrep
  exact hg'_ndvd (dvd_additiveRatioPDE_of_hasAnalyticAdditiveCoordRep_four hg'_irr hg'_deriv hrep')

end FourVariablePDE

section BadSlice

/-- Variable splitting equivalence `Fin 4 ⊕ Fin (s - 4) ≃ Fin s` sending `Sum.inl 0..3` to four
distinct indices `i₀, i₁, i₂, i₃`. -/
private noncomputable def fourPlusComplementEquiv {s : ℕ} {i₀ i₁ i₂ i₃ : Fin s}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h03 : i₀ ≠ i₃)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) :
    Fin 4 ⊕ Fin (s - 4) ≃ Fin s := by
  let T : Finset (Fin s) := {i₀, i₁, i₂, i₃}
  have hT_card : T.card = 4 := by
    have hi0 : i₀ ∉ ({i₁, i₂, i₃} : Finset (Fin s)) := by simp [h01, h02, h03]
    have hi1 : i₁ ∉ ({i₂, i₃} : Finset (Fin s)) := by simp [h12, h13]
    have hi2 : i₂ ∉ ({i₃} : Finset (Fin s)) := by simp [h23]
    rw [Finset.card_insert_of_notMem hi0, Finset.card_insert_of_notMem hi1,
      Finset.card_insert_of_notMem hi2, Finset.card_singleton]
  have h4le : 4 ≤ s := by simpa [hT_card] using Finset.card_le_univ T
  let S : Finset (Fin s) := Finset.univ \ T
  have hS_card : Fintype.card {j : Fin s // j ∈ S} = s - 4 := by
    rw [Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin, hT_card]
  let eS : Fin (s - 4) ≃ {j : Fin s // j ∈ S} := (Fintype.equivFinOfCardEq hS_card).symm
  let f : Fin 4 ⊕ Fin (s - 4) → Fin s
    | Sum.inl k => ![i₀, i₁, i₂, i₃] k
    | Sum.inr l => (eS l).1
  have hf_mem_T (k : Fin 4) : ![i₀, i₁, i₂, i₃] k ∈ T := by fin_cases k <;> simp [T]
  have hf_inj : Function.Injective f := by
    rintro (k₁ | l₁) (k₂ | l₂) hab
    · congr 1
      fin_cases k₁ <;> fin_cases k₂ <;>
        simp [f, h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm,
          h12.symm, h13.symm, h23.symm] at hab ⊢
    · exact absurd (hf_mem_T k₁) (by
        have hnot : f (Sum.inr l₂) ∉ T := (Finset.mem_sdiff.mp (eS l₂).2).2
        rwa [← hab] at hnot)
    · exact absurd (hf_mem_T k₂) (by
        have hnot : f (Sum.inr l₁) ∉ T := (Finset.mem_sdiff.mp (eS l₁).2).2
        rwa [hab] at hnot)
    · congr 1; exact eS.injective (Subtype.ext hab)
  have hcard : Fintype.card (Fin 4 ⊕ Fin (s - 4)) = Fintype.card (Fin s) := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩)

/-- For a fixed irreducible `G : MvPolynomial (Fin 4 ⊕ Fin m) ℝ` with all partial derivatives
nonzero and a pair `r ≠ ℓ : Fin 4`, construct a nonzero slice polynomial `h_{r,ℓ}` such that
whenever `eval a h_{r,ℓ} ≠ 0`, any factor `g ∣ G_a` with `pderiv r g = 0` also satisfies
`pderiv ℓ g = 0`. -/
private lemma exists_pderiv_transfer_slice_poly {m : ℕ}
    {G : MvPolynomial (Fin 4 ⊕ Fin m) ℝ} (hG_irr : Irreducible G)
    (hG_deriv : ∀ idx : Fin 4 ⊕ Fin m, MvPolynomial.pderiv idx G ≠ 0)
    {r ℓ : Fin 4} (hrℓ : r ≠ ℓ) :
    ∃ h : MvPolynomial (Fin m) ℝ, h ≠ 0 ∧
      ∀ a : Fin m → ℝ, MvPolynomial.eval a h ≠ 0 →
        let Ga : MvPolynomial (Fin 4) ℝ :=
          MvPolynomial.aeval (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ a)) G
        Ga ≠ 0 ∧ ∀ g : MvPolynomial (Fin 4) ℝ, g ∣ Ga →
          MvPolynomial.pderiv r g = 0 → MvPolynomial.pderiv ℓ g = 0 := by
  classical
  let Φ_big := polySplitAlgEquiv m 3 r
  let G_r : Polynomial (MvPolynomial (Fin 3 ⊕ Fin m) ℝ) := Φ_big G
  have hG_r_irr : Irreducible G_r := (MulEquiv.irreducible_iff Φ_big.toMulEquiv).mpr hG_irr
  have hG_r_deriv : G_r.derivative ≠ 0 := by
    intro h0
    apply hG_deriv (Sum.inl r)
    apply Φ_big.injective
    rw [map_zero]
    rwa [polySplitAlgEquiv_pderiv]
  have hG_r_prim : G_r.IsPrimitive :=
    hG_r_irr.isPrimitive (Polynomial.derivative_ne_zero.mp hG_r_deriv)
  have hG_r_nz : G_r ≠ 0 := hG_r_irr.ne_zero
  obtain ⟨j_ℓ, hj_ℓ⟩ := (Fin.eq_self_or_eq_succAbove r ℓ).resolve_left hrℓ.symm
  let Ψ_big := polySplitAlgEquiv m 2 j_ℓ
  let S := MvPolynomial (Fin 2 ⊕ Fin m) ℝ
  let L := FractionRing S
  let ι : S →+* L := algebraMap S L
  let n : ℕ := G_r.natDegree + 1
  let f : Fin n → Polynomial S := fun k ↦ Ψ_big (G_r.coeff k.1)
  let F : Fin n → Polynomial L := fun k ↦ (f k).map ι
  let I : Ideal (Polynomial L) := Ideal.span (Set.range F)
  let d : Polynomial L := Submodule.IsPrincipal.generator I
  have hd_dvd : ∀ k : Fin n, d ∣ F k := fun k ↦
    (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp (Ideal.subset_span (Set.mem_range_self k))
  have hF_last_nz : F ⟨G_r.natDegree, Nat.lt_succ_self _⟩ ≠ 0 := by
    have hcoeff_nz : G_r.coeff G_r.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hG_r_nz
    have hf_nz : f ⟨G_r.natDegree, Nat.lt_succ_self _⟩ ≠ 0 := fun h0 ↦
      hcoeff_nz (Ψ_big.injective (by simpa [f] using h0))
    exact fun h0 ↦ hf_nz
      (Polynomial.map_injective ι (IsFractionRing.injective S L) (by simpa [F] using h0))
  have hd_nz : d ≠ 0 :=
    ne_zero_of_dvd_ne_zero hF_last_nz (hd_dvd ⟨G_r.natDegree, Nat.lt_succ_self _⟩)
  have hd_unit : IsUnit d := by
    by_contra hd_nu
    have hd_deg : 0 < d.natDegree := by
      refine Nat.pos_of_ne_zero fun h0 ↦ hd_nu ?_
      have hd0_nz : d.coeff 0 ≠ 0 := fun hc0 ↦ hd_nz (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc0, map_zero])
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
      exact Polynomial.isUnit_C.mpr hd0_nz.isUnit
    obtain ⟨p_L, hp_L_irr, hp_L_dvd⟩ := Polynomial.exists_irreducible_of_natDegree_pos hd_deg
    obtain ⟨b, hb, hp₀_eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors S) p_L
    let p₀ : Polynomial S := IsLocalization.integerNormalization (nonZeroDivisors S) p_L
    have hp₀_map_irr : Irreducible (p₀.map ι) := by
      have hsmul : b • p_L = Polynomial.C (ι b) * p_L := by
        rw [Algebra.smul_def, Polynomial.algebraMap_apply]
      rw [hp₀_eq, hsmul]
      exact (Associated.irreducible_iff
        (associated_unit_mul_left _ _ (Polynomial.isUnit_C.mpr
          (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb).isUnit))).mpr hp_L_irr
    have hp₀_nz : p₀ ≠ 0 := fun h0 ↦ hp₀_map_irr.ne_zero (by simp [h0])
    obtain ⟨w, hw_prime, u, hwu⟩ := UniqueFactorizationMonoid.exists_prime_factors p₀ hp₀_nz
    have hex_fac : ∃ q ∈ w, ¬ IsUnit (q.map ι) := by
      by_contra h_all
      push Not at h_all
      have hprod_unit : IsUnit ((w.prod : Polynomial S).map ι) := by
        have hmap_prod : (w.prod).map ι = (w.map (Polynomial.mapRingHom ι)).prod := by
          rw [← Polynomial.coe_mapRingHom, map_multiset_prod]
        rw [hmap_prod]
        have hprod_unit' : ∀ m' : Multiset (Polynomial L),
            (∀ q' ∈ m', IsUnit q') → IsUnit m'.prod := by
          intro m' hm'
          induction m' using Multiset.induction_on with
          | empty => simp
          | cons q' s' ih =>
            rw [Multiset.prod_cons]
            exact (hm' q' (Multiset.mem_cons_self _ _)).mul
              (ih fun x hx ↦ hm' x (Multiset.mem_cons_of_mem hx))
        refine hprod_unit' _ fun q' hq' ↦ ?_
        obtain ⟨q, hqw, rfl⟩ := Multiset.mem_map.mp hq'
        exact h_all q hqw
      exact hp₀_map_irr.not_isUnit (by
        rw [← hwu, Polynomial.map_mul]
        exact hprod_unit.mul ((u.isUnit).map (Polynomial.mapRingHom ι)))
    obtain ⟨q, hqw, hq_nu⟩ := hex_fac
    have hq_irr : Irreducible q := (hw_prime q hqw).irreducible
    have hq_dvd_p₀ : q ∣ p₀ :=
      (Multiset.dvd_prod hqw).trans (by rw [← hwu]; exact dvd_mul_right _ _)
    have hq_deg : q.natDegree ≠ 0 := by
      intro h0
      apply hq_nu
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.map_C]
      have hq0_nz : q.coeff 0 ≠ 0 := fun hc0 ↦ hq_irr.ne_zero (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc0, map_zero])
      exact Polynomial.isUnit_C.mpr
        (Ne.isUnit fun h ↦ hq0_nz (IsFractionRing.injective S L (h.trans (map_zero ι).symm)))
    have hq_prim : q.IsPrimitive := hq_irr.isPrimitive hq_deg
    have hq_map_dvd_pL : q.map ι ∣ p_L := by
      have h1 : q.map ι ∣ p₀.map ι := Polynomial.map_dvd ι hq_dvd_p₀
      have hsmul : b • p_L = Polynomial.C (ι b) * p_L := by
        rw [Algebra.smul_def, Polynomial.algebraMap_apply]
      rw [hp₀_eq, hsmul] at h1
      have hunit_b : IsUnit (Polynomial.C (ι b)) :=
        Polynomial.isUnit_C.mpr (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb).isUnit
      exact (hunit_b.dvd_mul_left).mp h1
    have hq_dvd_coeff : ∀ k : ℕ, q ∣ Ψ_big (G_r.coeff k) := by
      intro k
      by_cases hk : k < n
      · have hdvd_L : q.map ι ∣ (Ψ_big (G_r.coeff k)).map ι :=
          hq_map_dvd_pL.trans (hp_L_dvd.trans (hd_dvd ⟨k, hk⟩))
        exact (Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map L hq_prim).mpr hdvd_L
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (show G_r.natDegree < k by dsimp only [n] at hk; omega), map_zero]
        exact dvd_zero q
    let q₀ : MvPolynomial (Fin 3 ⊕ Fin m) ℝ := Ψ_big.symm q
    have hC_dvd : Polynomial.C q₀ ∣ G_r := by
      rw [Polynomial.C_dvd_iff_dvd_coeff]
      intro k
      obtain ⟨t, ht⟩ := hq_dvd_coeff k
      refine ⟨Ψ_big.symm t, Ψ_big.injective ?_⟩
      simpa [q₀] using ht
    exact hq_irr.not_isUnit (by simpa [q₀] using (hG_r_prim q₀ hC_dvd).map Ψ_big.toRingHom)
  have h1_mem : (1 : Polynomial L) ∈ I := by
    rw [← Ideal.span_singleton_generator I, Ideal.span_singleton_eq_top.mpr hd_unit]
    trivial
  obtain ⟨u_L, hu_L⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1_mem
  let b_i : Fin n → S := fun k ↦
    (IsLocalization.integerNormalization_spec (nonZeroDivisors S) (u_L k)).choose
  have hb_i_mem : ∀ k : Fin n, b_i k ∈ nonZeroDivisors S := fun k ↦
    (IsLocalization.integerNormalization_spec (nonZeroDivisors S) (u_L k)).choose_spec.1
  let v_i : Fin n → Polynomial S := fun k ↦
    IsLocalization.integerNormalization (nonZeroDivisors S) (u_L k)
  have hv_i_eq : ∀ k : Fin n, (v_i k).map ι = b_i k • u_L k := fun k ↦
    (IsLocalization.integerNormalization_spec (nonZeroDivisors S) (u_L k)).choose_spec.2
  let B_tot : S := ∏ k : Fin n, b_i k
  have hB_tot_nz : B_tot ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ nonZeroDivisors.ne_zero (hb_i_mem k)
  let w_i : Fin n → Polynomial S := fun k ↦
    Polynomial.C (∏ j ∈ Finset.univ.erase k, b_i j) * v_i k
  have hsum_eq : ∑ k : Fin n, w_i k * f k = Polynomial.C B_tot := by
    apply Polynomial.map_injective ι (IsFractionRing.injective S L)
    simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
    have hterm (k : Fin n) :
        Polynomial.C (ι (∏ j ∈ Finset.univ.erase k, b_i j)) * (v_i k).map ι * (f k).map ι =
          Polynomial.C (ι B_tot) * (u_L k * F k) := by
      have hsmul : b_i k • u_L k = Polynomial.C (ι (b_i k)) * u_L k := by
        rw [Algebra.smul_def, Polynomial.algebraMap_apply]
      rw [hv_i_eq k, hsmul]
      have hprod : (∏ j ∈ Finset.univ.erase k, b_i j) * b_i k = B_tot :=
        Finset.prod_erase_mul Finset.univ b_i (Finset.mem_univ k)
      calc
        Polynomial.C (ι (∏ j ∈ Finset.univ.erase k, b_i j)) * (Polynomial.C (ι (b_i k)) * u_L k) *
            (f k).map ι
          = Polynomial.C (ι ((∏ j ∈ Finset.univ.erase k, b_i j) * b_i k)) * (u_L k * F k) := by
            rw [map_mul, Polynomial.C_mul]; dsimp only [F]; ring
        _ = Polynomial.C (ι B_tot) * (u_L k * F k) := by rw [hprod]
    simp_rw [w_i, Polynomial.map_mul, Polynomial.map_C, hterm]
    rw [← Finset.mul_sum, hu_L, mul_one]
  let a_k : Fin n → MvPolynomial (Fin 3 ⊕ Fin m) ℝ := fun k ↦ Ψ_big.symm (w_i k)
  let H_rℓ : MvPolynomial (Fin 3 ⊕ Fin m) ℝ := Ψ_big.symm (Polynomial.C B_tot)
  have hsum_R : ∑ k : Fin n, a_k k * G_r.coeff k.1 = H_rℓ := by
    apply Ψ_big.injective
    simpa [a_k, H_rℓ, f] using hsum_eq
  obtain ⟨h, hh_nz, hh_spec⟩ := exists_nonzero_coeff_sumAlgEquiv hB_tot_nz
  refine ⟨h, hh_nz, fun a ha ↦ ?_⟩
  let spec3 : MvPolynomial (Fin 3 ⊕ Fin m) ℝ →ₐ[ℝ] MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.aeval (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ a))
  let spec2 : MvPolynomial (Fin 2 ⊕ Fin m) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.aeval (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ a))
  let Ga : MvPolynomial (Fin 4) ℝ :=
    MvPolynomial.aeval (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ a)) G
  let Φ_sm := MvPolynomial.finSuccEquiv' ℝ r
  let Ψ_sm := MvPolynomial.finSuccEquiv' ℝ j_ℓ
  have hGa_eq : Φ_sm Ga = G_r.map spec3.toRingHom := finSuccEquiv'_aeval_sumElim m 3 r a G
  have hH_eq : Ψ_sm (spec3 H_rℓ) = Polynomial.C (spec2 B_tot) := by
    have h1 := finSuccEquiv'_aeval_sumElim m 2 j_ℓ a H_rℓ
    change Ψ_sm (spec3 H_rℓ) = (Ψ_big H_rℓ).map spec2.toRingHom at h1
    rw [h1]
    simp [H_rℓ]
  have hH_nz : spec3 H_rℓ ≠ 0 := by
    intro h0
    rw [h0, map_zero, eq_comm, Polynomial.C_eq_zero] at hH_eq
    exact hh_spec a ha hH_eq
  have hsum_a : ∑ k : Fin n, spec3 (a_k k) * (Φ_sm Ga).coeff k.1 = spec3 H_rℓ := by
    have hmap := congrArg spec3 hsum_R
    rw [map_sum] at hmap
    simpa [map_mul, hGa_eq, Polynomial.coeff_map] using hmap
  refine ⟨?_, ?_⟩
  · intro hGa0
    change Ga = 0 at hGa0
    rw [hGa0, map_zero] at hsum_a
    simp only [Polynomial.coeff_zero, mul_zero, Finset.sum_const_zero] at hsum_a
    exact hH_nz hsum_a.symm
  · intro g hg_dvd hpr
    have hderiv_sm : (Φ_sm g).derivative = 0 := by
      rw [← MvPolynomial.finSuccEquiv'_pderiv, hpr, map_zero]
    let g₀ : MvPolynomial (Fin 3) ℝ := (Φ_sm g).coeff 0
    have hg_eq_C : Φ_sm g = Polynomial.C g₀ := Polynomial.eq_C_of_derivative_eq_zero hderiv_sm
    have hg₀_dvd_coeff : ∀ k : ℕ, g₀ ∣ (Φ_sm Ga).coeff k := by
      rw [← Polynomial.C_dvd_iff_dvd_coeff, ← hg_eq_C]
      exact Φ_sm.toRingHom.map_dvd hg_dvd
    have hg₀_dvd_H : g₀ ∣ spec3 H_rℓ := by
      rw [← hsum_a]
      exact Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_right (hg₀_dvd_coeff k.1) _
    have hΨ_dvd : Ψ_sm g₀ ∣ Polynomial.C (spec2 B_tot) := by
      rw [← hH_eq]; exact Ψ_sm.toRingHom.map_dvd hg₀_dvd_H
    have hdeg0 : (Ψ_sm g₀).natDegree = 0 := by
      simpa using Polynomial.natDegree_le_of_dvd hΨ_dvd
        (Polynomial.C_ne_zero.mpr (hh_spec a ha))
    have hpj : MvPolynomial.pderiv j_ℓ g₀ = 0 := by
      apply Ψ_sm.injective
      rw [MvPolynomial.finSuccEquiv'_pderiv, map_zero]
      exact Polynomial.derivative_eq_zero.mpr hdeg0
    have hg_ren : g = MvPolynomial.rename r.succAbove g₀ := by
      apply Φ_sm.injective
      rw [hg_eq_C]
      simp [Φ_sm]
    rw [hg_ren, hj_ℓ, MvPolynomial.pderiv_rename Fin.succAbove_right_injective, hpj, map_zero]

/-- **Bad-slice existence for non-additive $s$-variable hypersurfaces.** Given an irreducible
polynomial $F \in \mathbb{R}[X_0, \dots, X_{s-1}]$ with all first partial derivatives nonzero
such that $\neg (F \mid \mathrm{additiveRatioPDE}(i_0, i_1, i_2, i_3, F))$ for four distinct
indices, there exist $m = s - 4$, a coordinate splitting $\mathrm{Fin}\,4 \oplus \mathrm{Fin}\,m
\simeq \mathrm{Fin}\,s$, and a nonzero polynomial $h \in \mathbb{R}[Y_0, \dots, Y_{m-1}]$ such
that every slice $a \in \mathbb{R}^m$ with $h(a) \ne 0$ specializes $F$ to a nonzero four-variable
polynomial $G_a$ every irreducible factor of which has all partial derivatives nonzero and fails
`HasAnalyticAdditiveCoordRep`. -/
theorem exists_badSlice_poly_of_not_dvd_additiveRatioPDE
    {s : ℕ} {i₀ i₁ i₂ i₃ : Fin s}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h03 : i₀ ≠ i₃)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    {F : MvPolynomial (Fin s) ℝ} (hF : Irreducible F)
    (hderiv : ∀ r : Fin s, MvPolynomial.pderiv r F ≠ 0)
    (hndvd : ¬ (F ∣ additiveRatioPDE i₀ i₁ i₂ i₃ F)) :
    ∃ (m : ℕ) (e : Fin 4 ⊕ Fin m ≃ Fin s) (h : MvPolynomial (Fin m) ℝ),
      h ≠ 0 ∧
      e (Sum.inl 0) = i₀ ∧ e (Sum.inl 1) = i₁ ∧
      e (Sum.inl 2) = i₂ ∧ e (Sum.inl 3) = i₃ ∧
      ∀ a : Fin m → ℝ, MvPolynomial.eval a h ≠ 0 →
        let G : MvPolynomial (Fin 4 ⊕ Fin m) ℝ := MvPolynomial.rename e.symm F
        let Ga : MvPolynomial (Fin 4) ℝ :=
          MvPolynomial.aeval (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ a)) G
        Ga ≠ 0 ∧
          ∀ g : MvPolynomial (Fin 4) ℝ, Irreducible g → g ∣ Ga →
            (∀ r : Fin 4, MvPolynomial.pderiv r g ≠ 0) ∧
            ¬ HasAnalyticAdditiveCoordRep 4 {x : Fin 4 → ℝ | MvPolynomial.eval x g = 0} := by
  classical
  let m : ℕ := s - 4
  let e : Fin 4 ⊕ Fin m ≃ Fin s := fourPlusComplementEquiv h01 h02 h03 h12 h13 h23
  have he0 : e (Sum.inl 0) = i₀ := rfl
  have he1 : e (Sum.inl 1) = i₁ := rfl
  have he2 : e (Sum.inl 2) = i₂ := rfl
  have he3 : e (Sum.inl 3) = i₃ := rfl
  let G : MvPolynomial (Fin 4 ⊕ Fin m) ℝ := MvPolynomial.rename e.symm F
  let P : MvPolynomial (Fin 4 ⊕ Fin m) ℝ :=
    MvPolynomial.rename e.symm (additiveRatioPDE i₀ i₁ i₂ i₃ F)
  have hG_irr : Irreducible G :=
    (MulEquiv.irreducible_iff (MvPolynomial.renameEquiv ℝ e.symm).toMulEquiv).mpr hF
  have hG_deriv : ∀ idx : Fin 4 ⊕ Fin m, MvPolynomial.pderiv idx G ≠ 0 := by
    intro idx h0
    have h1 : MvPolynomial.pderiv idx G =
        MvPolynomial.rename e.symm (MvPolynomial.pderiv (e idx) F) := by
      rw [← MvPolynomial.pderiv_rename e.symm.injective (e idx) F]
      simp [G]
    rw [h1] at h0
    exact hderiv (e idx) ((MvPolynomial.renameEquiv ℝ e.symm).injective (by simpa using h0))
  have hGP_ndvd : ¬ (G ∣ P) := by
    rintro ⟨q, hq⟩
    apply hndvd
    refine ⟨MvPolynomial.rename e q, (MvPolynomial.renameEquiv ℝ e.symm).injective ?_⟩
    simpa [G, P, MvPolynomial.rename_rename] using hq
  let Φ₀ := polySplitAlgEquiv m 3 (0 : Fin 4)
  let G₀ : Polynomial (MvPolynomial (Fin 3 ⊕ Fin m) ℝ) := Φ₀ G
  let P₀ : Polynomial (MvPolynomial (Fin 3 ⊕ Fin m) ℝ) := Φ₀ P
  have hG₀_irr : Irreducible G₀ := (MulEquiv.irreducible_iff Φ₀.toMulEquiv).mpr hG_irr
  have hG₀_deriv : G₀.derivative ≠ 0 := by
    intro h0
    apply hG_deriv (Sum.inl 0)
    apply Φ₀.injective
    rw [map_zero]
    change Φ₀ (MvPolynomial.pderiv (Sum.inl 0) G) = 0
    rwa [polySplitAlgEquiv_pderiv]
  have hG₀_prim : G₀.IsPrimitive := hG₀_irr.isPrimitive (Polynomial.derivative_ne_zero.mp hG₀_deriv)
  have hGP₀_ndvd : ¬ (G₀ ∣ P₀) := by
    rintro ⟨q, hq⟩
    apply hGP_ndvd
    refine ⟨Φ₀.symm q, Φ₀.injective ?_⟩
    simpa [G₀, P₀] using hq
  obtain ⟨A, B, H₀, hH₀_nz, hAB⟩ :=
    exists_bezout_C_of_isPrimitive_not_dvd hG₀_irr hG₀_prim hGP₀_ndvd
  obtain ⟨h_pde, hh_pde_nz, hh_pde_spec⟩ := exists_nonzero_coeff_sumAlgEquiv hH₀_nz
  have htrans : ∀ r : Fin 4, ∀ ℓ ∈ Finset.univ.erase r,
      ∃ h : MvPolynomial (Fin m) ℝ, h ≠ 0 ∧
        ∀ a : Fin m → ℝ, MvPolynomial.eval a h ≠ 0 →
          let Ga := MvPolynomial.aeval (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ a)) G
          Ga ≠ 0 ∧ ∀ g : MvPolynomial (Fin 4) ℝ, g ∣ Ga →
            MvPolynomial.pderiv r g = 0 → MvPolynomial.pderiv ℓ g = 0 :=
    fun r ℓ hℓ ↦ exists_pderiv_transfer_slice_poly hG_irr hG_deriv (Finset.ne_of_mem_erase hℓ).symm
  let h_tr : Fin 4 → Fin 4 → MvPolynomial (Fin m) ℝ := fun r ℓ ↦
    if hℓ : ℓ ∈ Finset.univ.erase r then (htrans r ℓ hℓ).choose else 1
  have hh_tr_nz : ∀ r : Fin 4, ∀ ℓ ∈ Finset.univ.erase r, h_tr r ℓ ≠ 0 := by
    intro r ℓ hℓ
    simp only [h_tr, hℓ, ↓reduceDIte]
    exact (htrans r ℓ hℓ).choose_spec.1
  have hh_tr_spec : ∀ (r : Fin 4), ∀ ℓ ∈ Finset.univ.erase r, ∀ a : Fin m → ℝ,
      MvPolynomial.eval a (h_tr r ℓ) ≠ 0 →
        let Ga := MvPolynomial.aeval (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ a)) G
        Ga ≠ 0 ∧ ∀ g : MvPolynomial (Fin 4) ℝ, g ∣ Ga →
          MvPolynomial.pderiv r g = 0 → MvPolynomial.pderiv ℓ g = 0 := by
    intro r ℓ hℓ a ha
    simp only [h_tr, hℓ, ↓reduceDIte] at ha
    exact (htrans r ℓ hℓ).choose_spec.2 a ha
  let h : MvPolynomial (Fin m) ℝ :=
    h_pde * ∏ r : Fin 4, ∏ ℓ ∈ Finset.univ.erase r, h_tr r ℓ
  have hh_nz : h ≠ 0 :=
    mul_ne_zero hh_pde_nz (Finset.prod_ne_zero_iff.mpr fun r _ ↦
      Finset.prod_ne_zero_iff.mpr fun ℓ hℓ ↦ hh_tr_nz r ℓ hℓ)
  refine ⟨m, e, h, hh_nz, he0, he1, he2, he3, fun a ha ↦ ?_⟩
  have ha_pde : MvPolynomial.eval a h_pde ≠ 0 := fun h0 ↦ ha (by simp [h, h0])
  have ha_tr (r : Fin 4) (ℓ : Fin 4) (hℓ : ℓ ∈ Finset.univ.erase r) :
      MvPolynomial.eval a (h_tr r ℓ) ≠ 0 := by
    intro h0
    apply ha
    have hprod0 : (∏ r' : Fin 4, ∏ ℓ' ∈ Finset.univ.erase r', MvPolynomial.eval a (h_tr r' ℓ')) =
        0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (Finset.prod_eq_zero hℓ h0)
    simp only [h, map_mul, map_prod]
    rw [hprod0, mul_zero]
  let Ga : MvPolynomial (Fin 4) ℝ :=
    MvPolynomial.aeval (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ a)) G
  have hGa_nz : Ga ≠ 0 := (hh_tr_spec 0 1 (by simp) a (ha_tr 0 1 (by simp))).1
  refine ⟨hGa_nz, fun g hg_irr hg_dvd ↦ ?_⟩
  have hg_deriv : ∀ r : Fin 4, MvPolynomial.pderiv r g ≠ 0 := by
    intro r hr0
    have hall : ∀ ℓ : Fin 4, MvPolynomial.pderiv ℓ g = 0 := fun ℓ ↦ by
      by_cases hℓr : ℓ = r
      · rwa [hℓr]
      · have hmem : ℓ ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hℓr, Finset.mem_univ ℓ⟩
        exact (hh_tr_spec r ℓ hmem a (ha_tr r ℓ hmem)).2 g hg_dvd hr0
    have hg_deg0 : g.totalDegree = 0 := by
      rw [MvPolynomial.totalDegree_eq_zero_iff]
      intro μ hμ k
      by_contra hμk
      let μ' : Fin 4 →₀ ℕ := μ - Finsupp.single k 1
      have hμ' : μ' + Finsupp.single k 1 = μ := by
        ext j
        by_cases hj : j = k
        · subst hj; simp only [μ', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply,
            Pi.sub_apply, Finsupp.single_eq_same]; omega
        · simp [μ', Finsupp.single_eq_of_ne hj]
      have hcoeff : (MvPolynomial.pderiv k g).coeff μ' = g.coeff μ * ((μ' k : ℝ) + 1) := by
        rw [MvPolynomial.coeff_pderiv, hμ']
      rw [hall k, AddMonoidAlgebra.coeff_zero] at hcoeff
      have hnz : ((μ' k : ℝ) + 1) ≠ 0 := by positivity
      exact (MvPolynomial.mem_support_iff.mp hμ) (mul_eq_zero.mp hcoeff.symm |>.resolve_right hnz)
    exact hg_irr.not_isUnit
      ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hg_irr.ne_zero).mpr hg_deg0)
  refine ⟨hg_deriv, fun hrep ↦ ?_⟩
  have hg_Ga_pde : g ∣ additiveRatioPDE (0 : Fin 4) 1 2 3 Ga :=
    dvd_additiveRatioPDE_of_dvd
      (dvd_additiveRatioPDE_of_hasAnalyticAdditiveCoordRep_four hg_irr hg_deriv hrep) hg_dvd
  have hP_eq : MvPolynomial.aeval (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ a)) P =
      additiveRatioPDE (0 : Fin 4) 1 2 3 Ga := by
    have he0' : e.symm i₀ = Sum.inl 0 := e.symm_apply_eq.mpr he0.symm
    have he1' : e.symm i₁ = Sum.inl 1 := e.symm_apply_eq.mpr he1.symm
    have he2' : e.symm i₂ = Sum.inl 2 := e.symm_apply_eq.mpr he2.symm
    have he3' : e.symm i₃ = Sum.inl 3 := e.symm_apply_eq.mpr he3.symm
    have hP_expand : P =
        (let G₀ := MvPolynomial.pderiv (Sum.inl 0) G
         let G₁ := MvPolynomial.pderiv (Sum.inl 1) G
         let G₂ := MvPolynomial.pderiv (Sum.inl 2) G
         let G₃ := MvPolynomial.pderiv (Sum.inl 3) G
         G₃ * (G₁ * MvPolynomial.pderiv (Sum.inl 2) G₀ -
           G₀ * MvPolynomial.pderiv (Sum.inl 2) G₁) -
           G₂ * (G₁ * MvPolynomial.pderiv (Sum.inl 3) G₀ -
             G₀ * MvPolynomial.pderiv (Sum.inl 3) G₁)) := by
      dsimp only [P]
      rw [additiveRatioPDE_def]
      simp only [map_sub, map_mul, ← MvPolynomial.pderiv_rename e.symm.injective,
        he0', he1', he2', he3', G]
    rw [hP_expand]
    exact aeval_sumElim_additiveRatioPDE 0 1 2 3 a G
  let spec3 : MvPolynomial (Fin 3 ⊕ Fin m) ℝ →ₐ[ℝ] MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.aeval (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ a))
  let Φ_sm := MvPolynomial.finSuccEquiv' ℝ (0 : Fin 4)
  have hG₀_eq : Φ_sm Ga = G₀.map spec3.toRingHom := finSuccEquiv'_aeval_sumElim m 3 0 a G
  have hP₀_eq : Φ_sm (additiveRatioPDE (0 : Fin 4) 1 2 3 Ga) = P₀.map spec3.toRingHom := by
    rw [← hP_eq]
    exact finSuccEquiv'_aeval_sumElim m 3 0 a P
  have hg_dvd_H₀ : Φ_sm g ∣ Polynomial.C (spec3 H₀) := by
    have hAB_a : A.map spec3.toRingHom * G₀.map spec3.toRingHom +
        B.map spec3.toRingHom * P₀.map spec3.toRingHom = Polynomial.C (spec3 H₀) := by
      have h1 := congrArg (Polynomial.map spec3.toRingHom) hAB
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] using h1
    rw [← hAB_a]
    refine dvd_add (dvd_mul_of_dvd_right ?_ _) (dvd_mul_of_dvd_right ?_ _)
    · rw [← hG₀_eq]; exact Φ_sm.toRingHom.map_dvd hg_dvd
    · rw [← hP₀_eq]; exact Φ_sm.toRingHom.map_dvd hg_Ga_pde
  have hdeg0 : (Φ_sm g).natDegree = 0 := by
    simpa using Polynomial.natDegree_le_of_dvd hg_dvd_H₀
      (Polynomial.C_ne_zero.mpr (hh_pde_spec a ha_pde))
  have hp0 : MvPolynomial.pderiv 0 g = 0 := by
    apply Φ_sm.injective
    rw [MvPolynomial.finSuccEquiv'_pderiv, map_zero]
    exact Polynomial.derivative_eq_zero.mpr hdeg0
  exact hg_deriv 0 hp0

end BadSlice

section SharpnessWitness

/-- Irreducibility of the bilinear polynomial
$F = X_0 X_1 + X_2 X_3 - 1 \in \mathbb{R}[X_0, X_1, X_2, X_3]$. -/
private lemma irreducible_bilinear_four :
    Irreducible (X 0 * X 1 + X 2 * X 3 - 1 : MvPolynomial (Fin 4) ℝ) := by
  let F : MvPolynomial (Fin 4) ℝ := X 0 * X 1 + X 2 * X 3 - 1
  let e := MvPolynomial.finSuccEquiv ℝ 3
  rw [← MulEquiv.irreducible_iff e.toMulEquiv]
  let a : MvPolynomial (Fin 3) ℝ := X 0
  let b : MvPolynomial (Fin 3) ℝ := X 1 * X 2 - 1
  have heF : e F = Polynomial.C a * Polynomial.X + Polynomial.C b := by
    have h1 : (1 : Fin 4) = (0 : Fin 3).succ := rfl
    have h2 : (2 : Fin 4) = (1 : Fin 3).succ := rfl
    have h3 : (3 : Fin 4) = (2 : Fin 3).succ := rfl
    dsimp only [e, F, a, b]
    rw [h1, h2, h3]
    simp only [map_sub, map_add, map_mul, map_one, MvPolynomial.finSuccEquiv_X_zero,
      MvPolynomial.finSuccEquiv_X_succ]
    ring
  have ha_nz : a ≠ 0 := X_ne_zero 0
  have hdeg : (e F).natDegree = 1 := by
    rw [heF]
    have h1 : (Polynomial.C a * Polynomial.X).natDegree = 1 :=
      Polynomial.natDegree_C_mul_X _ ha_nz
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact h1
    · rw [Polynomial.natDegree_C, h1]; exact Nat.zero_lt_one
  refine ⟨fun hu ↦ ?_, fun P Q hPQ ↦ ?_⟩
  · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    change (e F).natDegree = 0 at h0
    omega
  · have hPQ' : e F = P * Q := hPQ
    have hP_nz : P ≠ 0 := fun h ↦ by
      rw [h, zero_mul, heF] at hPQ'
      have h0 := congrArg (fun q : Polynomial (MvPolynomial (Fin 3) ℝ) ↦ q.natDegree) hPQ'
      rw [← heF, hdeg, Polynomial.natDegree_zero] at h0
      omega
    have hQ_nz : Q ≠ 0 := fun h ↦ by
      rw [h, mul_zero, heF] at hPQ'
      have h0 := congrArg (fun q : Polynomial (MvPolynomial (Fin 3) ℝ) ↦ q.natDegree) hPQ'
      rw [← heF, hdeg, Polynomial.natDegree_zero] at h0
      omega
    have hsum : P.natDegree + Q.natDegree = 1 := by
      rw [← Polynomial.natDegree_mul hP_nz hQ_nz, ← hPQ', hdeg]
    have hC_unit_or_false : ∀ {R : Polynomial (MvPolynomial (Fin 3) ℝ)},
        R ≠ 0 → R.natDegree = 0 → R ∣ e F → IsUnit R := by
      intro R hR_nz hR_deg hR_dvd
      let c := R.coeff 0
      have hRc : R = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hR_deg
      have hc_nz : c ≠ 0 := fun h0 ↦ hR_nz (by rw [hRc, h0, map_zero])
      rw [hRc, Polynomial.C_dvd_iff_dvd_coeff] at hR_dvd
      have hca : c ∣ a := by
        have h1 := hR_dvd 1
        simpa [heF] using h1
      have hcb : c ∣ b := by
        have h0 := hR_dvd 0
        simpa [heF] using h0
      obtain ⟨d, hd⟩ := hca
      have hd_nz : d ≠ 0 := fun h0 ↦ ha_nz (by simp [hd, h0])
      have hsum_td : c.totalDegree + d.totalDegree = 1 := by
        rw [← MvPolynomial.totalDegree_mul_of_isDomain hc_nz hd_nz, ← hd,
          MvPolynomial.totalDegree_X]
      have hc_td0 : c.totalDegree = 0 := by
        by_contra h0
        have hd_td0 : d.totalDegree = 0 := by omega
        obtain ⟨u, hu⟩ := (MvPolynomial.isUnit_iff_totalDegree_eq_zero hd_nz).mpr hd_td0
        have ha_dvd_c : a ∣ c := by
          refine ⟨(u⁻¹ : _), ?_⟩
          have hacu : a = c * (u : MvPolynomial (Fin 3) ℝ) := by rw [hu]; exact hd
          calc
            c = c * ((u : MvPolynomial (Fin 3) ℝ) * (u⁻¹ : _)) := by simp
            _ = a * (u⁻¹ : _) := by rw [← mul_assoc, ← hacu]
        obtain ⟨q, hq⟩ := ha_dvd_c.trans hcb
        have hev := congrArg (MvPolynomial.eval (0 : Fin 3 → ℝ)) hq
        simp [a, b] at hev
      rw [hRc]
      exact Polynomial.isUnit_C.mpr ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hc_nz).mpr hc_td0)
    rcases (by omega : P.natDegree = 0 ∨ Q.natDegree = 0) with hP0 | hQ0
    · exact Or.inl (hC_unit_or_false hP_nz hP0 ⟨Q, hPQ'⟩)
    · exact Or.inr (hC_unit_or_false hQ_nz hQ0 ⟨P, by rw [mul_comm, hPQ']⟩)

/-- **Bilinear non-additivity witness.** The zero locus of $X_0 X_1 + X_2 X_3 - 1$ in
$\mathbb{R}^4$ admits no local real-analytic additive coordinate representation. -/
theorem not_hasAnalyticAdditiveCoordRep_bilinear_four :
    ¬ HasAnalyticAdditiveCoordRep 4
      {x : Fin 4 → ℝ | MvPolynomial.eval x (MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.X 2 * MvPolynomial.X 3 - 1) = 0} := by
  have hderiv : ∀ r : Fin 4,
      MvPolynomial.pderiv r (X 0 * X 1 + X 2 * X 3 - 1 : MvPolynomial (Fin 4) ℝ) ≠ 0 := by
    intro r hr
    have hev := congrArg (MvPolynomial.eval (1 : Fin 4 → ℝ)) hr
    fin_cases r <;>
      simp [MvPolynomial.pderiv_X] at hev
  exact not_hasAnalyticAdditiveCoordRep_four_of_not_dvd_additiveRatioPDE
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    irreducible_bilinear_four hderiv not_dvd_additiveRatioPDE_bilinear_0213

end SharpnessWitness

end PaperLib.RealAlgebraic
