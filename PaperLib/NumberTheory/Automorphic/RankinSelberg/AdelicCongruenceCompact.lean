/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicQuotientHaar
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.ProperAction.Basic
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.ParametricIntegral.CompactSupport
import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient

/-!
# Adelic Unipotent Quotient Compactness, Congruence Subgroups, and Bochner Convolutions

Pointwise automorphic realization linearity and universal spherical Hecke eigenvalue descent on
invariant submodules, compactness of adelic block-parabolic unipotent quotients
$N_P(F) \backslash N_P(\mathbb{A}_F)$, open compact finite-adelic congruence subgroups
$K_{\mathrm{fin}}(S, m) \le \mathrm{GL}_n(\mathbb{A}_{F,\mathrm{fin}})$, Hilbert-space Bochner
convolution operators $\pi(\Phi)$, and cuspidality of smoothed automorphic convolutions on
invariant submodules.

## Main declarations

- `eq_zero_of_integral_normSq_eq_zero`, `pointwise_sum_apply_eq_smul_of_sum_eq_smul`,
  `sphericalCosetFun`, `sphericalCosetFun_mk`, `iota_right_hyperspecial_invariant`,
  `pointwise_sphericalHecke_eigenvalue_on_submodule`.
- `compactSpace_quotient_rationalUnipotentSubgroup`, `finGLProj`, `continuous_finGLProj`,
  `finGLProj_glOfCompletion_eq_one`, `finAdelicCongruenceSubgroup`,
  `isOpen_finAdelicCongruenceSubgroup`, `isCompact_finAdelicCongruenceSubgroup`,
  `finGLProj_mem_congruence_of_away_one`.
- `adelicConvOp`, `adelicConvOp_apply`, `map_adelicConvOp_eq_leftShift`,
  `adelicConvOp_adjoint_apply`, `adelicConvOp_hyperspecial_fixed_of_leftInv`,
  `smoothAutomorphicConv`, `smoothAutomorphicConv_apply`, `smoothAutomorphicConv_mul_right`,
  `continuous_smoothAutomorphicConv`, `t2Space_projectiveQuotient`,
  `isLeftInv_normSq_of_equivariant`, `smoothAutomorphicConv_automorphic_equivariant`,
  `parabolicConstantTerm_smoothAutomorphicConv_eq_zero`.

## Source clarifications

None.
-/

public noncomputable section

open Complex Filter Function IsDedekindDomain Matrix
open MeasureTheory hiding RightCosetQuotient
open NumberField Set TopologicalSpace Topology ValuativeRel TauCeti
open scoped BigOperators ENNReal InnerProduct InnerProductSpace
open scoped MatrixGroups NNReal NumberField Pointwise RestrictedProduct WithZero

open AutomorphicForm
namespace PaperLib
namespace AutomorphicForm.RankinSelberg.AdelicRankinSelberg.CongruenceCompact

/-! ### 1. Pointwise Automorphic Realization Linearity and Spherical Hecke Eigenvalues -/

section PointwiseHeckeRealization

/-- Continuous functions on $G$ whose norm-square descends to $H \backslash G$ with zero integral
against an open-positive Borel measure vanish identically on $G$. -/
theorem eq_zero_of_integral_normSq_eq_zero {G : Type*} [Group G] [TopologicalSpace G]
    (H : Subgroup G) [MeasurableSpace (RightCosetQuotient H)]
    (μQ : Measure (RightCosetQuotient H)) [Measure.IsOpenPosMeasure μQ]
    {f : G → ℂ} (hf_cont : Continuous f)
    (hf_inv : IsLeftSubgroupInvariant H (fun g ↦ (‖f g‖ ^ 2 : ℝ)))
    (hf_int : Integrable (leftCosetEval H (fun g ↦ (‖f g‖ ^ 2 : ℝ))) μQ)
    (hf_zero : (∫ z, leftCosetEval H (fun g ↦ (‖f g‖ ^ 2 : ℝ)) z ∂μQ) = 0)
    (g : G) : f g = 0 := by
  let φ : RightCosetQuotient H → ℝ := leftCosetEval H (fun x ↦ (‖f x‖ ^ 2 : ℝ))
  have hφ_cont : Continuous φ :=
    isQuotientMap_quotient_mk'.continuous_iff.mpr (by
      change Continuous fun x : G ↦
        leftCosetEval H (fun y ↦ (‖f y‖ ^ 2 : ℝ)) (Quotient.mk (QuotientGroup.rightRel H) x)
      simp_rw [leftCosetEval_mk hf_inv]
      exact (continuous_norm.comp hf_cont).pow 2)
  have hφ_nonneg : 0 ≤ᶠ[ae μQ] φ := Eventually.of_forall fun z ↦
    Quotient.inductionOn z fun x ↦ by
      change 0 ≤ leftCosetEval H (fun y ↦ (‖f y‖ ^ 2 : ℝ)) (Quotient.mk _ x)
      rw [leftCosetEval_mk hf_inv]
      positivity
  have hφ_ae : φ =ᶠ[ae μQ] 0 := (integral_eq_zero_iff_of_nonneg_ae hφ_nonneg hf_int).mp hf_zero
  let z₀ : RightCosetQuotient H := Quotient.mk (QuotientGroup.rightRel H) g
  have hz₀ : φ z₀ = 0 := by
    by_contra hne
    have hpos : 0 < μQ {z : RightCosetQuotient H | φ z ≠ 0} :=
      (isOpen_ne_fun hφ_cont continuous_const).measure_pos μQ ⟨z₀, hne⟩
    exact hpos.ne' hφ_ae
  change leftCosetEval H (fun y ↦ (‖f y‖ ^ 2 : ℝ)) (Quotient.mk _ g) = 0 at hz₀
  rwa [leftCosetEval_mk hf_inv, sq_eq_zero_iff, norm_eq_zero] at hz₀

/-- Right-equivariant $\mathbb{C}$-linear realizations turn vector-level finite linear identities
$\sum_{q \in s} \pi(h_q) w = c \cdot w$ on a $G$-invariant submodule $W \le H$ into pointwise
identities at every $g \in G$. -/
theorem pointwise_sum_apply_eq_smul_of_sum_eq_smul {G H Q : Type*} [Group G]
    [NormedAddCommGroup H] [NormedSpace ℂ H] (π : ContRepresentation ℂ G H)
    {W : Submodule ℂ H} (hW_inv : ∀ (g : G) (w : W), π g w.1 ∈ W)
    (ι : W →ₗ[ℂ] (G → ℂ))
    (hι_eqv : ∀ (w : W) (h g : G) (hw' : π h w.1 ∈ W), ι ⟨π h w.1, hw'⟩ g = ι w (g * h))
    (s : Finset Q) (h : Q → G) (c : ℂ) (w : W)
    (hvec : ∑ q ∈ s, π (h q) w.1 = c • w.1) (g : G) :
    ∑ q ∈ s, ι w (g * h q) = c * ι w g := by
  have hsub : (∑ q ∈ s, (⟨π (h q) w.1, hW_inv (h q) w⟩ : W)) = c • w :=
    Subtype.ext (by simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using hvec)
  have happ := congrFun (congrArg ι hsub) g
  rw [map_sum, LinearMap.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at happ
  exact (Finset.sum_congr rfl fun q _ ↦ (hι_eqv w (h q) g (hW_inv (h q) w)).symm).trans happ

/-- Choice-free pointwise spherical Hecke coset term $u H_r \mapsto f(g \cdot \iota_v(u t_r))$ on
$K_v / H_r(\varpi_v)$ for any right-$K_v$-invariant function $f$. -/
def sphericalCosetFun {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {v : HeightOneSpectrum (𝓞 F)} {f : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ}
    (hf_inv : ∀ k ∈ localHyperspecialSubgroup F n v, ∀ g,
      f (g * glOfAdicCompletion F n v k) = f g)
    (ϖ : (v.adicCompletion F)ˣ) (r : ℕ) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    localHyperspecialSubgroup F n v ⧸ sphericalDoubleCosetStab F n v ϖ r → ℂ :=
  Quotient.lift
    (fun u : localHyperspecialSubgroup F n v ↦
      f (g * glOfAdicCompletion F n v (u.1 * fundamentalCoweightDiag (n := n) ϖ r)))
    fun a b hab ↦ by
      let k' := (fundamentalCoweightDiag (n := n) ϖ r)⁻¹ * ((a⁻¹ * b).1) *
        fundamentalCoweightDiag (n := n) ϖ r
      have hk' : k' ∈ localHyperspecialSubgroup F n v :=
        (mem_sphericalDoubleCosetStab_iff ϖ r (a⁻¹ * b)).mp (QuotientGroup.leftRel_apply.mp hab)
      have hbeq : b.1 * fundamentalCoweightDiag (n := n) ϖ r =
          (a.1 * fundamentalCoweightDiag (n := n) ϖ r) * k' := by
        dsimp only [k']
        rw [Subgroup.coe_mul, Subgroup.coe_inv]
        group
      symm
      rw [hbeq, map_mul, ← mul_assoc, hf_inv k' hk']

/-- Evaluation of `sphericalCosetFun` on a hyperspecial coset representative $u \in K_v$. -/
@[simp, grind =]
theorem sphericalCosetFun_mk {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {v : HeightOneSpectrum (𝓞 F)} {f : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ}
    (hf_inv : ∀ k ∈ localHyperspecialSubgroup F n v, ∀ g,
      f (g * glOfAdicCompletion F n v k) = f g)
    (ϖ : (v.adicCompletion F)ˣ) (r : ℕ) (g : GL (Fin n) (AdeleRing (𝓞 F) F))
    (u : localHyperspecialSubgroup F n v) :
    sphericalCosetFun hf_inv ϖ r g
      (Quotient.mk (QuotientGroup.leftRel (sphericalDoubleCosetStab F n v ϖ r)) u) =
      f (g * glOfAdicCompletion F n v (u.1 * fundamentalCoweightDiag (n := n) ϖ r)) := by
  rfl

/-- Right-$K_v$-invariance of $\iota w$ for any $K_v$-fixed vector $w \in W$. -/
theorem iota_right_hyperspecial_invariant {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    {W : Submodule ℂ H}
    (hW_inv : ∀ (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (w : W), π g w.1 ∈ W)
    (ι : W →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ))
    (hι_eqv : ∀ (w : W) (h g : GL (Fin n) (AdeleRing (𝓞 F) F)) (hw' : π h w.1 ∈ W),
      ι ⟨π h w.1, hw'⟩ g = ι w (g * h))
    {v : HeightOneSpectrum (𝓞 F)} (w : W)
    (hw_inv : ∀ k ∈ localHyperspecialSubgroup F n v, π (glOfAdicCompletion F n v k) w.1 = w.1) :
    ∀ k ∈ localHyperspecialSubgroup F n v, ∀ g,
      ι w (g * glOfAdicCompletion F n v k) = ι w g := fun k hk g ↦ by
  rw [← hι_eqv w (glOfAdicCompletion F n v k) g (hW_inv _ w)]
  exact congrFun (congrArg ι (Subtype.ext (hw_inv k hk))) g

/-- **Pointwise Universal Spherical Hecke Eigenvalue Identity on $W$**: if $w \in W$ is fixed by
`localHyperspecialSubgroup F n v` and satisfies the universal spherical Hecke scalar identity in
$H$, then $\iota w$ satisfies the exact spherical coset eigenvalue formula at every $g$. -/
theorem pointwise_sphericalHecke_eigenvalue_on_submodule {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    {W : Submodule ℂ H}
    (hW_inv : ∀ (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (w : W), π g w.1 ∈ W)
    (ι : W →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ))
    (hι_eqv : ∀ (w : W) (h g : GL (Fin n) (AdeleRing (𝓞 F) F)) (hw' : π h w.1 ∈ W),
      ι ⟨π h w.1, hw'⟩ g = ι w (g * h))
    {v : HeightOneSpectrum (𝓞 F)} {α : Fin n → ℂˣ}
    (hscalar : ∀ (x : H)
      (hinv : ∀ k ∈ localHyperspecialSubgroup F n v, π (glOfAdicCompletion F n v k) x = x)
      (ϖ : (v.adicCompletion F)ˣ), TauCeti.IsUniformizer (v.adicCompletion F) ϖ →
      ∀ k : Fin n,
        ∃ hfin : Finite (localHyperspecialSubgroup F n v ⧸
            sphericalDoubleCosetStab F n v ϖ (k.1 + 1)),
          (@Finset.univ _ (@Fintype.ofFinite _ hfin)).sum
            (sphericalCosetTerm π (glOfAdicCompletion F n v) x hinv ϖ (k.1 + 1)) =
            (((Ideal.absNorm v.asIdeal : ℂ) ^
              ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
              MvPolynomial.aeval (fun j : Fin n ↦ (α j : ℂ))
                (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))) • x)
    (w : W)
    (hw_inv : ∀ k ∈ localHyperspecialSubgroup F n v, π (glOfAdicCompletion F n v k) w.1 = w.1)
    {ϖ : (v.adicCompletion F)ˣ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    (k : Fin n)
    [Fintype (localHyperspecialSubgroup F n v ⧸ sphericalDoubleCosetStab F n v ϖ (k.1 + 1))]
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    Finset.univ.sum (sphericalCosetFun
      (iota_right_hyperspecial_invariant π hW_inv ι hι_eqv w hw_inv) ϖ (k.1 + 1) g) =
      (((Ideal.absNorm v.asIdeal : ℂ) ^
        ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
        MvPolynomial.aeval (fun j : Fin n ↦ (α j : ℂ))
          (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))) * ι w g := by
  obtain ⟨hfin, heig⟩ := hscalar w.1 hw_inv ϖ hϖ k
  rw [Subsingleton.elim (@Fintype.ofFinite _ hfin) ‹_›] at heig
  let rep : localHyperspecialSubgroup F n v ⧸ sphericalDoubleCosetStab F n v ϖ (k.1 + 1) →
      GL (Fin n) (AdeleRing (𝓞 F) F) :=
    fun q ↦ glOfAdicCompletion F n v
      ((Quotient.out q).1 * fundamentalCoweightDiag (n := n) ϖ (k.1 + 1))
  have hvec := (Finset.sum_congr rfl fun q _ ↦ (by
    conv_rhs => rw [← Quotient.out_eq q]
    exact (sphericalCosetTerm_mk π (glOfAdicCompletion F n v) w.1 hw_inv ϖ (k.1 + 1)
      (Quotient.out q)).symm :
    π (rep q) w.1 = sphericalCosetTerm π (glOfAdicCompletion F n v) w.1 hw_inv ϖ (k.1 + 1) q)).trans
    heig
  refine (Finset.sum_congr rfl fun q _ ↦ ?_).trans
    (pointwise_sum_apply_eq_smul_of_sum_eq_smul π hW_inv ι hι_eqv Finset.univ rep _ w hvec g)
  conv_lhs => rw [← Quotient.out_eq q]
  rfl

end PointwiseHeckeRealization

/-! ### 2. Adelic Unipotent Quotient Compactness and Finite Congruence Levels -/

section UnipotentAndCongruence

private lemma blockStrictUpper_pow_eq_zero {n : ℕ} (P : ParabolicBlockPartition n) {R : Type*}
    [CommRing R] {N : Matrix (Fin n) (Fin n) R}
    (hN : ∀ i j, ¬ (P.blockOf i < P.blockOf j) → N i j = 0) :
    ∀ (m : ℕ) (i j : Fin n), (P.blockOf j).1 < (P.blockOf i).1 + m → (N ^ m) i j = 0
  | 0, i, j, hlt => Matrix.one_apply_ne fun h ↦ by
      subst h
      omega
  | m + 1, i, j, hlt => by
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hkj : P.blockOf k < P.blockOf j
      · have : (P.blockOf k).1 < (P.blockOf j).1 := hkj
        rw [blockStrictUpper_pow_eq_zero P hN m i k (by omega), zero_mul]
      · rw [hN k j hkj, mul_zero]

private lemma blockUnipotent_inv_eq_geomSum {n : ℕ} (P : ParabolicBlockPartition n) {R : Type*}
    [CommRing R] (u : blockUnipotentSubgroup P R) :
    (u.1⁻¹ : GL (Fin n) R).val =
      ∑ m ∈ Finset.range P.numBlocks, (-(u.1.val - 1)) ^ m := by
  let N : Matrix (Fin n) (Fin n) R := u.1.val - 1
  have hN : ∀ i j, ¬ (P.blockOf i < P.blockOf j) → N i j = 0 := fun i j hnot ↦ by
    rcases lt_trichotomy (P.blockOf i) (P.blockOf j) with hlt | heq | hgt
    · exact absurd hlt hnot
    · simp [N, u.2.1 i j heq]
    · dsimp only [N]
      rw [Matrix.sub_apply, u.2.2.1 i j hgt,
        Matrix.one_apply_ne (fun h ↦ hgt.ne (congrArg P.blockOf h.symm)), sub_zero]
  have hpow0 : (-N) ^ P.numBlocks = 0 := by
    rw [neg_pow, show N ^ P.numBlocks = 0 from Matrix.ext fun i j ↦
      blockStrictUpper_pow_eq_zero P hN P.numBlocks i j (by
        have hj := (P.blockOf j).2
        omega), mul_zero]
  let S : Matrix (Fin n) (Fin n) R := ∑ m ∈ Finset.range P.numBlocks, (-N) ^ m
  have hmul : u.1.val * S = 1 := by
    have hu_eq : u.1.val = 1 - (-N) := by
      dsimp only [N]
      abel
    have htel : ∀ k : ℕ, (1 - (-N)) * (∑ m ∈ Finset.range k, (-N) ^ m) = 1 - (-N) ^ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
          abel
    rw [hu_eq, htel P.numBlocks, hpow0, sub_zero]
  calc (u.1⁻¹ : GL (Fin n) R).val
      = (u.1⁻¹ : GL (Fin n) R).val * (u.1.val * S) := by rw [hmul, Matrix.mul_one]
    _ = ((u.1⁻¹ : GL (Fin n) R).val * u.1.val) * S := (Matrix.mul_assoc _ _ _).symm
    _ = S := by rw [Units.inv_mul, Matrix.one_mul]

private def elemRatUnip {F : Type*} [Field F] {n : ℕ} (P : ParabolicBlockPartition n)
    (i₀ j₀ : Fin n) (hlt : P.blockOf i₀ < P.blockOf j₀) (x : F) : GL (Fin n) F where
  val := 1 + Matrix.single i₀ j₀ (-x)
  inv := 1 + Matrix.single i₀ j₀ x
  val_inv := by
    have hne : j₀ ≠ i₀ := fun h ↦ hlt.ne (congrArg P.blockOf h.symm)
    rw [add_mul, one_mul, mul_add, mul_one, Matrix.single_mul_single_of_ne _ _ _ _ hne _, add_zero]
    ext i j
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.single_apply, Matrix.single_apply]
    by_cases hij : i₀ = i ∧ j₀ = j
    · simp [hij]
    · simp [hij]
  inv_val := by
    have hne : j₀ ≠ i₀ := fun h ↦ hlt.ne (congrArg P.blockOf h.symm)
    rw [add_mul, one_mul, mul_add, mul_one, Matrix.single_mul_single_of_ne _ _ _ _ hne _, add_zero]
    ext i j
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.single_apply, Matrix.single_apply]
    by_cases hij : i₀ = i ∧ j₀ = j
    · simp [hij]
    · simp [hij]

private lemma elemRatUnip_mem {F : Type*} [Field F] {n : ℕ} (P : ParabolicBlockPartition n)
    (i₀ j₀ : Fin n) (hlt : P.blockOf i₀ < P.blockOf j₀) (x : F) :
    elemRatUnip P i₀ j₀ hlt x ∈ blockUnipotentSubgroup P F := by
  have hsingle0 (c : F) (i j : Fin n) (hnot : ¬ (i = i₀ ∧ j = j₀)) :
      Matrix.single i₀ j₀ c i j = 0 := by
    by_cases hi : i = i₀
    · subst hi
      simp [Matrix.single, show j₀ ≠ j from fun h ↦ hnot ⟨rfl, h.symm⟩]
    · simp [Matrix.single, Ne.symm hi]
  refine ⟨fun i j heq ↦ ?_, fun i j hgt ↦ ?_, fun i j heq ↦ ?_, fun i j hgt ↦ ?_⟩
  · change (1 + Matrix.single i₀ j₀ (-x)) i j = (1 : Matrix (Fin n) (Fin n) F) i j
    rw [Matrix.add_apply, hsingle0 (-x) i j (fun ⟨rfl, rfl⟩ ↦ hlt.ne heq), add_zero]
  · change (1 + Matrix.single i₀ j₀ (-x)) i j = 0
    rw [Matrix.add_apply, Matrix.one_apply_ne (fun h ↦ hgt.ne (congrArg P.blockOf h.symm)),
      hsingle0 (-x) i j (fun ⟨rfl, rfl⟩ ↦ (lt_asymm hlt hgt).elim), add_zero]
  · change (1 + Matrix.single i₀ j₀ x) i j = (1 : Matrix (Fin n) (Fin n) F) i j
    rw [Matrix.add_apply, hsingle0 x i j (fun ⟨rfl, rfl⟩ ↦ hlt.ne heq), add_zero]
  · change (1 + Matrix.single i₀ j₀ x) i j = 0
    rw [Matrix.add_apply, Matrix.one_apply_ne (fun h ↦ hgt.ne (congrArg P.blockOf h.symm)),
      hsingle0 x i j (fun ⟨rfl, rfl⟩ ↦ (lt_asymm hlt hgt).elim), add_zero]

/-- **Compactness of Adelic Unipotent Quotients**: for every number field $F$ and every block
parabolic partition $P$ of rank $n$, $N_P(F) \backslash N_P(\mathbb{A}_F)$ is compact. -/
theorem compactSpace_quotient_rationalUnipotentSubgroup (F : Type*) [Field F] [NumberField F]
    {n : ℕ} (P : ParabolicBlockPartition n) :
    CompactSpace (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P)) := by
  let A := AdeleRing (𝓞 F) F
  obtain ⟨D₀, hD₀_comp, hD₀_cov⟩ :=
    TauCeti.GlobalNumberFields.exists_isCompact_forall_exists_sub_algebraMap_mem F
  let D : Set A := insert 0 (insert 1 D₀)
  have hD_comp : IsCompact D := (hD₀_comp.insert 1).insert 0
  have h0D : (0 : A) ∈ D := Set.mem_insert 0 _
  have h1D : (1 : A) ∈ D := Set.mem_insert_of_mem 0 (Set.mem_insert 1 D₀)
  have hD_cov (a : A) : ∃ x : F, a - algebraMap F A x ∈ D := by
    obtain ⟨x, hx⟩ := hD₀_cov a
    exact ⟨x, Set.mem_insert_of_mem 0 (Set.mem_insert_of_mem 1 hx)⟩
  have hclosed_half (fn : GL (Fin n) A → Matrix (Fin n) (Fin n) A) (hfn : Continuous fn) :
      IsClosed {u : GL (Fin n) A |
        (∀ i j, P.blockOf i = P.blockOf j → fn u i j = (1 : Matrix (Fin n) (Fin n) A) i j) ∧
        (∀ i j, P.blockOf j < P.blockOf i → fn u i j = 0)} := by
    rw [show {u : GL (Fin n) A |
        (∀ i j, P.blockOf i = P.blockOf j → fn u i j = (1 : Matrix (Fin n) (Fin n) A) i j) ∧
        (∀ i j, P.blockOf j < P.blockOf i → fn u i j = 0)} =
      (⋂ i : Fin n, ⋂ j : Fin n,
        {u | P.blockOf i = P.blockOf j → fn u i j = (1 : Matrix (Fin n) (Fin n) A) i j}) ∩
      (⋂ i : Fin n, ⋂ j : Fin n,
        {u | P.blockOf j < P.blockOf i → fn u i j = 0}) from
      Set.ext fun _ ↦ by simp]
    refine (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_)
    · exact isClosed_imp (isOpen_const (p := P.blockOf i = P.blockOf j))
        (isClosed_eq (hfn.matrix_elem i j)
          (continuous_const (y := (1 : Matrix (Fin n) (Fin n) A) i j)))
    · exact isClosed_imp (isOpen_const (p := P.blockOf j < P.blockOf i))
        (isClosed_eq (hfn.matrix_elem i j) (continuous_const (y := (0 : A))))
  have hclosed_U : IsClosed (blockUnipotentSubgroup P A : Set (GL (Fin n) A)) := by
    have heq : (blockUnipotentSubgroup P A : Set (GL (Fin n) A)) =
        {u : GL (Fin n) A |
          (∀ i j, P.blockOf i = P.blockOf j → u.val i j = (1 : Matrix (Fin n) (Fin n) A) i j) ∧
          (∀ i j, P.blockOf j < P.blockOf i → u.val i j = 0)} ∩
        {u : GL (Fin n) A |
          (∀ i j, P.blockOf i = P.blockOf j → (u⁻¹).val i j = (1 : Matrix (Fin n) (Fin n) A) i j) ∧
          (∀ i j, P.blockOf j < P.blockOf i → (u⁻¹).val i j = 0)} :=
      Set.ext fun _ ↦ ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩,
        fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
    rw [heq]
    exact (hclosed_half Units.val Units.continuous_val).inter
      (hclosed_half (fun u ↦ (u⁻¹).val) (Units.continuous_val.comp continuous_inv))
  let j_emb : blockUnipotentSubgroup P A →
      Matrix (Fin n) (Fin n) A × (Matrix (Fin n) (Fin n) A)ᵐᵒᵖ :=
    Units.embedProduct _ ∘ Subtype.val
  have hj_closed : Topology.IsClosedEmbedding j_emb :=
    Units.isClosedEmbedding_embedProduct.comp hclosed_U.isClosedEmbedding_subtypeVal
  let Ψ : Matrix (Fin n) (Fin n) A → Matrix (Fin n) (Fin n) A × (Matrix (Fin n) (Fin n) A)ᵐᵒᵖ :=
    fun M ↦ (M, MulOpposite.op (∑ m ∈ Finset.range P.numBlocks, (-(M - 1)) ^ m))
  have hsum_cont : ∀ k : ℕ, Continuous (fun M : Matrix (Fin n) (Fin n) A ↦
      ∑ m ∈ Finset.range k, (-(M - 1)) ^ m) := fun k ↦ by
    induction k with
    | zero => simpa using continuous_const
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (((continuous_id.sub continuous_const).neg).pow k)
  have hΨ_cont : Continuous Ψ :=
    continuous_id.prodMk (MulOpposite.continuous_op.comp (hsum_cont P.numBlocks))
  let Cube : Set (Matrix (Fin n) (Fin n) A) :=
    Set.pi Set.univ fun _ : Fin n ↦ Set.pi Set.univ fun _ : Fin n ↦ D
  have hCube_comp : IsCompact Cube :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ hD_comp
  let KU : Set (blockUnipotentSubgroup P A) := j_emb ⁻¹' (Ψ '' Cube)
  have hKU_comp : IsCompact KU := hj_closed.isCompact_preimage (hCube_comp.image hΨ_cont)
  have hstep_block (b : ℕ) (s : Finset (Fin n × Fin n))
      (hs : ∀ p ∈ s, P.blockOf p.1 < P.blockOf p.2 ∧ (P.blockOf p.2).1 = b)
      (u : blockUnipotentSubgroup P A)
      (hu_lt : ∀ i j : Fin n, P.blockOf i < P.blockOf j → (P.blockOf j).1 < b →
        u.1.val i j ∈ D) :
      ∃ γ ∈ rationalUnipotentSubgroup (𝓞 F) F P,
        (∀ i j : Fin n, P.blockOf i < P.blockOf j → (P.blockOf j).1 < b →
          (γ * u).1.val i j ∈ D) ∧
        (∀ p ∈ s, (γ * u).1.val p.1 p.2 ∈ D) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨1, one_mem _, by simpa using hu_lt, fun _ hp ↦ (Finset.notMem_empty _ hp).elim⟩
    | insert p₀ s' hp₀ ih =>
      have hp₀_cond := hs p₀ (Finset.mem_insert_self p₀ s')
      obtain ⟨γ₁, hγ₁_mem, hlt₁, hs'₁⟩ := ih (fun p hp ↦ hs p (Finset.mem_insert_of_mem hp))
      let u₁ := γ₁ * u
      obtain ⟨x, hx⟩ := hD_cov (u₁.1.val p₀.1 p₀.2)
      let u_rat : blockUnipotentSubgroup P F :=
        ⟨elemRatUnip P p₀.1 p₀.2 hp₀_cond.1 x, elemRatUnip_mem P p₀.1 p₀.2 hp₀_cond.1 x⟩
      let e_rat : blockUnipotentSubgroup P A :=
        ((rationalGLHom (𝓞 F) F n).comp (blockUnipotentSubgroup P F).subtype).codRestrict
          (blockUnipotentSubgroup P A)
          (fun g ↦ by
            have hg := g.2
            refine ⟨fun i j heq ↦ ?_, fun i j hgt ↦ ?_, fun i j heq ↦ ?_, fun i j hgt ↦ ?_⟩
            · change algebraMap F A (g.1.val i j) = _
              rw [hg.1 i j heq]
              by_cases hij : i = j
              · subst hij
                simp
              · simp [Matrix.one_apply_ne hij]
            · change algebraMap F A (g.1.val i j) = 0
              rw [hg.2.1 i j hgt, map_zero]
            · change algebraMap F A ((g.1⁻¹).val i j) = _
              rw [hg.2.2.1 i j heq]
              by_cases hij : i = j
              · subst hij
                simp
              · simp [Matrix.one_apply_ne hij]
            · change algebraMap F A ((g.1⁻¹).val i j) = 0
              rw [hg.2.2.2 i j hgt, map_zero]) u_rat
      have he_mem : e_rat ∈ rationalUnipotentSubgroup (𝓞 F) F P :=
        mem_rationalUnipotentSubgroup_iff.mpr ⟨u_rat.1, u_rat.2, rfl⟩
      have hentry (i j : Fin n) :
          (e_rat * u₁).1.val i j =
            u₁.1.val i j + (if i = p₀.1 then -(algebraMap F A x) * u₁.1.val p₀.2 j else 0) := by
        change ((rationalGLHom (𝓞 F) F n u_rat.1).val * u₁.1.val) i j = _
        have hmap : (rationalGLHom (𝓞 F) F n u_rat.1).val =
            1 + Matrix.single p₀.1 p₀.2 (-(algebraMap F A x)) := by
          ext r c
          change algebraMap F A ((1 + Matrix.single p₀.1 p₀.2 (-x)) r c) = _
          rw [Matrix.add_apply, map_add, Matrix.add_apply]
          congr 1
          · by_cases hrc : r = c
            · subst hrc
              simp
            · simp [Matrix.one_apply_ne hrc]
          · by_cases hr : r = p₀.1
            · subst hr
              by_cases hc : c = p₀.2
              · subst hc
                simp [Matrix.single]
              · simp [Matrix.single, Ne.symm hc]
            · simp [Matrix.single, Ne.symm hr]
        rw [hmap, add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply]
        congr 1
        by_cases hi : i = p₀.1
        · subst hi
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single p₀.2 (fun k _ hk ↦ by simp [Matrix.single, Ne.symm hk])
            (fun h ↦ (h (Finset.mem_univ _)).elim)]
          simp [Matrix.single]
        · simp [hi, Matrix.single, Ne.symm hi]
      refine ⟨e_rat * γ₁, mul_mem he_mem hγ₁_mem, fun i j hij hjb ↦ ?_, fun p hp ↦ ?_⟩
      · rw [mul_assoc, hentry i j, u₁.2.2.1 p₀.2 j (by
          change (P.blockOf j).1 < (P.blockOf p₀.2).1
          omega), mul_zero, ite_self, add_zero]
        exact hlt₁ i j hij hjb
      · rw [mul_assoc]
        rcases Finset.mem_insert.mp hp with hp_eq | hps'
        · subst hp_eq
          rw [hentry p.1 p.2]
          simp only [↓reduceIte, u₁.2.1 p.2 p.2 rfl, Matrix.one_apply_eq, mul_one,
            ← sub_eq_add_neg]
          exact hx
        · rw [hentry p.1 p.2]
          by_cases hp1 : p.1 = p₀.1
          · have hp2_ne : p.2 ≠ p₀.2 := fun h2 ↦ hp₀ (Prod.ext hp1 h2 ▸ hps')
            have hblk_eq : P.blockOf p₀.2 = P.blockOf p.2 := Fin.ext (by
              rw [hp₀_cond.2, (hs p (Finset.mem_insert_of_mem hps')).2])
            rw [u₁.2.1 p₀.2 p.2 hblk_eq, Matrix.one_apply_ne hp2_ne.symm, mul_zero, ite_self,
              add_zero]
            exact hs'₁ p hps'
          · simp only [hp1, ↓reduceIte, add_zero]
            exact hs'₁ p hps'
  have hall_blocks : ∀ (b : ℕ) (u : blockUnipotentSubgroup P A),
      ∃ γ ∈ rationalUnipotentSubgroup (𝓞 F) F P,
        ∀ i j : Fin n, P.blockOf i < P.blockOf j → (P.blockOf j).1 < b →
          (γ * u).1.val i j ∈ D := by
    intro b
    induction b with
    | zero => exact fun _ ↦ ⟨1, one_mem _, fun _ _ _ h ↦ (Nat.not_lt_zero _ h).elim⟩
    | succ b ih =>
      intro u
      obtain ⟨γ₀, hγ₀, hlt₀⟩ := ih u
      let sb : Finset (Fin n × Fin n) := Finset.univ.filter fun p : Fin n × Fin n ↦
        P.blockOf p.1 < P.blockOf p.2 ∧ (P.blockOf p.2).1 = b
      obtain ⟨γ₁, hγ₁, hlt₁, hsb⟩ := hstep_block b sb
        (fun p hp ↦ (Finset.mem_filter.mp hp).2) (γ₀ * u) hlt₀
      refine ⟨γ₁ * γ₀, mul_mem hγ₁ hγ₀, fun i j hij hjb ↦ ?_⟩
      rw [mul_assoc]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjb with hlt_b | heq_b
      · exact hlt₁ i j hij hlt_b
      · exact hsb (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, heq_b⟩)
  have hsurj : Quotient.mk (QuotientGroup.rightRel (rationalUnipotentSubgroup (𝓞 F) F P)) '' KU =
      Set.univ := Set.eq_univ_of_forall fun q ↦ by
    obtain ⟨u, rfl⟩ := Quotient.exists_rep q
    obtain ⟨γ, hγ, hred⟩ := hall_blocks P.numBlocks u
    have hmem_KU : γ * u ∈ KU := by
      refine ⟨(γ * u).1.val, fun i _ j _ ↦ ?_, ?_⟩
      · rcases lt_trichotomy (P.blockOf i) (P.blockOf j) with hlt | heq | hgt
        · exact hred i j hlt (P.blockOf j).2
        · rw [(γ * u).2.1 i j heq]
          by_cases hij : i = j
          · subst hij
            rw [Matrix.one_apply_eq]
            exact h1D
          · rw [Matrix.one_apply_ne hij]
            exact h0D
        · rw [(γ * u).2.2.1 i j hgt]
          exact h0D
      · dsimp only [Ψ, j_emb, Function.comp_apply, Units.embedProduct]
        rw [← blockUnipotent_inv_eq_geomSum P (γ * u)]
        rfl
    refine ⟨γ * u, hmem_KU, Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)⟩
    rw [show u * (γ * u)⁻¹ = γ⁻¹ by group]
    exact inv_mem hγ
  exact isCompact_univ_iff.mp (hsurj ▸ hKU_comp.image continuous_quot_mk)

/-- Projection homomorphism onto the finite-adele matrix factor
$\mathrm{GL}_n(\mathbb{A}_F) \to \mathrm{GL}_n(\mathbb{A}_{F,\mathrm{fin}})$. -/
def finGLProj (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    GL (Fin n) (AdeleRing (𝓞 F) F) →* GL (Fin n) (FiniteAdeleRing (𝓞 F) F) :=
  Matrix.GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))

/-- Continuity of `finGLProj F n`. -/
theorem continuous_finGLProj (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    Continuous (finGLProj F n) := by
  rw [Units.continuous_iff]
  have hmat : Continuous (fun M : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) ↦
      M.map (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))) :=
    continuous_matrix fun i j ↦
      continuous_snd.comp ((continuous_apply j).comp (continuous_apply i))
  exact ⟨hmat.comp Units.continuous_val, hmat.comp (Units.continuous_val.comp continuous_inv)⟩

/-- Open compact finite-adelic congruence subgroup $K_{\mathrm{fin}}(S, m) \le
\mathrm{GL}_n(\mathbb{A}_{F,\mathrm{fin}})$ of level $m_v$ at $v \in S$ and hyperspecial outside
$S$. -/
@[expose] def finAdelicCongruenceSubgroup (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (m : HeightOneSpectrum (𝓞 F) → ℕ) :
    Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) where
  carrier := { g |
    (∀ i j : Fin n, g.val i j ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F) ∧
    (∀ i j : Fin n, (g⁻¹).val i j ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F) ∧
    (∀ v ∈ S, ∀ i j : Fin n,
      Valued.v ((g.val i j - (1 : Matrix (Fin n) (Fin n) _) i j) v) ≤
        WithZero.exp (-(m v : ℤ)) ∧
      Valued.v (((g⁻¹).val i j - (1 : Matrix (Fin n) (Fin n) _) i j) v) ≤
        WithZero.exp (-(m v : ℤ))) }
  one_mem' := ⟨fun i j ↦ by
      by_cases hij : i = j
      · subst hij
        rw [Units.val_one, Matrix.one_apply_eq]
        exact (FiniteAdeleRing.integralAdeles (𝓞 F) F).one_mem
      · rw [Units.val_one, Matrix.one_apply_ne hij]
        exact (FiniteAdeleRing.integralAdeles (𝓞 F) F).zero_mem,
    fun i j ↦ by
      rw [inv_one]
      by_cases hij : i = j
      · subst hij
        rw [Units.val_one, Matrix.one_apply_eq]
        exact (FiniteAdeleRing.integralAdeles (𝓞 F) F).one_mem
      · rw [Units.val_one, Matrix.one_apply_ne hij]
        exact (FiniteAdeleRing.integralAdeles (𝓞 F) F).zero_mem,
    fun _ _ _ _ ↦ by simp⟩
  inv_mem' {g} hg := ⟨hg.2.1, by simpa using hg.1,
    fun v hv i j ↦ ⟨(hg.2.2 v hv i j).2, by simpa using (hg.2.2 v hv i j).1⟩⟩
  mul_mem' {a b} ha hb := by
    have hprod_int (A B : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F))
        (hA : ∀ i j, A i j ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F)
        (hB : ∀ i j, B i j ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F) (i j : Fin n) :
        (A * B) i j ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F := by
      rw [Matrix.mul_apply]
      exact (FiniteAdeleRing.integralAdeles (𝓞 F) F).sum_mem fun k _ ↦
        (FiniteAdeleRing.integralAdeles (𝓞 F) F).mul_mem (hA i k) (hB k j)
    have hprod_cong (A B : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F))
        (hB_int : ∀ i j, B i j ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F)
        {v : HeightOneSpectrum (𝓞 F)} (_ : v ∈ S)
        (hA_c : ∀ i j, Valued.v ((A i j - (1 : Matrix _ _ _) i j) v) ≤ WithZero.exp (-(m v : ℤ)))
        (hB_c : ∀ i j, Valued.v ((B i j - (1 : Matrix _ _ _) i j) v) ≤ WithZero.exp (-(m v : ℤ)))
        (i j : Fin n) :
        Valued.v (((A * B) i j - (1 : Matrix _ _ _) i j) v) ≤ WithZero.exp (-(m v : ℤ)) := by
      have hid : (A * B - 1) i j = ((A - 1) * B) i j + (B - 1) i j :=
        congrFun (congrFun (show A * B - 1 = (A - 1) * B + (B - 1) by noncomm_ring) i) j
      change Valued.v (((A * B - 1) i j) v) ≤ _
      rw [hid]
      change Valued.v ((((A - 1) * B) i j) v + ((B - 1) i j) v) ≤ _
      refine (Valuation.map_add Valued.v _ _).trans (max_le ?_ (hB_c i j))
      rw [Matrix.mul_apply]
      have hsum_le (s : Finset (Fin n)) :
          Valued.v ((∑ k ∈ s, (A - 1) i k * B k j) v) ≤ WithZero.exp (-(m v : ℤ)) := by
        induction s using Finset.induction_on with
        | empty => simp
        | insert k s hks ih =>
          rw [Finset.sum_insert hks]
          change Valued.v ((((A - 1) i k * B k j) v) + ((∑ l ∈ s, (A - 1) i l * B l j) v)) ≤ _
          refine (Valuation.map_add Valued.v _ _).trans (max_le ?_ ih)
          change Valued.v (((A - 1) i k v) * (B k j v)) ≤ _
          rw [map_mul]
          have hb_le : Valued.v (B k j v) ≤ 1 :=
            (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp
              ((FiniteAdeleRing.mem_integralAdeles.mp (hB_int k j)) v)
          exact (mul_le_mul' (hA_c i k) hb_le).trans (mul_one _).le
      exact hsum_le Finset.univ
    refine ⟨hprod_int a.val b.val ha.1 hb.1, fun i j ↦ ?_, fun v hv i j ↦ ⟨?_, ?_⟩⟩
    · rw [_root_.mul_inv_rev, Units.val_mul]
      exact hprod_int (b⁻¹).val (a⁻¹).val hb.2.1 ha.2.1 i j
    · exact hprod_cong a.val b.val hb.1 hv (fun r c ↦ (ha.2.2 v hv r c).1)
        (fun r c ↦ (hb.2.2 v hv r c).1) i j
    · rw [_root_.mul_inv_rev, Units.val_mul]
      exact hprod_cong (b⁻¹).val (a⁻¹).val ha.2.1 hv (fun r c ↦ (hb.2.2 v hv r c).2)
        (fun r c ↦ (ha.2.2 v hv r c).2) i j

/-- `finAdelicCongruenceSubgroup F n S m` is open in
$\mathrm{GL}_n(\mathbb{A}_{F,\mathrm{fin}})$. -/
theorem isOpen_finAdelicCongruenceSubgroup (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (m : HeightOneSpectrum (𝓞 F) → ℕ) :
    IsOpen (finAdelicCongruenceSubgroup F n S m : Set (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))) := by
  have hcont_inv : Continuous (fun g : GL (Fin n) (FiniteAdeleRing (𝓞 F) F) ↦ (g⁻¹).val) :=
    Units.continuous_val.comp continuous_inv
  have ho_mat (fn : GL (Fin n) (FiniteAdeleRing (𝓞 F) F) →
      Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F)) (hfn : Continuous fn) :
      IsOpen { g : GL (Fin n) (FiniteAdeleRing (𝓞 F) F) |
        ∀ i j : Fin n, fn g i j ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F } := by
    rw [show { g : GL (Fin n) (FiniteAdeleRing (𝓞 F) F) |
        ∀ i j : Fin n, fn g i j ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F } =
        ⋂ i : Fin n, ⋂ j : Fin n,
          { g | fn g i j ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F } from
      Set.ext fun _ ↦ by simp]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      (FiniteAdeleRing.isOpen_integralAdeles (𝓞 F) F).preimage (hfn.matrix_elem i j)
  have ho3 : IsOpen { g : GL (Fin n) (FiniteAdeleRing (𝓞 F) F) |
      ∀ v ∈ S, ∀ i j : Fin n,
        Valued.v ((g.val i j - (1 : Matrix _ _ _) i j) v) ≤ WithZero.exp (-(m v : ℤ)) ∧
        Valued.v (((g⁻¹).val i j - (1 : Matrix _ _ _) i j) v) ≤ WithZero.exp (-(m v : ℤ)) } := by
    rw [show { g : GL (Fin n) (FiniteAdeleRing (𝓞 F) F) |
        ∀ v ∈ S, ∀ i j : Fin n,
          Valued.v ((g.val i j - (1 : Matrix _ _ _) i j) v) ≤ WithZero.exp (-(m v : ℤ)) ∧
          Valued.v (((g⁻¹).val i j - (1 : Matrix _ _ _) i j) v) ≤ WithZero.exp (-(m v : ℤ)) } =
        ⋂ v ∈ S, ⋂ i : Fin n, ⋂ j : Fin n,
          ({ g | Valued.v ((g.val i j - (1 : Matrix _ _ _) i j) v) ≤ WithZero.exp (-(m v : ℤ)) } ∩
            { g | Valued.v (((g⁻¹).val i j - (1 : Matrix _ _ _) i j) v) ≤
              WithZero.exp (-(m v : ℤ)) }) from Set.ext fun _ ↦ by simp]
    refine S.finite_toSet.isOpen_biInter fun v _ ↦ isOpen_iInter_of_finite fun i ↦
      isOpen_iInter_of_finite fun j ↦ ?_
    obtain ⟨ϖ, hϖ⟩ := v.valuedAdicCompletion_surjective F (WithZero.exp (-1 : ℤ))
    have hϖ_pow : ∀ r : ℕ, Valued.v (ϖ ^ r) = WithZero.exp (-(r : ℤ)) := fun r ↦ by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ, map_mul, ih, hϖ, ← WithZero.exp_add]
        congr 1
        omega
    have hball : IsOpen { x : v.adicCompletion F | Valued.v x ≤ WithZero.exp (-(m v : ℤ)) } := by
      have heq_set : { x : v.adicCompletion F | Valued.v x ≤ WithZero.exp (-(m v : ℤ)) } =
          (fun x : v.adicCompletion F ↦ x * (ϖ ^ m v)⁻¹) ⁻¹'
            (v.adicCompletionIntegers F : Set (v.adicCompletion F)) :=
        Set.ext fun x ↦ by
          change Valued.v x ≤ WithZero.exp (-(m v : ℤ)) ↔
            x * (ϖ ^ m v)⁻¹ ∈ v.adicCompletionIntegers F
          rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, map_inv₀, hϖ_pow (m v),
            mul_inv_le_iff₀ (zero_lt_iff.mpr WithZero.exp_ne_zero), one_mul]
      rw [heq_set]
      exact (Valued.isOpen_valuationSubring (v.adicCompletion F)).preimage (continuous_mul_const _)
    have heval_v : Continuous (fun a : FiniteAdeleRing (𝓞 F) F ↦ a v) :=
      RestrictedProduct.continuous_eval v
    exact (hball.preimage (heval_v.comp
      ((Units.continuous_val.matrix_elem i j).sub continuous_const))).inter
      (hball.preimage (heval_v.comp
        ((hcont_inv.matrix_elem i j).sub continuous_const)))
  exact (ho_mat Units.val Units.continuous_val).inter ((ho_mat _ hcont_inv).inter ho3)

/-- `finAdelicCongruenceSubgroup F n S m` is compact in
$\mathrm{GL}_n(\mathbb{A}_{F,\mathrm{fin}})$. -/
theorem isCompact_finAdelicCongruenceSubgroup (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (m : HeightOneSpectrum (𝓞 F) → ℕ) :
    IsCompact (finAdelicCongruenceSubgroup F n S m :
      Set (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))) := by
  have : ∀ v : HeightOneSpectrum (𝓞 F), Finite (𝓞 F ⧸ v.asIdeal) :=
    fun v ↦ Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let IntMat : Set (Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
    Set.pi Set.univ fun _ : Fin n ↦ Set.pi Set.univ fun _ : Fin n ↦
      (FiniteAdeleRing.integralAdeles (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F))
  have hIntMat_comp : IsCompact IntMat := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
    FiniteAdeleRing.isCompact_integralAdeles
  let Kmax : Set (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
    Units.embedProduct _ ⁻¹' (IntMat ×ˢ (MulOpposite.op '' IntMat))
  have hKmax_comp : IsCompact Kmax :=
    Units.isClosedEmbedding_embedProduct.isCompact_preimage
      (hIntMat_comp.prod (hIntMat_comp.image MulOpposite.continuous_op))
  exact IsCompact.of_isClosed_subset hKmax_comp
    ((finAdelicCongruenceSubgroup F n S m).isClosed_of_isOpen
      (isOpen_finAdelicCongruenceSubgroup F n S m))
    fun g hg ↦ ⟨fun i _ j _ ↦ hg.1 i j, ⟨(g⁻¹).val, fun i _ j _ ↦ hg.2.1 i j, rfl⟩⟩

/-- `finGLProj F n` sends every archimedean local matrix `glOfCompletion F n w u` to `1`. -/
@[simp, grind =]
theorem finGLProj_glOfCompletion_eq_one {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (w : InfinitePlace F) (u : GL (Fin n) w.Completion) :
    finGLProj F n (glOfCompletion F n w u) = 1 :=
  Units.ext (glOfCompletion_def F n w u).2

/-- Any adelic element integral at $v \notin S$ and equal to $I_n$ at all finite places $w \neq v$
projects into `finAdelicCongruenceSubgroup F n S m`. -/
theorem finGLProj_mem_congruence_of_away_one {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {S : Finset (HeightOneSpectrum (𝓞 F))} {m : HeightOneSpectrum (𝓞 F) → ℕ}
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S) {g : GL (Fin n) (AdeleRing (𝓞 F) F)}
    (hv_int : ∀ i j : Fin n, ((finGLProj F n g).val i j) v ∈ v.adicCompletionIntegers F ∧
      (((finGLProj F n g)⁻¹).val i j) v ∈ v.adicCompletionIntegers F)
    (haway : ∀ w ≠ v,
      (finGLProj F n g).val.map (fun a ↦ a w) = 1 ∧
      ((finGLProj F n g)⁻¹).val.map (fun a ↦ a w) = 1) :
    finGLProj F n g ∈ finAdelicCongruenceSubgroup F n S m := by
  have h1_mem (w : HeightOneSpectrum (𝓞 F)) (i j : Fin n) :
      ((1 : Matrix (Fin n) (Fin n) (w.adicCompletion F)) i j) ∈ w.adicCompletionIntegers F := by
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq]
      exact (w.adicCompletionIntegers F).one_mem
    · rw [Matrix.one_apply_ne hij]
      exact (w.adicCompletionIntegers F).zero_mem
  have h1_eq (w : HeightOneSpectrum (𝓞 F)) (i j : Fin n) :
      ((1 : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F)) i j) w =
        (1 : Matrix (Fin n) (Fin n) (w.adicCompletion F)) i j := by
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
      rfl
    · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij]
      rfl
  refine ⟨fun i j ↦ FiniteAdeleRing.mem_integralAdeles.mpr fun w ↦ ?_,
    fun i j ↦ FiniteAdeleRing.mem_integralAdeles.mpr fun w ↦ ?_,
    fun w hw i j ↦ ⟨?_, ?_⟩⟩
  · by_cases hw : w = v
    · subst hw
      exact (hv_int i j).1
    · have heq := congrFun (congrFun (haway w hw).1 i) j
      rw [Matrix.map_apply] at heq
      exact heq.symm ▸ h1_mem w i j
  · by_cases hw : w = v
    · subst hw
      exact (hv_int i j).2
    · have heq := congrFun (congrFun (haway w hw).2 i) j
      rw [Matrix.map_apply] at heq
      exact heq.symm ▸ h1_mem w i j
  · have heq := congrFun (congrFun (haway w (fun h ↦ hv (h ▸ hw))).1 i) j
    rw [Matrix.map_apply] at heq
    change Valued.v (((finGLProj F n g).val i j) w -
      ((1 : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F)) i j) w) ≤ _
    rw [heq, h1_eq w i j, sub_self, Valuation.map_zero]
    exact zero_le
  · have heq := congrFun (congrFun (haway w (fun h ↦ hv (h ▸ hw))).2 i) j
    rw [Matrix.map_apply] at heq
    change Valued.v ((((finGLProj F n g)⁻¹).val i j) w -
      ((1 : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F)) i j) w) ≤ _
    rw [heq, h1_eq w i j, sub_self, Valuation.map_zero]
    exact zero_le

end UnipotentAndCongruence

/-! ### 3. Hilbert-Space Bochner Convolution Operators -/

section BochnerConvolutionOp

private lemma integrable_smul_of_compactSupport {G E : Type*} [TopologicalSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {μG : Measure G} [IsFiniteMeasureOnCompacts μG]
    {Φ : G → ℂ} (hΦ_cont : Continuous Φ) (hΦ_supp : HasCompactSupport Φ)
    {f : G → E} (hf_cont : Continuous f) :
    Integrable (fun h ↦ Φ h • f h) μG :=
  (hΦ_cont.smul hf_cont).integrable_of_hasCompactSupport
    (IsCompact.of_isClosed_subset hΦ_supp isClosed_closure
      (closure_mono fun h hh ↦ Function.mem_support.mpr fun h0 ↦
        hh (by simp [h0])))

/-- Bochner convolution operator $\pi(\Phi) : H \to_L[\mathbb{C}] H$ of a continuous compactly
supported kernel $\Phi : G \to \mathbb{C}$ against a Borel measure $\mu_G$ finite on compacts. -/
def adelicConvOp {G H : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μG : Measure G) [IsFiniteMeasureOnCompacts μG]
    (π : ContRepresentation ℂ G H)
    (hunit : ∀ g : G, π g ∈ unitary (H →L[ℂ] H))
    (hcont : ∀ x : H, Continuous (fun g : G ↦ π g x))
    (Φ : G → ℂ) (hΦ_cont : Continuous Φ) (hΦ_supp : HasCompactSupport Φ) : H →L[ℂ] H :=
  have hu : π.IsUnitary := (ContRepresentation.isUnitary_iff_mem_unitary π).mpr hunit
  have hΦ_int : Integrable Φ μG := hΦ_cont.integrable_of_hasCompactSupport hΦ_supp
  LinearMap.mkContinuous
    { toFun x := ∫ h : G, Φ h • π h x ∂μG
      map_add' x y := by
        have hx := integrable_smul_of_compactSupport hΦ_cont hΦ_supp (hcont x) (μG := μG)
        have hy := integrable_smul_of_compactSupport hΦ_cont hΦ_supp (hcont y) (μG := μG)
        rw [show (fun h : G ↦ Φ h • π h (x + y)) =
          fun h ↦ Φ h • π h x + Φ h • π h y from funext fun _ ↦ by rw [map_add, smul_add]]
        exact integral_add hx hy
      map_smul' c x := by
        simpa only [RingHom.id_apply, ContinuousLinearMap.map_smul, smul_comm (Φ _) c] using
          integral_smul c (fun h : G ↦ Φ h • π h x) }
    (∫ h : G, ‖Φ h‖ ∂μG) fun x ↦ by
      calc ‖∫ h : G, Φ h • π h x ∂μG‖
          ≤ ∫ h : G, ‖Φ h‖ * ‖x‖ ∂μG :=
            norm_integral_le_of_norm_le (hΦ_int.norm.mul_const ‖x‖)
              (Eventually.of_forall fun h ↦ by rw [norm_smul, hu.norm_map])
        _ = (∫ h : G, ‖Φ h‖ ∂μG) * ‖x‖ := integral_mul_const _ _

/-- Defining integral formula for `adelicConvOp`. -/
@[simp, grind =]
theorem adelicConvOp_apply {G H : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μG : Measure G) [IsFiniteMeasureOnCompacts μG]
    (π : ContRepresentation ℂ G H)
    (hunit : ∀ g : G, π g ∈ unitary (H →L[ℂ] H))
    (hcont : ∀ x : H, Continuous (fun g : G ↦ π g x))
    (Φ : G → ℂ) (hΦ_cont : Continuous Φ) (hΦ_supp : HasCompactSupport Φ) (x : H) :
    adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp x = ∫ h : G, Φ h • π h x ∂μG := by
  rfl

/-- Left-translation equivariance $\pi(g_0)(\pi(\Phi) x) = \pi(L_{g_0^{-1}} \Phi) x$ under a left
Haar measure $\mu_G$. -/
theorem map_adelicConvOp_eq_leftShift {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μG : Measure G) [IsFiniteMeasureOnCompacts μG] [μG.IsMulLeftInvariant]
    (π : ContRepresentation ℂ G H)
    (hunit : ∀ g : G, π g ∈ unitary (H →L[ℂ] H))
    (hcont : ∀ x : H, Continuous (fun g : G ↦ π g x))
    (Φ : G → ℂ) (hΦ_cont : Continuous Φ) (hΦ_supp : HasCompactSupport Φ)
    (g₀ : G) (x : H) :
    π g₀ (adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp x) =
      adelicConvOp μG π hunit hcont (fun h ↦ Φ (g₀⁻¹ * h))
        (hΦ_cont.comp (continuous_const_mul g₀⁻¹))
        (by simpa only [Function.comp_def, Homeomorph.coe_mulLeft] using
          hΦ_supp.comp_homeomorph (Homeomorph.mulLeft g₀⁻¹)) x := by
  have hint := integrable_smul_of_compactSupport hΦ_cont hΦ_supp (hcont x) (μG := μG)
  rw [adelicConvOp_apply, adelicConvOp_apply, ← (π g₀).integral_comp_comm hint]
  have heq : (fun h : G ↦ π g₀ (Φ h • π h x)) = fun h : G ↦ Φ (g₀⁻¹ * (g₀ * h)) • π (g₀ * h) x :=
    funext fun h ↦ by
      rw [ContinuousLinearMap.map_smul, inv_mul_cancel_left, map_mul,
        ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  rw [heq]
  exact integral_mul_left_eq_self (fun h' : G ↦ Φ (g₀⁻¹ * h') • π h' x) g₀

/-- Hilbert-space adjoint integral formula $\pi(\Phi)^\dagger y = \int_G \overline{\Phi(h)} \cdot
\pi(h^{-1}) y \, \mathrm{d}\mu_G(h)$ for unitary representations. -/
theorem adelicConvOp_adjoint_apply {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μG : Measure G) [IsFiniteMeasureOnCompacts μG]
    (π : ContRepresentation ℂ G H)
    (hunit : ∀ g : G, π g ∈ unitary (H →L[ℂ] H))
    (hcont : ∀ x : H, Continuous (fun g : G ↦ π g x))
    (Φ : G → ℂ) (hΦ_cont : Continuous Φ) (hΦ_supp : HasCompactSupport Φ) (y : H) :
    (adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp).adjoint y =
      ∫ h : G, starRingEnd ℂ (Φ h) • π h⁻¹ y ∂μG := by
  refine ext_inner_left ℂ fun x ↦ ?_
  have hint_x := integrable_smul_of_compactSupport hΦ_cont hΦ_supp (hcont x) (μG := μG)
  have hint_y := integrable_smul_of_compactSupport (Complex.continuous_conj.comp hΦ_cont)
    (hΦ_supp.comp_left (map_zero _)) ((hcont y).comp continuous_inv) (μG := μG)
  have hlhs : ⟪∫ h : G, Φ h • π h x ∂μG, y⟫_ℂ =
      ∫ h : G, starRingEnd ℂ (Φ h) * ⟪π h x, y⟫_ℂ ∂μG := by
    have hc := (Complex.conjCLE.toContinuousLinearMap.comp
      ((innerSL ℂ y).restrictScalars ℝ)).integral_comp_comm hint_x
    simpa [Complex.conjCLE_apply, inner_conj_symm] using hc.symm
  have hrhs : ⟪x, ∫ h : G, starRingEnd ℂ (Φ h) • π h⁻¹ y ∂μG⟫_ℂ =
      ∫ h : G, ⟪x, starRingEnd ℂ (Φ h) • π h⁻¹ y⟫_ℂ ∂μG :=
    (((innerSL ℂ x).restrictScalars ℝ).integral_comp_comm hint_y).symm
  rw [ContinuousLinearMap.adjoint_inner_right, adelicConvOp_apply, hlhs, hrhs]
  refine integral_congr_ae (Eventually.of_forall fun h ↦ ?_)
  dsimp only
  have hadj_x : (π h).adjoint (π h x) = x := by
    have hs := congrArg (fun T : H →L[ℂ] H ↦ T x)
      ((ContinuousLinearMap.star_eq_adjoint (π h)) ▸ (Unitary.mem_iff.mp (hunit h)).1)
    simpa using hs
  have hinv_y : π h (π h⁻¹ y) = y := by
    exact congrArg (fun T : H →L[ℂ] H ↦ T y)
      ((map_mul π h h⁻¹).symm.trans (by rw [mul_inv_cancel, map_one]))
  have hunit_inner : ⟪π h x, y⟫_ℂ = ⟪x, π h⁻¹ y⟫_ℂ := by
    conv_lhs => rw [← hinv_y]
    rw [← ContinuousLinearMap.adjoint_inner_left, hadj_x]
  rw [inner_smul_right, hunit_inner]

/-- Left-$K_v$-invariance of $\Phi$ makes $\pi(\Phi) x$ fixed by `localHyperspecialSubgroup F n v`
for all $x \in H$. -/
theorem adelicConvOp_hyperspecial_fixed_of_leftInv {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
    [BorelSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
    (μG : Measure (GL (Fin n) (AdeleRing (𝓞 F) F)))
    [IsFiniteMeasureOnCompacts μG] [μG.IsMulLeftInvariant]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (hunit : ∀ g, π g ∈ unitary (H →L[ℂ] H))
    (hcont : ∀ x : H, Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ π g x))
    {v : HeightOneSpectrum (𝓞 F)} (Φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ)
    (hΦ_cont : Continuous Φ) (hΦ_supp : HasCompactSupport Φ)
    (hΦ_left : ∀ k ∈ localHyperspecialSubgroup F n v, ∀ h,
      Φ ((glOfAdicCompletion F n v k)⁻¹ * h) = Φ h)
    (x : H) :
    ∀ k ∈ localHyperspecialSubgroup F n v,
      π (glOfAdicCompletion F n v k) (adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp x) =
        adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp x := fun k hk ↦ by
  have hshift := map_adelicConvOp_eq_leftShift μG π hunit hcont Φ hΦ_cont hΦ_supp
    (glOfAdicCompletion F n v k) x
  refine hshift.trans ?_
  change (∫ h, Φ ((glOfAdicCompletion F n v k)⁻¹ * h) • π h x ∂μG) = ∫ h, Φ h • π h x ∂μG
  refine integral_congr_ae (Eventually.of_forall fun h ↦ ?_)
  dsimp only
  rw [hΦ_left k hk h]

/-- Smoothed automorphic function $(\mathrm{smoothAutomorphicConv}\ \mu_G\ \iota\ \Phi\ w)(g) =
\int_G \Phi(h) \iota w(g h) \, \mathrm{d}\mu_G(h)$ for $w \in W$. -/
def smoothAutomorphicConv {G H : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup H] [NormedSpace ℂ H] (μG : Measure G) {W : Submodule ℂ H}
    (ι : W →ₗ[ℂ] (G → ℂ)) (Φ : G → ℂ) (w : W) (g : G) : ℂ :=
  ∫ h : G, Φ h * ι w (g * h) ∂μG

/-- Defining integral formula for `smoothAutomorphicConv`. -/
@[simp, grind =]
theorem smoothAutomorphicConv_apply {G H : Type*} [Group G]
    [MeasurableSpace G] [NormedAddCommGroup H] [NormedSpace ℂ H] (μG : Measure G)
    {W : Submodule ℂ H} (ι : W →ₗ[ℂ] (G → ℂ)) (Φ : G → ℂ) (w : W) (g : G) :
    smoothAutomorphicConv μG ι Φ w g = ∫ h : G, Φ h * ι w (g * h) ∂μG := by
  rfl

/-- Right-translation of `smoothAutomorphicConv` shifts $\Phi$ on the left under left-invariant
$\mu_G$. -/
theorem smoothAutomorphicConv_mul_right {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup H] [NormedSpace ℂ H] (μG : Measure G) [μG.IsMulLeftInvariant]
    {W : Submodule ℂ H} (ι : W →ₗ[ℂ] (G → ℂ)) (Φ : G → ℂ) (w : W) (g g₀ : G) :
    smoothAutomorphicConv μG ι Φ w (g * g₀) =
      smoothAutomorphicConv μG ι (fun h ↦ Φ (g₀⁻¹ * h)) w g := by
  rw [smoothAutomorphicConv_apply, smoothAutomorphicConv_apply,
    show (fun h : G ↦ Φ h * ι w (g * g₀ * h)) =
      fun h : G ↦ Φ (g₀⁻¹ * (g₀ * h)) * ι w (g * (g₀ * h)) from
      funext fun h ↦ by rw [inv_mul_cancel_left, mul_assoc]]
  exact integral_mul_left_eq_self (fun h' : G ↦ Φ (g₀⁻¹ * h') * ι w (g * h')) g₀

/-- Continuity of `smoothAutomorphicConv μG ι Φ w` on a locally compact Hausdorff group $G$. -/
theorem continuous_smoothAutomorphicConv {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup H] [NormedSpace ℂ H] (μG : Measure G) [IsFiniteMeasureOnCompacts μG]
    {W : Submodule ℂ H} (ι : W →ₗ[ℂ] (G → ℂ)) (hι_cont : ∀ w : W, Continuous (ι w))
    (Φ : G → ℂ) (hΦ_cont : Continuous Φ) (hΦ_supp : HasCompactSupport Φ) (w : W) :
    Continuous (smoothAutomorphicConv μG ι Φ w) := by
  let Y := ↥(tsupport Φ)
  have : CompactSpace Y := isCompact_iff_compactSpace.mp hΦ_supp
  let ν : Measure Y := (μG.restrict (tsupport Φ)).comap Subtype.val
  have hK_meas : MeasurableSet (tsupport Φ) := hΦ_supp.isClosed.measurableSet
  have hmeas_emb : MeasurableEmbedding (Subtype.val : Y → G) :=
    MeasurableEmbedding.subtype_coe hK_meas
  have : IsFiniteMeasure ν := ⟨by
    rw [hmeas_emb.comap_apply, Measure.restrict_apply (hmeas_emb.measurableSet_image' .univ),
      Set.image_univ, Subtype.range_coe, Set.inter_self]
    exact hΦ_supp.measure_lt_top⟩
  have hmap : Measure.map (Subtype.val : Y → G) ν = μG.restrict (tsupport Φ) := by
    rw [hmeas_emb.map_comap, Subtype.range_coe, Measure.restrict_restrict hK_meas, Set.inter_self]
  have h_eq_ν : smoothAutomorphicConv μG ι Φ w =
      fun g ↦ ∫ y : Y, (1 : ℝ) • (Φ y.1 * ι w (g * y.1)) ∂ν :=
    funext fun g ↦ by
      rw [smoothAutomorphicConv_apply,
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun h hh ↦ by
        rw [image_eq_zero_of_notMem_tsupport (f := Φ) hh, zero_mul]).symm,
      ← hmap, hmeas_emb.integral_map]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ (one_smul ℝ _).symm)
  rw [h_eq_ν, continuous_iff_continuousAt]
  intro g₀
  exact TauCeti.continuousAt_integral_smul_of_continuousOn (W := Set.univ) (integrable_const 1)
    continuous_subtype_val isOpen_univ
    ((hΦ_cont.comp continuous_snd).mul
      ((hι_cont w).comp (continuous_fst.mul continuous_snd))).continuousOn
    fun _ ↦ Set.mem_univ _

/-- Hausdorff property of $Z(\mathbb{A}_F)\mathrm{GL}_n(F) \backslash \mathrm{GL}_n(\mathbb{A}_F)$
for all $n \ge 0$. -/
theorem t2Space_projectiveQuotient (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    T2Space (RightCosetQuotient (QuotientHaar.projectiveQuotientSubgroup F n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (GL (Fin 0) (AdeleRing (𝓞 F) F)) :=
      ⟨fun a b ↦ Units.ext (Matrix.ext fun i ↦ i.elim0)⟩
    have : Subsingleton (RightCosetQuotient (QuotientHaar.projectiveQuotientSubgroup F 0)) :=
      ⟨fun z₁ z₂ ↦ Quotient.inductionOn₂ z₁ z₂ fun a b ↦ congrArg _ (Subsingleton.elim a b)⟩
    infer_instance
  · have : DiscreteTopology (QuotientHaar.rationalPGLSubgroup F n) :=
      QuotientHaar.discreteTopology_rationalPGLSubgroup F n
    have : T2Space PGL(n, AdeleRing (𝓞 F) F) := by
      have : T2Space (GL (Fin n) (AdeleRing (𝓞 F) F)) := QuotientHaar.t2Space_adelicGL F n
      have : IsClosed (Subgroup.center (GL (Fin n) (AdeleRing (𝓞 F) F)) :
          Set (GL (Fin n) (AdeleRing (𝓞 F) F))) := by
        rw [show (Subgroup.center (GL (Fin n) (AdeleRing (𝓞 F) F)) :
            Set (GL (Fin n) (AdeleRing (𝓞 F) F))) =
            ⋂ h : GL (Fin n) (AdeleRing (𝓞 F) F), { g | h * g = g * h } from
          Set.ext fun _ ↦ Subgroup.mem_center_iff.trans (by simp)]
        exact isClosed_iInter fun h ↦ isClosed_eq (continuous_const_mul h) (continuous_mul_const h)
      exact QuotientGroup.instT2Space
    have : T2Space (RightCosetQuotient (QuotientHaar.rationalPGLSubgroup F n)) :=
      QuotientHaar.t2Space_rightCosetQuotient (QuotientHaar.rationalPGLSubgroup F n)
    exact (QuotientHaar.projectiveQuotientHomeomorph F hn).symm.t2Space

/-- Left $Z(\mathbb{A}_F)\mathrm{GL}_n(F)$-invariance of $g \mapsto \|f(g)\|^2$ for any
left-$(\mathrm{GL}_n(F), \omega)$-equivariant function with unitary $\omega$ ($\omega.\mathrm{shift}
= 0$). -/
theorem isLeftInv_normSq_of_equivariant {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {ω : TauCeti.GlobalNumberFields.HeckeCharacter F} (hω : ω.shift = 0)
    {f : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ}
    (hγ : ∀ γ : GL (Fin n) F, ∀ g, f (rationalGLHom (𝓞 F) F n γ * g) = f g)
    (hz : ∀ z : IdeleGroup (𝓞 F) F, ∀ g,
      f (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) =
        (ω (QuotientGroup.mk z) : ℂ) * f g) :
    IsLeftSubgroupInvariant (QuotientHaar.projectiveQuotientSubgroup F n)
      (fun g ↦ (‖f g‖ ^ 2 : ℝ)) := by
  rw [QuotientHaar.projectiveQuotientSubgroup_def]
  refine IsLeftSubgroupInvariant.sup ?_ ?_
  · rintro _ ⟨z, rfl⟩ g
    dsimp only
    rw [hz z g, norm_mul, TauCeti.GlobalNumberFields.HeckeCharacter.norm_apply_eq_rpow_shift,
      hω, Real.rpow_zero, one_mul]
  · rintro _ ⟨γ, rfl⟩ g
    dsimp only
    rw [hγ γ g]

/-- Left $(\mathrm{GL}_n(F), \omega)$-equivariance of `smoothAutomorphicConv` on $W$. -/
theorem smoothAutomorphicConv_automorphic_equivariant {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
    (μG : Measure (GL (Fin n) (AdeleRing (𝓞 F) F))) {W : Submodule ℂ H}
    (ι : W →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ))
    {ω : TauCeti.GlobalNumberFields.HeckeCharacter F}
    (hγ : ∀ (w : W) (γ : GL (Fin n) F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ι w (rationalGLHom (𝓞 F) F n γ * g) = ι w g)
    (hz : ∀ (w : W) (z : IdeleGroup (𝓞 F) F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ι w (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) = (ω (QuotientGroup.mk z) : ℂ) * ι w g)
    (Φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ) (w : W) :
    (∀ γ : GL (Fin n) F, ∀ g,
      smoothAutomorphicConv μG ι Φ w (rationalGLHom (𝓞 F) F n γ * g) =
        smoothAutomorphicConv μG ι Φ w g) ∧
    (∀ z : IdeleGroup (𝓞 F) F, ∀ g,
      smoothAutomorphicConv μG ι Φ w (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) =
        (ω (QuotientGroup.mk z) : ℂ) * smoothAutomorphicConv μG ι Φ w g) := by
  refine ⟨fun γ g ↦ ?_, fun z g ↦ ?_⟩
  · simp_rw [smoothAutomorphicConv_apply, mul_assoc, hγ w γ]
  · simp_rw [smoothAutomorphicConv_apply, mul_assoc, hz w z]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

/-- Cuspidality (`parabolicConstantTerm = 0`) of `smoothAutomorphicConv` on $W$ by Fubini on
$(N_P(F) \backslash N_P(\mathbb{A}_F)) \times \mathrm{tsupport}(\Phi)$. -/
theorem parabolicConstantTerm_smoothAutomorphicConv_eq_zero {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
    [BorelSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
    (μG : Measure (GL (Fin n) (AdeleRing (𝓞 F) F))) [IsFiniteMeasureOnCompacts μG]
    {W : Submodule ℂ H} (ι : W →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ))
    (hι_cont : ∀ w : W, Continuous (ι w))
    (hγ : ∀ (w : W) (γ : GL (Fin n) F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ι w (rationalGLHom (𝓞 F) F n γ * g) = ι w g)
    {P : ParabolicBlockPartition n}
    [MeasurableSpace (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P))]
    [BorelSpace (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P))]
    (μU : Measure (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P)))
    [IsFiniteMeasure μU]
    (hcusp : ∀ (w : W) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      parabolicConstantTerm (𝓞 F) F P μU (ι w) g = 0)
    (Φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ) (hΦ_cont : Continuous Φ)
    (hΦ_supp : HasCompactSupport Φ) (w : W) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    parabolicConstantTerm (𝓞 F) F P μU (smoothAutomorphicConv μG ι Φ w) g = 0 := by
  have : T2Space (GL (Fin n) (AdeleRing (𝓞 F) F)) := QuotientHaar.t2Space_adelicGL F n
  have : SecondCountableTopology (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
    QuotientHaar.secondCountableTopology_adelicGL F n
  have : SecondCountableTopology (blockUnipotentSubgroup P (AdeleRing (𝓞 F) F)) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have : SecondCountableTopology (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P)) :=
    QuotientHaar.secondCountableTopology_rightCosetQuotient _
  have : CompactSpace (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P)) :=
    compactSpace_quotient_rationalUnipotentSubgroup F P
  let Y := ↥(tsupport Φ)
  have : CompactSpace Y := isCompact_iff_compactSpace.mp hΦ_supp
  have : SecondCountableTopology Y := Topology.IsInducing.subtypeVal.secondCountableTopology
  let ν : Measure Y := (μG.restrict (tsupport Φ)).comap Subtype.val
  have hK_meas : MeasurableSet (tsupport Φ) := hΦ_supp.isClosed.measurableSet
  have hmeas_emb : MeasurableEmbedding (Subtype.val : Y → GL (Fin n) (AdeleRing (𝓞 F) F)) :=
    MeasurableEmbedding.subtype_coe hK_meas
  have : IsFiniteMeasure ν := ⟨by
    rw [hmeas_emb.comap_apply, Measure.restrict_apply (hmeas_emb.measurableSet_image' .univ),
      Set.image_univ, Subtype.range_coe, Set.inter_self]
    exact hΦ_supp.measure_lt_top⟩
  have hmap_ν : Measure.map (Subtype.val : Y → GL (Fin n) (AdeleRing (𝓞 F) F)) ν =
      μG.restrict (tsupport Φ) := by
    rw [hmeas_emb.map_comap, Subtype.range_coe, Measure.restrict_restrict hK_meas, Set.inter_self]
  let q_map := Quotient.mk (QuotientGroup.rightRel (rationalUnipotentSubgroup (𝓞 F) F P))
  let F_prod : RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P) × Y → ℂ :=
    fun p ↦ Φ p.2.1 * parabolicConstantTermIntegrand (𝓞 F) F P (ι w) (g * p.2.1) p.1
  have hF_cont : Continuous F_prod := by
    refine (hΦ_cont.comp (continuous_subtype_val.comp continuous_snd)).mul ?_
    have hq_prod : IsQuotientMap (Prod.map q_map (id : Y → Y)) :=
      (IsOpenQuotientMap.of_isOpenMap_isQuotientMap
        (QuotientHaar.isOpenMap_rightCosetMk (rationalUnipotentSubgroup (𝓞 F) F P))
        isQuotientMap_quotient_mk').prodMap IsOpenQuotientMap.id |>.isQuotientMap
    rw [hq_prod.continuous_iff]
    have hcomp_eq : ((fun p : RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P) × Y ↦
          parabolicConstantTermIntegrand (𝓞 F) F P (ι w) (g * p.2.1) p.1) ∘
        Prod.map q_map (id : Y → Y)) =
        fun uy : blockUnipotentSubgroup P (AdeleRing (𝓞 F) F) × Y ↦
          ι w (uy.1.1 * (g * uy.2.1)) :=
      funext fun uy ↦ parabolicConstantTermIntegrand_mk P (hγ w) (g * uy.2.1) uy.1
    rw [hcomp_eq]
    exact (hι_cont w).comp ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))
  have hF_int : Integrable F_prod (μU.prod ν) :=
    hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F_prod)
  have hslice_y (z : RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P)) :
      parabolicConstantTermIntegrand (𝓞 F) F P (smoothAutomorphicConv μG ι Φ w) g z =
        ∫ y : Y, F_prod (z, y) ∂ν :=
    Quotient.inductionOn z fun u ↦ by
      have hsm_γ (γ : GL (Fin n) F) (x : GL (Fin n) (AdeleRing (𝓞 F) F)) :
          smoothAutomorphicConv μG ι Φ w (rationalGLHom (𝓞 F) F n γ * x) =
            smoothAutomorphicConv μG ι Φ w x := by
        simp_rw [smoothAutomorphicConv_apply, mul_assoc, hγ w γ]
      rw [parabolicConstantTermIntegrand_mk P hsm_γ g u, smoothAutomorphicConv_apply,
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun h hh ↦ by
          rw [image_eq_zero_of_notMem_tsupport (f := Φ) hh, zero_mul]).symm,
        ← hmap_ν, hmeas_emb.integral_map]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by
        dsimp only [F_prod]
        rw [parabolicConstantTermIntegrand_mk P (hγ w) (g * y.1) u, mul_assoc])
  rw [parabolicConstantTerm_def, funext hslice_y, ← integral_prod F_prod hF_int,
    integral_prod_symm F_prod hF_int]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only [F_prod, Pi.zero_apply]
  rw [integral_const_mul, ← parabolicConstantTerm_def, hcusp w (g * y.1), mul_zero]

end BochnerConvolutionOp

end AutomorphicForm.RankinSelberg.AdelicRankinSelberg.CongruenceCompact
end PaperLib
