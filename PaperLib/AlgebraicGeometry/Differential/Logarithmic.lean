module

public import PaperLib.AlgebraicGeometry.DegenerationsUnobstructedFano.SmoothFano
public import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LineBundle
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NormalCrossing
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Submodule
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.LocallyConstantRank
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
public import TauCeti.RingTheory.Derivation.FormallyEtale

import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.Divisibility
import PaperLib.AlgebraicGeometry.ModuliCurveK3.BundleExactness
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Boundary
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Free
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.IdealSheaf.Image
import TauCeti.AlgebraicGeometry.IdealSheaf.Product
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
import TauCeti.AlgebraicGeometry.Modules.Differentials.Restriction
import TauCeti.AlgebraicGeometry.Modules.Differentials.Spec
import TauCeti.AlgebraicGeometry.Modules.Dual
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Affine
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.LocallyConstant
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Restriction
import TauCeti.AlgebraicGeometry.Modules.InternalHom.Quasicoherent
import TauCeti.AlgebraicGeometry.Modules.Localization
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic
import TauCeti.CategoryTheory.Monoidal.Rigid.Closed
import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.RingTheory.Kaehler.FormallyEtale

/-!
# Logarithmic Derivations and Logarithmic Tangent and Cotangent Sheaves

This module develops (under standard Lean axioms) ring-level logarithmic derivations along an
ideal, explicit coordinate and logarithmic derivation bases on algebraic normal crossings charts,
scheme-level logarithmic tangent and cotangent sheaves `𝒯_X(-log D)` and `Ω¹_X(log D)`, and
quasi-coherence, finite local freeness, rank preservation, and injectivity of
`Ω¹_{X/K} → Ω¹_X(log D)` for normal crossings ideal sheaves.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.SmoothPair

namespace AlgebraicGeometry

/-! ### 1. Ring-Level Logarithmic Derivations and Normal Crossings Chart Bases -/

section RingLogDerivation

/-- The `R`-submodule of `K`-derivations `δ : Derivation K R R` preserving an ideal `I ≤ R`,
i.e., satisfying `∀ f ∈ I, δ f ∈ I`. -/
def logDerivationSubmodule (K : Type*) [CommRing K] {R : Type*} [CommRing R] [Algebra K R]
    (I : Ideal R) : Submodule R (Derivation K R R) where
  carrier := { δ : Derivation K R R | ∀ f ∈ I, δ f ∈ I }
  zero_mem' _ _ := by simp
  add_mem' {δ₁ δ₂} h₁ h₂ f hf := by
    change δ₁ f + δ₂ f ∈ I
    exact I.add_mem (h₁ f hf) (h₂ f hf)
  smul_mem' r {δ} h f hf := by
    change r * δ f ∈ I
    exact I.mul_mem_left r (h f hf)

/-- Definitional unfolding of `logDerivationSubmodule`. -/
theorem logDerivationSubmodule_def (K : Type*) [CommRing K] {R : Type*} [CommRing R] [Algebra K R]
    (I : Ideal R) :
    (logDerivationSubmodule K I : Set (Derivation K R R)) =
      { δ : Derivation K R R | ∀ f ∈ I, δ f ∈ I } := by rfl

@[simp, grind =]
theorem mem_logDerivationSubmodule_iff {K : Type*} [CommRing K] {R : Type*} [CommRing R]
    [Algebra K R] {I : Ideal R} {δ : Derivation K R R} :
    δ ∈ logDerivationSubmodule K I ↔ ∀ f ∈ I, δ f ∈ I := by rfl

@[simp]
theorem logDerivationSubmodule_top (K : Type*) [CommRing K] {R : Type*} [CommRing R]
    [Algebra K R] : logDerivationSubmodule K (⊤ : Ideal R) = ⊤ :=
  eq_top_iff.mpr fun _ _ _ _ ↦ Submodule.mem_top

@[simp]
theorem logDerivationSubmodule_bot (K : Type*) [CommRing K] {R : Type*} [CommRing R]
    [Algebra K R] : logDerivationSubmodule K (⊥ : Ideal R) = ⊤ := by
  refine eq_top_iff.mpr fun δ _ f hf ↦ ?_
  rw [Ideal.mem_bot] at hf ⊢; rw [hf, map_zero]

/-- A derivation preserves a principal ideal `(g)` if and only if `g ∣ δ g`. -/
theorem mem_logDerivationSubmodule_span_singleton_iff {K : Type*} [CommRing K] {R : Type*}
    [CommRing R] [Algebra K R] {g : R} {δ : Derivation K R R} :
    δ ∈ logDerivationSubmodule K (Ideal.span {g}) ↔ g ∣ δ g := by
  rw [mem_logDerivationSubmodule_iff]
  refine ⟨fun h ↦ Ideal.mem_span_singleton.mp (h g (Ideal.mem_span_singleton_self g)), fun h f hf ↦
    Ideal.mem_span_singleton.mpr ?_⟩
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hf
  obtain ⟨q, hq⟩ := h
  have hleib := δ.leibniz g r
  simp only [smul_eq_mul] at hleib
  exact ⟨δ r + r * q, by rw [hleib, hq]; ring⟩

/-- If `(g₁ * g₂)` is a radical principal ideal and `g₂` is `R`-regular, every logarithmic
derivation along `(g₁ * g₂)` preserves the factor ideal `(g₁)`. -/
theorem logDerivationSubmodule_span_singleton_mul_le (K : Type*) [CommRing K] {R : Type*}
    [CommRing R] [Algebra K R] {g₁ g₂ : R} (hrad : (Ideal.span {g₁ * g₂}).IsRadical)
    (hreg : IsSMulRegular R g₂) :
    logDerivationSubmodule K (Ideal.span {g₁ * g₂}) ≤
      logDerivationSubmodule K (Ideal.span {g₁}) := by
  intro δ hδ
  rw [mem_logDerivationSubmodule_span_singleton_iff] at hδ ⊢
  obtain ⟨q, hq⟩ := hδ
  have hleib := δ.leibniz g₁ g₂
  simp only [smul_eq_mul] at hleib
  have hrel : g₂ * δ g₁ = g₁ * (g₂ * q - δ g₂) := by
    have h := hq.symm.trans hleib; linear_combination -h
  have hsq : (g₂ * δ g₁) ^ 2 ∈ Ideal.span {g₁ * g₂} :=
    Ideal.mem_span_singleton.mpr ⟨δ g₁ * (g₂ * q - δ g₂), by
      calc (g₂ * δ g₁) ^ 2 = (g₂ * δ g₁) * (g₁ * (g₂ * q - δ g₂)) := by rw [sq, hrel]
        _ = (g₁ * g₂) * (δ g₁ * (g₂ * q - δ g₂)) := by ring⟩
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (hrad ⟨2, hsq⟩)
  exact ⟨u, hreg (by linear_combination hu)⟩

end RingLogDerivation

section ChartLogBasis

variable {K : Type*} [Field K] {R : Type*} [CommRing R] [Algebra K R] {σ : K →+* R} {I : Ideal R}

/-- The `i`-th coordinate `K`-derivation `∂ / ∂z_i : Derivation K R R` on an algebraic normal
crossings chart `c : AlgebraicChart K σ I`, uniquely extending `MvPolynomial.pderiv i` along the
étale coordinate homomorphism `c.coord`. -/
noncomputable def coordDeriv (c : AlgebraicChart K σ I) (hσ : algebraMap K R = σ := by rfl)
    (i : Fin c.n) : Derivation K R R :=
  let : Algebra (MvPolynomial (Fin c.n) K) R := c.coord.toAlgebra
  have : IsScalarTower K (MvPolynomial (Fin c.n) K) R :=
    IsScalarTower.of_algebraMap_eq' (hσ.trans c.coord_comp_C.symm)
  have : Algebra.Etale (MvPolynomial (Fin c.n) K) R := c.etale
  (((Algebra.linearMap (MvPolynomial (Fin c.n) K) R).compDer
    (MvPolynomial.pderiv i)).extendOfFormallyEtale R)

/-- Definitional unfolding of `coordDeriv`. -/
theorem coordDeriv_def (c : AlgebraicChart K σ I) (hσ : algebraMap K R = σ) (i : Fin c.n) :
    coordDeriv c hσ i =
      let : Algebra (MvPolynomial (Fin c.n) K) R := c.coord.toAlgebra
      have : IsScalarTower K (MvPolynomial (Fin c.n) K) R :=
        IsScalarTower.of_algebraMap_eq' (hσ.trans c.coord_comp_C.symm)
      have : Algebra.Etale (MvPolynomial (Fin c.n) K) R := c.etale
      (((Algebra.linearMap (MvPolynomial (Fin c.n) K) R).compDer
        (MvPolynomial.pderiv i)).extendOfFormallyEtale R) := by rfl

/-- Evaluating `coordDeriv c hσ i` on `c.coord p` applies `MvPolynomial.pderiv i` to `p`. -/
@[grind =]
theorem coordDeriv_coord_apply (c : AlgebraicChart K σ I) (hσ : algebraMap K R = σ)
    (i : Fin c.n) (p : MvPolynomial (Fin c.n) K) :
    coordDeriv c hσ i (c.coord p) = c.coord (MvPolynomial.pderiv i p) := by
  let : Algebra (MvPolynomial (Fin c.n) K) R := c.coord.toAlgebra
  have : IsScalarTower K (MvPolynomial (Fin c.n) K) R :=
    IsScalarTower.of_algebraMap_eq' (hσ.trans c.coord_comp_C.symm)
  have : Algebra.Etale (MvPolynomial (Fin c.n) K) R := c.etale
  exact Derivation.extendOfFormallyEtale_algebraMap
    ((Algebra.linearMap (MvPolynomial (Fin c.n) K) R).compDer (MvPolynomial.pderiv i)) p

/-- Kronecker-delta action of `coordDeriv` on the étale coordinates `c.coord (X j)`. -/
@[simp, grind =]
theorem coordDeriv_coord_X (c : AlgebraicChart K σ I) (hσ : algebraMap K R = σ)
    (i j : Fin c.n) :
    coordDeriv c hσ i (c.coord (MvPolynomial.X j)) = if j = i then 1 else 0 := by
  classical
  rw [coordDeriv_coord_apply, MvPolynomial.pderiv_X, Pi.single_apply]
  split_ifs <;> simp

private lemma sum_smul_derivation_apply {ι : Type*} (s : Finset ι) (a : ι → R)
    (d : ι → Derivation K R R) (x : R) :
    (∑ i ∈ s, a i • d i) x = ∑ i ∈ s, a i * d i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, add_apply, smul_apply, smul_eq_mul, ih, Finset.sum_insert hi]

private lemma derivation_eq_sum_coordDeriv (c : AlgebraicChart K σ I) (hσ : algebraMap K R = σ)
    (δ : Derivation K R R) :
    δ = ∑ i : Fin c.n, δ (c.coord (MvPolynomial.X i)) • coordDeriv c hσ i := by
  let : Algebra (MvPolynomial (Fin c.n) K) R := c.coord.toAlgebra
  have : IsScalarTower K (MvPolynomial (Fin c.n) K) R :=
    IsScalarTower.of_algebraMap_eq' (hσ.trans c.coord_comp_C.symm)
  have : Algebra.Etale (MvPolynomial (Fin c.n) K) R := c.etale
  refine Derivation.eq_of_formallyUnramified (S := MvPolynomial (Fin c.n) K) fun p ↦ ?_
  change δ (c.coord p) = (∑ i : Fin c.n, δ (c.coord (MvPolynomial.X i)) • coordDeriv c hσ i)
    (c.coord p)
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hc : c.coord (MvPolynomial.C a) = algebraMap K R a := by rw [c.coord_C, hσ]
    rw [hc, δ.map_algebraMap, Derivation.map_algebraMap]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, δ.leibniz, Derivation.leibniz, hp, sum_smul_derivation_apply,
      sum_smul_derivation_apply]
    simp only [smul_eq_mul, coordDeriv_coord_X, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]

/-- The étale coordinate derivations `∂ / ∂z_i` (`i : Fin c.n`) form an `R`-basis of
`Derivation K R R`. -/
noncomputable def coordDerivationBasis (c : AlgebraicChart K σ I)
    (hσ : algebraMap K R = σ := by rfl) :
    Module.Basis (Fin c.n) R (Derivation K R R) :=
  Module.Basis.mk (v := coordDeriv c hσ)
    (Fintype.linearIndependent_iff.mpr fun a ha j ↦ by
      have hj := congrArg (fun δ : Derivation K R R ↦ δ (c.coord (MvPolynomial.X j))) ha
      rw [zero_apply, sum_smul_derivation_apply] at hj
      simpa [coordDeriv_coord_X] using hj)
    (fun δ _ ↦ by
      rw [derivation_eq_sum_coordDeriv c hσ δ]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

@[simp]
theorem coordDerivationBasis_apply (c : AlgebraicChart K σ I) (hσ : algebraMap K R = σ)
    (i : Fin c.n) :
    coordDerivationBasis c hσ i = coordDeriv c hσ i := by
  exact Module.Basis.mk_apply _ _ i

@[simp]
theorem coordDerivationBasis_repr_apply (c : AlgebraicChart K σ I) (hσ : algebraMap K R = σ)
    (δ : Derivation K R R) (j : Fin c.n) :
    (coordDerivationBasis c hσ).repr δ j = δ (c.coord (MvPolynomial.X j)) := by
  conv_lhs => rw [derivation_eq_sum_coordDeriv c hσ δ]
  rw [map_sum]
  simp [← coordDerivationBasis_apply, Finsupp.single_apply]

private lemma pderiv_prod_eq_zero_of_forall_ne {r n : ℕ} (hle : r ≤ n) (S : Finset (Fin r))
    (i : Fin n) (hne : ∀ k ∈ S, Fin.castLE hle k ≠ i) :
    MvPolynomial.pderiv i (∏ k ∈ S, MvPolynomial.X (R := K) (Fin.castLE hle k)) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz,
      ih (fun k hk ↦ hne k (Finset.mem_insert_of_mem hk)),
      MvPolynomial.pderiv_X_of_ne (hne a (Finset.mem_insert_self a s)), smul_zero, smul_zero,
      add_zero]

private lemma pderiv_prod_castLE {r n : ℕ} (hle : r ≤ n) (i : Fin n) :
    MvPolynomial.pderiv i (∏ k : Fin r, MvPolynomial.X (R := K) (Fin.castLE hle k)) =
      if hi : (i : ℕ) < r then
        ∏ k ∈ Finset.univ.erase ⟨i.1, hi⟩, MvPolynomial.X (R := K) (Fin.castLE hle k)
      else 0 := by
  classical
  split_ifs with hi
  · let k₀ : Fin r := ⟨i.1, hi⟩
    have hk₀ : Fin.castLE hle k₀ = i := Fin.ext rfl
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀), Derivation.leibniz, hk₀,
      MvPolynomial.pderiv_X_self,
      pderiv_prod_eq_zero_of_forall_ne hle (Finset.univ.erase k₀) i (fun k hk heq ↦
        (Finset.ne_of_mem_erase hk) (Fin.castLE_injective hle (heq.trans hk₀.symm)))]
    dsimp [k₀]
    simp
  · exact pderiv_prod_eq_zero_of_forall_ne hle Finset.univ i fun k _ heq ↦
      hi (heq ▸ k.2)

private noncomputable def logDerivWeight (c : AlgebraicChart K σ I) (i : Fin c.n) : R :=
  if (i : ℕ) < c.r then c.coord (MvPolynomial.X i) else 1

private lemma logDerivWeight_smul_coordDeriv_generator (c : AlgebraicChart K σ I)
    (hσ : algebraMap K R = σ) (i : Fin c.n) :
    (logDerivWeight c i • coordDeriv c hσ i) c.generator =
      if (i : ℕ) < c.r then c.generator else 0 := by
  classical
  rw [smul_apply, smul_eq_mul, c.generator_eq_prod, ← map_prod, coordDeriv_coord_apply,
    pderiv_prod_castLE]
  dsimp [logDerivWeight]
  split_ifs with hi
  · have hix : Fin.castLE c.le ⟨i.1, hi⟩ = i := Fin.ext rfl
    rw [← map_mul]
    rw (occs := [1]) [← hix]
    rw [Finset.mul_prod_erase Finset.univ (fun k : Fin c.r ↦ MvPolynomial.X (R := K)
      (Fin.castLE c.le k)) (Finset.mem_univ ⟨i.1, hi⟩), map_prod]
  · simp

/-- The `i`-th logarithmic basis derivation on an algebraic normal crossings chart `c`:
`z_i • ∂ / ∂z_i` for boundary indices `(i : ℕ) < c.r` and `∂ / ∂z_i` for `(i : ℕ) ≥ c.r`. -/
noncomputable def logDerivElem (c : AlgebraicChart K σ I) (hσ : algebraMap K R = σ := by rfl)
    (i : Fin c.n) : logDerivationSubmodule K I :=
  ⟨(if (i : ℕ) < c.r then c.coord (MvPolynomial.X i) else 1) • coordDeriv c hσ i, by
    intro f hf
    rw [c.mem_ideal_iff] at hf ⊢
    obtain ⟨u, rfl⟩ := hf
    have hgen : c.generator ∣ (logDerivWeight c i • coordDeriv c hσ i) c.generator := by
      rw [logDerivWeight_smul_coordDeriv_generator]
      split_ifs <;> [exact dvd_rfl; exact dvd_zero _]
    obtain ⟨q, hq⟩ := hgen
    have hleib := (logDerivWeight c i • coordDeriv c hσ i).leibniz c.generator u
    simp only [smul_eq_mul] at hleib
    exact ⟨(logDerivWeight c i • coordDeriv c hσ i) u + u * q, by
      change (logDerivWeight c i • coordDeriv c hσ i) (c.generator * u) = _
      rw [hleib, hq]; ring⟩⟩

@[simp, grind =]
theorem coe_logDerivElem (c : AlgebraicChart K σ I) (hσ : algebraMap K R = σ) (i : Fin c.n) :
    (logDerivElem c hσ i : Derivation K R R) =
      (if (i : ℕ) < c.r then c.coord (MvPolynomial.X i) else 1) • coordDeriv c hσ i := by
  rfl

omit [Algebra K R] in
private lemma dvd_of_flat_mvPolynomial_X (c : AlgebraicChart K σ I)
    (i₀ : Fin c.n) (S : Finset (Fin c.r)) (hnotmem : ∀ m ∈ S, Fin.castLE c.le m ≠ i₀)
    {a : R} (hdvd : c.coord (MvPolynomial.X i₀) ∣
      a * c.coord (∏ m ∈ S, MvPolynomial.X (Fin.castLE c.le m))) :
    c.coord (MvPolynomial.X i₀) ∣ a := by
  let A := MvPolynomial (Fin c.n) K
  let : Algebra A R := c.coord.toAlgebra
  have : Algebra.Etale A R := c.etale
  let p₀ : A := MvPolynomial.X i₀
  let q₀ : A := ∏ m ∈ S, MvPolynomial.X (Fin.castLE c.le m)
  let I₀ : Ideal A := Ideal.span {p₀}
  have hI₀_prime : I₀.IsPrime :=
    (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero i₀)).mpr MvPolynomial.prime_X
  have hq₀_notMem : q₀ ∉ I₀ := fun hmem ↦ by
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hmem
    let ev : A →+* K := MvPolynomial.eval fun j : Fin c.n ↦ if j = i₀ then 0 else 1
    have hp : ev p₀ = 0 := by dsimp [ev, p₀]; rw [MvPolynomial.eval_X]; simp
    have hq : ev q₀ = 1 := by
      dsimp [ev, q₀]; rw [map_prod]
      exact Finset.prod_eq_one fun m hm ↦ by rw [MvPolynomial.eval_X]; simp [hnotmem m hm]
    have h01 := congrArg ev hg
    rw [hq, map_mul, hp, zero_mul] at h01
    exact one_ne_zero h01
  let φ : (A ⧸ I₀) →ₗ[A] (A ⧸ I₀) := LinearMap.lsmul A (A ⧸ I₀) q₀
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
    have hmem : q₀ * (x' - y') ∈ I₀ := by simpa [φ, mul_sub] using Ideal.Quotient.eq.mp hxy
    exact Ideal.Quotient.eq.mpr ((hI₀_prime.mem_or_mem hmem).resolve_left hq₀_notMem)
  obtain ⟨t, ht⟩ := hdvd
  have hzero : φ.lTensor R (a ⊗ₜ[A] Ideal.Quotient.mk I₀ 1) = 0 := by
    change a ⊗ₜ[A] (q₀ • Ideal.Quotient.mk I₀ (1 : A)) = 0
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, c.coord.algebraMap_toAlgebra,
      show c.coord q₀ * a = p₀ • t by
        rw [Algebra.smul_def, c.coord.algebraMap_toAlgebra, mul_comm]; exact ht,
      TensorProduct.smul_tmul, show p₀ • Ideal.Quotient.mk I₀ (1 : A) = 0 from
        Ideal.Quotient.eq_zero_iff_mem.mpr (by
          dsimp only
          rw [smul_eq_mul, mul_one]; exact Ideal.mem_span_singleton_self p₀),
      TensorProduct.tmul_zero]
  have htmul := (Module.Flat.lTensor_preserves_injective_linearMap (M := R) φ hφ_inj)
    (hzero.trans (map_zero _).symm)
  have hmk := congrArg (Algebra.TensorProduct.quotIdealMapEquivTensorQuot R I₀).symm htmul
  rw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul, map_zero, one_smul] at hmk
  have hmem : a ∈ I₀.map c.coord := Ideal.Quotient.eq_zero_iff_mem.mp hmk
  rwa [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hmem

/-- On an algebraic normal crossings chart `c : AlgebraicChart K σ I`, the elements
`logDerivElem c hσ i` (`i : Fin c.n`) form an `R`-basis of `logDerivationSubmodule K I`. -/
noncomputable def logDerivationBasis (c : AlgebraicChart K σ I)
    (hσ : algebraMap K R = σ := by rfl) :
    Module.Basis (Fin c.n) R (logDerivationSubmodule K I) := by
  classical
  refine Module.Basis.mk (v := logDerivElem c hσ) ?_ ?_
  · refine LinearIndependent.of_comp (logDerivationSubmodule K I).subtype ?_
    refine Fintype.linearIndependent_iff.mpr fun b hb j ↦ ?_
    have hb_coe :
        ∑ i : Fin c.n, (b i * logDerivWeight c i) • coordDerivationBasis c hσ i = 0 := by
      simpa only [Function.comp_apply, Submodule.coe_subtype, coe_logDerivElem, logDerivWeight,
        mul_smul, coordDerivationBasis_apply] using hb
    have hj : b j * logDerivWeight c j = 0 :=
      (Fintype.linearIndependent_iff.mp (coordDerivationBasis c hσ).linearIndependent)
        (fun i ↦ b i * logDerivWeight c i) hb_coe j
    dsimp [logDerivWeight] at hj
    split_ifs at hj with hjr
    · have hdvd : c.coord (MvPolynomial.X j) ∣ c.generator := by
        have hix : Fin.castLE c.le ⟨j.1, hjr⟩ = j := Fin.ext rfl
        rw [c.generator_eq_prod]
        exact (congrArg (fun x ↦ c.coord (MvPolynomial.X x) ∣ _) hix).mp
          (Finset.dvd_prod_of_mem
            (fun k : Fin c.r ↦ c.coord (MvPolynomial.X (Fin.castLE c.le k)))
            (Finset.mem_univ (⟨j.1, hjr⟩ : Fin c.r)))
      obtain ⟨q, hq⟩ := hdvd
      exact (mem_nonZeroDivisors_iff.mp c.generator_mem_nonZeroDivisors).1 (b j) (by
        calc c.generator * b j = (b j * c.coord (MvPolynomial.X j)) * q := by rw [hq]; ring
          _ = 0 := by rw [hj, zero_mul])
    · simpa using hj
  · rintro ⟨δ, hδ⟩ -
    have hdiv : ∀ k₀ : Fin c.r,
        c.coord (MvPolynomial.X (Fin.castLE c.le k₀)) ∣
          δ (c.coord (MvPolynomial.X (Fin.castLE c.le k₀))) := fun k₀ ↦ by
      let i₀ : Fin c.n := Fin.castLE c.le k₀
      have hgen_mem : δ c.generator ∈ Ideal.span {c.coord (MvPolynomial.X i₀)} := by
        obtain ⟨u, hu⟩ := c.mem_ideal_iff.mp (hδ c.generator (c.mem_ideal_iff.mpr dvd_rfl))
        rw [Ideal.mem_span_singleton]
        refine dvd_trans ?_ ⟨u, hu⟩
        rw [c.generator_eq_prod]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_univ k₀)
      have hsum_gen : δ c.generator = ∑ i : Fin c.n,
          δ (c.coord (MvPolynomial.X i)) *
            coordDeriv c hσ i (c.coord (∏ k : Fin c.r, MvPolynomial.X (Fin.castLE c.le k))) := by
        conv_lhs => rw [derivation_eq_sum_coordDeriv c hσ δ]
        rw [sum_smul_derivation_apply, c.generator_eq_prod, ← map_prod]
      have hterm_mem : ∀ i : Fin c.n, i ≠ i₀ →
          δ (c.coord (MvPolynomial.X i)) *
            coordDeriv c hσ i (c.coord (∏ k : Fin c.r, MvPolynomial.X (Fin.castLE c.le k))) ∈
              Ideal.span {c.coord (MvPolynomial.X i₀)} := fun i hne ↦ by
        rw [coordDeriv_coord_apply, pderiv_prod_castLE]
        split_ifs with hir
        · rw [Ideal.mem_span_singleton]
          refine dvd_mul_of_dvd_right ?_ _
          rw [map_prod]
          have hk₀_mem : k₀ ∈ Finset.univ.erase (⟨i.1, hir⟩ : Fin c.r) :=
            Finset.mem_erase.mpr ⟨fun heq ↦ hne (Fin.ext (congrArg Fin.val heq).symm),
              Finset.mem_univ k₀⟩
          exact Finset.dvd_prod_of_mem _ hk₀_mem
        · simp
      have hi₀_mem : δ (c.coord (MvPolynomial.X i₀)) *
          coordDeriv c hσ i₀ (c.coord (∏ k : Fin c.r, MvPolynomial.X (Fin.castLE c.le k))) ∈
            Ideal.span {c.coord (MvPolynomial.X i₀)} := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at hsum_gen
        have herase_mem : (∑ i ∈ Finset.univ.erase i₀, δ (c.coord (MvPolynomial.X i)) *
            coordDeriv c hσ i (c.coord (∏ k : Fin c.r, MvPolynomial.X (Fin.castLE c.le k)))) ∈
              Ideal.span {c.coord (MvPolynomial.X i₀)} :=
          Submodule.sum_mem _ fun i hi ↦ hterm_mem i (Finset.ne_of_mem_erase hi)
        have htot : δ (c.coord (MvPolynomial.X i₀)) *
            coordDeriv c hσ i₀ (c.coord (∏ k : Fin c.r, MvPolynomial.X (Fin.castLE c.le k))) +
            (∑ i ∈ Finset.univ.erase i₀, δ (c.coord (MvPolynomial.X i)) *
              coordDeriv c hσ i (c.coord (∏ k : Fin c.r, MvPolynomial.X (Fin.castLE c.le k)))) ∈
              Ideal.span {c.coord (MvPolynomial.X i₀)} := hsum_gen ▸ hgen_mem
        simpa only [add_sub_cancel_right] using Ideal.sub_mem _ htot herase_mem
      rw [coordDeriv_coord_apply, pderiv_prod_castLE] at hi₀_mem
      have hi₀_lt : (i₀ : ℕ) < c.r := k₀.2
      simp only [hi₀_lt, ↓reduceDIte] at hi₀_mem
      have hk₀_eq : (⟨i₀.1, hi₀_lt⟩ : Fin c.r) = k₀ := Fin.ext rfl
      rw [hk₀_eq, Ideal.mem_span_singleton] at hi₀_mem
      exact dvd_of_flat_mvPolynomial_X c i₀ (Finset.univ.erase k₀)
        (fun m hm heq ↦ (Finset.ne_of_mem_erase hm) (Fin.castLE_injective c.le heq)) hi₀_mem
    have hcoeff : ∀ i : Fin c.n, ∃ b : R,
        δ (c.coord (MvPolynomial.X i)) = b * logDerivWeight c i := fun i ↦ by
      dsimp [logDerivWeight]
      split_ifs with hir
      · obtain ⟨q, hq⟩ := hdiv ⟨i.1, hir⟩
        exact ⟨q, by rw [mul_comm]; exact hq⟩
      · exact ⟨δ (c.coord (MvPolynomial.X i)), (mul_one _).symm⟩
    choose b hb using hcoeff
    have hδ_eq : (⟨δ, hδ⟩ : logDerivationSubmodule K I) =
        ∑ i : Fin c.n, b i • logDerivElem c hσ i := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [SetLike.val_smul]
      change δ = ∑ i : Fin c.n, b i • (logDerivElem c hσ i : Derivation K R R)
      conv_lhs => rw [derivation_eq_sum_coordDeriv c hσ δ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [logDerivWeight] at hb
      rw [coe_logDerivElem, ← mul_smul, ← hb i]
    rw [hδ_eq]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

@[simp]
theorem logDerivationBasis_apply (c : AlgebraicChart K σ I) (hσ : algebraMap K R = σ)
    (i : Fin c.n) :
    logDerivationBasis c hσ i = logDerivElem c hσ i :=
  Module.Basis.mk_apply _ _ i

/-- Coordinate relation for `logDerivationBasis`: multiplying the `j`-th coefficient of `δ` by
the weight `z_j` (when `j < c.r`) or `1` (otherwise) equals `δ(z_j)`. -/
theorem logDerivationBasis_repr_apply_eq (c : AlgebraicChart K σ I) (hσ : algebraMap K R = σ)
    (δ : logDerivationSubmodule K I) (j : Fin c.n) :
    (if (j : ℕ) < c.r then c.coord (MvPolynomial.X j) else 1) *
        (logDerivationBasis c hσ).repr δ j =
      (δ : Derivation K R R) (c.coord (MvPolynomial.X j)) := by
  classical
  have hsum := congrArg (fun d : logDerivationSubmodule K I ↦
    (d : Derivation K R R) (c.coord (MvPolynomial.X j))) ((logDerivationBasis c hσ).sum_repr δ)
  rw [Submodule.coe_sum] at hsum
  simp only [logDerivationBasis_apply, SetLike.val_smul] at hsum
  rw [sum_smul_derivation_apply] at hsum
  simp only [coe_logDerivElem, smul_apply, smul_eq_mul, coordDeriv_coord_X, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hsum
  split_ifs with hj
  · simp only [hj, ↓reduceIte] at hsum
    rw [mul_comm]
    exact hsum
  · simp only [hj, ↓reduceIte] at hsum
    rw [one_mul]
    exact hsum

end ChartLogBasis

/-! ### 2. Scheme-Level Logarithmic Tangent and Cotangent Sheaves -/

section IhomEval

private noncomputable def ihomEvalUnitLin {X : Scheme.{u}} (M : X.Modules) (V : X.Opens) :
    Γ((ihom M).obj (𝟙_ X.Modules), V) →ₗ[Γ(X, V)] (Γ(M, V) →ₗ[Γ(X, V)] Γ(X, V)) where
  toFun δ :=
    { toFun := fun m ↦
        (((Functor.ihomComparison (Scheme.Modules.sectionsFunctor V) M).app (𝟙_ X.Modules)).hom
          δ).hom m
      map_add' := fun m₁ m₂ ↦ map_add _ m₁ m₂
      map_smul' := fun r m ↦ map_smul _ r m }
  map_add' δ₁ δ₂ := by
    ext m
    change ((((Functor.ihomComparison (Scheme.Modules.sectionsFunctor V) M).app
      (𝟙_ X.Modules)).hom (δ₁ + δ₂)).hom m) = _
    erw [map_add, ModuleCat.hom_add, LinearMap.add_apply]
  map_smul' r δ := by
    ext m
    change ((((Functor.ihomComparison (Scheme.Modules.sectionsFunctor V) M).app
      (𝟙_ X.Modules)).hom (r • δ)).hom m) = _
    erw [map_smul, ModuleCat.hom_smul, LinearMap.smul_apply]

private noncomputable def ihomEvalUnitApp {X : Scheme.{u}} (M : X.Modules) (V : X.Opens)
    (δ : Γ((ihom M).obj (𝟙_ X.Modules), V)) (m : Γ(M, V)) : Γ(X, V) :=
  ihomEvalUnitLin M V δ m

private lemma ihomEvalUnitApp_zero {X : Scheme.{u}} (M : X.Modules) (V : X.Opens) (m : Γ(M, V)) :
    ihomEvalUnitApp M V (0 : Γ((ihom M).obj (𝟙_ X.Modules), V)) m = 0 := by simp [ihomEvalUnitApp]

private lemma ihomEvalUnitApp_add {X : Scheme.{u}} (M : X.Modules) (V : X.Opens)
    (δ₁ δ₂ : Γ((ihom M).obj (𝟙_ X.Modules), V)) (m : Γ(M, V)) :
    ihomEvalUnitApp M V (δ₁ + δ₂) m =
      ihomEvalUnitApp M V δ₁ m + ihomEvalUnitApp M V δ₂ m := by simp [ihomEvalUnitApp]

private lemma ihomEvalUnitApp_smul {X : Scheme.{u}} (M : X.Modules) (V : X.Opens)
    (r : Γ(X, V)) (δ : Γ((ihom M).obj (𝟙_ X.Modules), V)) (m : Γ(M, V)) :
    ihomEvalUnitApp M V (r • δ) m = r * ihomEvalUnitApp M V δ m := by simp [ihomEvalUnitApp]

private lemma sectionsFunctor_μ_eq {X : Scheme.{u}} (V : X.Opens) (M N : X.Modules) :
    Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) M N =
      (Functor.LaxMonoidal.μ (_root_.SheafOfModules.forget X.ringCatSheaf) M N).app (op V) := by
  let F : X.Modules ⥤ PresheafOfModulesOfCommRing.{u} X.presheaf :=
    _root_.SheafOfModules.forget X.ringCatSheaf
  let _ : F.LaxMonoidal := TauCeti.SheafOfModules.forgetLaxMonoidal X.sheaf
  change Functor.LaxMonoidal.μ
      (F ⋙ TauCeti.PresheafOfModulesOfCommRing.evaluation (op V)) M N =
    (Functor.LaxMonoidal.μ F M N).app (op V)
  erw [Functor.LaxMonoidal.comp_μ, TauCeti.PresheafOfModulesOfCommRing.evaluation_μ,
    Category.id_comp]
  rfl

private lemma ihomEvalUnitApp_eq_ev {X : Scheme.{u}} (M : X.Modules) (V : X.Opens)
    (δ : Γ((ihom M).obj (𝟙_ X.Modules), V)) (m : Γ(M, V)) :
    ihomEvalUnitApp M V δ m =
      ((ihom.ev M).app (𝟙_ X.Modules)).app V
        ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) M
          ((ihom M).obj (𝟙_ X.Modules))).hom (m ⊗ₜ[Γ(X, V)] δ)) := by
  have h0 := ConcreteCategory.congr_hom
    (Functor.ihomComparison_ev (Scheme.Modules.sectionsFunctor V) M (𝟙_ X.Modules))
    (m ⊗ₜ[Γ(X, V)] δ)
  simp only [ModuleCat.hom_comp, ModuleCat.ihom_ev_app, ModuleCat.hom_ofHom] at h0
  exact h0

private lemma ihomEvalUnitApp_res {X : Scheme.{u}} (M : X.Modules) {V W : X.Opens}
    (i : W ⟶ V) (δ : Γ((ihom M).obj (𝟙_ X.Modules), V)) (m : Γ(M, V)) :
    ihomEvalUnitApp M W (((ihom M).obj (𝟙_ X.Modules)).presheaf.map i.op δ)
        (M.presheaf.map i.op m) =
      X.presheaf.map i.op (ihomEvalUnitApp M V δ m) := by
  let N : X.Modules := (ihom M).obj (𝟙_ X.Modules)
  let F : X.Modules ⥤ PresheafOfModulesOfCommRing.{u} X.presheaf :=
    _root_.SheafOfModules.forget X.ringCatSheaf
  let _ : F.LaxMonoidal := TauCeti.SheafOfModules.forgetLaxMonoidal X.sheaf
  let φ : F.obj M ⊗ F.obj N ⟶ F.obj (𝟙_ X.Modules) :=
    Functor.LaxMonoidal.μ F M N ≫ F.map ((ihom.ev M).app (𝟙_ X.Modules))
  have hnat := PresheafOfModulesOfCommRing.naturality_apply φ i.op (m ⊗ₜ[Γ(X, V)] δ)
  have hL : ihomEvalUnitApp M V δ m = φ.app (op V) (m ⊗ₜ[Γ(X, V)] δ) := by
    rw [ihomEvalUnitApp_eq_ev, sectionsFunctor_μ_eq]; rfl
  have hR : ihomEvalUnitApp M W (N.presheaf.map i.op δ) (M.presheaf.map i.op m) =
      φ.app (op W) (((PresheafOfModulesOfCommRing.Monoidal.tensorObj (F.obj M)
        (F.obj N)).map i.op) (m ⊗ₜ[Γ(X, V)] δ)) := by
    rw [ihomEvalUnitApp_eq_ev, sectionsFunctor_μ_eq]
    erw [PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul]; rfl
  rw [hL, hR]; exact hnat

private lemma ihomEvalUnitApp_doubleDualMap {X : Scheme.{u}} (M : X.Modules) (V : X.Opens)
    (m : Γ(M, V)) (δ : Γ((ihom M).obj (𝟙_ X.Modules), V)) :
    ihomEvalUnitApp ((ihom M).obj (𝟙_ X.Modules)) V
        ((TauCeti.doubleDualMap M).app V m) δ =
      ihomEvalUnitApp M V δ m := by
  let F := Scheme.Modules.sectionsFunctor V
  let Mdual := (ihom M).obj (𝟙_ X.Modules)
  have h1 := ihomEvalUnitApp_eq_ev Mdual V ((TauCeti.doubleDualMap M).app V m) δ
  have hnat_mor : (𝟙 (F.obj Mdual) ⊗ₘ F.map (TauCeti.doubleDualMap M)) ≫
      Functor.LaxMonoidal.μ F Mdual ((ihom Mdual).obj (𝟙_ X.Modules)) =
      Functor.LaxMonoidal.μ F Mdual M ≫ F.map (Mdual ◁ TauCeti.doubleDualMap M) := by
    rw [← F.map_id, Functor.LaxMonoidal.μ_natural, ← MonoidalCategory.id_tensorHom]
  let δ' : F.obj Mdual := δ
  let m' : F.obj M := m
  have hnat' : (Functor.LaxMonoidal.μ F Mdual ((ihom Mdual).obj (𝟙_ X.Modules))).hom
      (δ ⊗ₜ[Γ(X, V)] (TauCeti.doubleDualMap M).app V m) =
      (F.map (Mdual ◁ TauCeti.doubleDualMap M)).hom
        ((Functor.LaxMonoidal.μ F Mdual M).hom (δ ⊗ₜ[Γ(X, V)] m)) := by
    have h0 := congrArg (fun f ↦ ModuleCat.Hom.hom f (δ' ⊗ₜ[Γ(X, V)] m')) hnat_mor
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, CategoryTheory.id_apply] at h0
    exact h0
  have hbr' : (F.map (β_ Mdual M).hom).hom ((Functor.LaxMonoidal.μ F Mdual M).hom
      (δ ⊗ₜ[Γ(X, V)] m)) =
      (Functor.LaxMonoidal.μ F M Mdual).hom (m ⊗ₜ[Γ(X, V)] δ) := by
    have h0 := congrArg (fun f ↦ ModuleCat.Hom.hom f (δ' ⊗ₜ[Γ(X, V)] m'))
      (Functor.LaxBraided.braided (F := F) Mdual M)
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      ModuleCat.MonoidalCategory.braiding_hom_apply] at h0
    exact h0
  rw [h1]
  change (F.map ((ihom.ev Mdual).app (𝟙_ X.Modules))).hom
      ((Functor.LaxMonoidal.μ F Mdual ((ihom Mdual).obj (𝟙_ X.Modules))).hom
        (δ ⊗ₜ[Γ(X, V)] (TauCeti.doubleDualMap M).app V m)) = _
  rw [hnat', ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← F.map_comp,
    TauCeti.whiskerLeft_doubleDualMap_comp_ev, F.map_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, hbr', ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    ihomEvalUnitApp_eq_ev]
  rfl

private lemma ihomEvalUnitApp_pre {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N)
    (U : X.Opens) (φ : Γ((ihom N).obj (𝟙_ X.Modules), U)) (m : Γ(M, U)) :
    ihomEvalUnitApp M U (((Scheme.Modules.sectionsFunctor U).map
        ((MonoidalClosed.pre f).app (𝟙_ X.Modules))).hom φ) m =
      ihomEvalUnitApp N U φ (Scheme.Modules.Hom.app f U m) := by
  let F := Scheme.Modules.sectionsFunctor U
  have hc := congrArg (fun S ↦ S.app (𝟙_ X.Modules)) (Functor.ihomComparison_whiskerLeft (F := F) f)
  change ((F.ihomComparison N).app (𝟙_ X.Modules) ≫
      (MonoidalClosed.pre (F.map f)).app (F.obj (𝟙_ X.Modules))) =
    (F.map ((MonoidalClosed.pre f).app (𝟙_ X.Modules)) ≫
      (F.ihomComparison M).app (𝟙_ X.Modules)) at hc
  have hφ := congrArg (fun l : _ ⟶ _ ↦ (l.hom φ).hom m) hc
  simp only [ModuleCat.hom_comp] at hφ
  exact hφ.symm

private lemma isIso_ihomComparison_sectionsFunctor_unit {X : Scheme.{u}}
    (E : FiniteLocallyFreeSheaf X) {U : X.Opens} (hU : IsAffineOpen U) :
    IsIso (((Functor.ihomComparison (Scheme.Modules.sectionsFunctor U) E.obj).app
      (𝟙_ X.Modules))) := by
  let P : ObjectProperty X.Modules := _root_.SheafOfModules.isQuasicoherent X.ringCatSheaf
  let _ : P.IsMonoidal := Scheme.Modules.isMonoidal_isQuasicoherent X
  let ι : P.FullSubcategory ⥤ X.Modules := P.ι
  let F : X.Modules ⥤ ModuleCat Γ(X, U) := Scheme.Modules.sectionsFunctor U
  let F_qc : P.FullSubcategory ⥤ ModuleCat Γ(X, U) := ι ⋙ F
  let _ : ι.LaxMonoidal :=
    { ε := 𝟙 _, μ := fun _ _ ↦ 𝟙 _, μ_natural_left := fun _ _ ↦ rfl,
      μ_natural_right := fun _ _ ↦ rfl,
      associativity := fun _ _ _ ↦ by
        dsimp
        rw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id,
          Category.id_comp, Category.id_comp, Category.id_comp]
        erw [Category.comp_id]
        rfl
      left_unitality := fun _ ↦ by
        dsimp; rw [MonoidalCategory.id_whiskerRight, Category.id_comp]; rfl
      right_unitality := fun _ ↦ by
        dsimp; rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]; rfl }
  let _ : F_qc.LaxMonoidal := Functor.LaxMonoidal.comp ι F
  have : IsIso (Functor.LaxMonoidal.ε F) := by
    rw [Scheme.Modules.sectionsFunctor_ε]; exact IsIso.id _
  have : IsIso (Functor.LaxMonoidal.ε F_qc) := by
    change IsIso (Functor.LaxMonoidal.ε (ι ⋙ F)); rw [Functor.LaxMonoidal.comp_ε]; infer_instance
  have (A B : P.FullSubcategory) : IsIso (Functor.LaxMonoidal.μ F_qc A B) := by
    have : A.obj.IsQuasicoherent := A.2; have : B.obj.IsQuasicoherent := B.2
    have : IsIso (Functor.LaxMonoidal.μ F A.obj B.obj) := isIso_sectionsFunctor_μ hU A.obj B.obj
    change IsIso (Functor.LaxMonoidal.μ F A.obj B.obj ≫ F.map (𝟙 (A.obj ⊗ B.obj)))
    rw [F.map_id, Category.comp_id]; infer_instance
  let _ : F_qc.Monoidal := Functor.Monoidal.ofLaxMonoidal F_qc
  let D_qc : P.FullSubcategory :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.toQuasicoherent X).obj
      (FiniteLocallyFreeSheaf.dual E)
  let Y_qc : P.FullSubcategory :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.toQuasicoherent X).obj E
  let _ : ExactPairing D_qc.obj Y_qc.obj := FiniteLocallyFreeSheaf.exactPairingDualObj E
  let _ : ExactPairing D_qc Y_qc := ObjectProperty.exactPairingFullSubcategory D_qc Y_qc
  let _ : ExactPairing (F_qc.obj D_qc) (F_qc.obj Y_qc) := F_qc.mapExactPairing D_qc Y_qc
  have hev : ε_ (F_qc.obj D_qc) (F_qc.obj Y_qc) =
      Functor.LaxMonoidal.μ F Y_qc.obj D_qc.obj ≫
        F.map ((ihom.ev Y_qc.obj).app (𝟙_ X.Modules)) ≫ inv (Functor.LaxMonoidal.ε F) := by
    rw [F_qc.mapExactPairing_evaluation D_qc Y_qc]
    have hε : ι.map (ε_ D_qc Y_qc) = (ihom.ev Y_qc.obj).app (𝟙_ X.Modules) := by
      have h1 : (ε_ D_qc Y_qc).hom = ε_ D_qc.obj Y_qc.obj :=
        ObjectProperty.exactPairingFullSubcategory_evaluation_hom D_qc Y_qc
      have h2 : (ε_ (FiniteLocallyFreeSheaf.dual E) E).hom = ε_ D_qc.obj Y_qc.obj := by
        rw [ObjectProperty.exactPairingFullSubcategory_evaluation_hom]; rfl
      exact h1.trans (h2.symm.trans (FiniteLocallyFreeSheaf.evaluation_leftDual_hom E))
    have hμ : Functor.LaxMonoidal.μ ι Y_qc D_qc = 𝟙 _ := rfl
    have hε0 : Functor.LaxMonoidal.ε ι = 𝟙 _ := rfl
    have hη : inv (Functor.LaxMonoidal.ε F_qc) = inv (Functor.LaxMonoidal.ε F) := by
      refine IsIso.inv_eq_of_hom_inv_id ?_
      change Functor.LaxMonoidal.ε (ι ⋙ F) ≫ inv (Functor.LaxMonoidal.ε F) = 𝟙 _
      rw [Functor.LaxMonoidal.comp_ε, hε0, F.map_id, Category.comp_id, IsIso.hom_inv_id]
    change Functor.LaxMonoidal.μ F_qc Y_qc D_qc ≫ F_qc.map (ε_ D_qc Y_qc) ≫
        inv (Functor.LaxMonoidal.ε F_qc) = _
    rw [Functor.LaxMonoidal.comp_μ, hμ, F.map_id, Category.comp_id]
    change Functor.LaxMonoidal.μ F Y_qc.obj D_qc.obj ≫
        F.map (ι.map (ε_ D_qc Y_qc)) ≫ inv (Functor.LaxMonoidal.ε F_qc) = _
    rw [hε, hη]
  have hcomp : (F.ihomComparison Y_qc.obj).app (𝟙_ X.Modules) ≫
      (ihom (F_qc.obj Y_qc)).map (inv (Functor.LaxMonoidal.ε F)) =
      (TauCeti.ihomUnitIso (F_qc.obj D_qc) (F_qc.obj Y_qc)).inv := by
    apply MonoidalClosed.uncurry_injective
    rw [TauCeti.ihomUnitIso_inv, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_eq,
      MonoidalCategory.whiskerLeft_comp_assoc, ihom.ev_naturality]
    change F.obj Y_qc.obj ◁ (F.ihomComparison Y_qc.obj).app (𝟙_ X.Modules) ≫
      (ihom.ev (F.obj Y_qc.obj)).app (F.obj (𝟙_ X.Modules)) ≫
        inv (Functor.LaxMonoidal.ε F) = _
    rw [Functor.ihomComparison_ev_assoc]
    exact hev.symm
  let _ : IsIso (((Scheme.Modules.sectionsFunctor U).ihomComparison E.obj).app (𝟙_ X.Modules) ≫
      (ihom (F.obj E.obj)).map (inv (Functor.LaxMonoidal.ε F))) := hcomp ▸ inferInstance
  exact IsIso.of_isIso_comp_right
    (((Scheme.Modules.sectionsFunctor U).ihomComparison E.obj).app (𝟙_ X.Modules))
    ((ihom (F.obj E.obj)).map (inv (Functor.LaxMonoidal.ε F)))

end IhomEval

section SchemeLogSheaves

variable (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))] (D : X.IdealSheafData)

/-- The `𝒪_X`-submodule of `(ihom (X.relativeDifferentials K)).obj (𝟙_ X.Modules)` consisting of
local derivations preserving `D`, i.e., sending `(X.universalDerivation K).d f` to `D.sections V`
for all `V ≤ U` and `f ∈ D.sections V`. -/
noncomputable def logTangentSubmodule :
    ((ihom (X.relativeDifferentials K)).obj (𝟙_ X.Modules)).Submodule where
  obj U :=
    let T : X.Modules := (ihom (X.relativeDifferentials K)).obj (𝟙_ X.Modules)
    { carrier := { δ : Γ(T, U.unop) |
        ∀ (V : X.Opens) (i : V ⟶ U.unop) (f : Γ(X, V)), f ∈ D.sections V →
          ihomEvalUnitApp (X.relativeDifferentials K) V (T.presheaf.map i.op δ)
            ((X.universalDerivation K).d f) ∈ D.sections V }
      zero_mem' V i f _ := by
        have hm : T.presheaf.map i.op (0 : Γ(T, U.unop)) = 0 := map_zero _
        have hz : ihomEvalUnitApp (X.relativeDifferentials K) V (T.presheaf.map i.op 0)
            ((X.universalDerivation K).d f) = 0 :=
          (congrArg (fun t ↦ ihomEvalUnitApp (X.relativeDifferentials K) V t
            ((X.universalDerivation K).d f)) hm).trans (ihomEvalUnitApp_zero _ _ _)
        change ihomEvalUnitApp (X.relativeDifferentials K) V (T.presheaf.map i.op 0)
          ((X.universalDerivation K).d f) ∈ D.sections V
        rw [hz]; exact (D.sections V).zero_mem
      add_mem' {δ₁ δ₂} h₁ h₂ V i f hf := by
        have hm : T.presheaf.map i.op (δ₁ + δ₂) =
            T.presheaf.map i.op δ₁ + T.presheaf.map i.op δ₂ := map_add _ δ₁ δ₂
        have ha := (congrArg (fun t ↦ ihomEvalUnitApp (X.relativeDifferentials K) V t
          ((X.universalDerivation K).d f)) hm).trans (ihomEvalUnitApp_add _ _ _ _ _)
        change ihomEvalUnitApp (X.relativeDifferentials K) V (T.presheaf.map i.op (δ₁ + δ₂))
          ((X.universalDerivation K).d f) ∈ D.sections V
        rw [ha]; exact (D.sections V).add_mem (h₁ V i f hf) (h₂ V i f hf)
      smul_mem' r {δ} h V i f hf := by
        have hm : T.presheaf.map i.op (r • δ) =
            X.presheaf.map i.op r • T.presheaf.map i.op δ := Scheme.Modules.map_smul T i r δ
        have hs := (congrArg (fun t ↦ ihomEvalUnitApp (X.relativeDifferentials K) V t
          ((X.universalDerivation K).d f)) hm).trans (ihomEvalUnitApp_smul _ _ _ _ _)
        change ihomEvalUnitApp (X.relativeDifferentials K) V (T.presheaf.map i.op (r • δ))
          ((X.universalDerivation K).d f) ∈ D.sections V
        rw [hs]; exact (D.sections V).mul_mem_left _ (h V i f hf) }
  map {U V} g {δ} hδ W h f hf := by
    let T : X.Modules := (ihom (X.relativeDifferentials K)).obj (𝟙_ X.Modules)
    have hres : (T.presheaf.map h.op) (T.presheaf.map g.unop.op δ) =
        T.presheaf.map (h ≫ g.unop).op δ := by
      change (T.presheaf.map g.unop.op ≫ T.presheaf.map h.op) δ = _
      rw [← T.presheaf.map_comp, ← op_comp]
    change ihomEvalUnitApp (X.relativeDifferentials K) W
      (T.presheaf.map h.op (T.presheaf.map g.unop.op δ)) ((X.universalDerivation K).d f) ∈
      D.sections W
    rw [hres]; exact hδ W (h ≫ g.unop) f hf
  isSheaf {U} s hs V j f hf := by
    refine D.mem_sections_of_forall_exists fun x hxV ↦ ?_
    obtain ⟨W, i, hWmem, hxW⟩ := hs x (j.le hxV)
    refine ⟨V ⊓ W, homOfLE inf_le_left, ⟨hxV, hxW⟩, ?_⟩
    let k : V ⊓ W ⟶ V := homOfLE inf_le_left
    let h' : V ⊓ W ⟶ W := homOfLE inf_le_right
    let T : X.Modules := (ihom (X.relativeDifferentials K)).obj (𝟙_ X.Modules)
    have hres_s : T.presheaf.map k.op (T.presheaf.map j.op s) =
        T.presheaf.map h'.op (T.presheaf.map i.op s) := by
      change (T.presheaf.map j.op ≫ T.presheaf.map k.op) s =
        (T.presheaf.map i.op ≫ T.presheaf.map h'.op) s
      rw [← T.presheaf.map_comp, ← T.presheaf.map_comp, ← op_comp, ← op_comp,
        show (k ≫ j : V ⊓ W ⟶ U.unop) = h' ≫ i from Subsingleton.elim _ _]
    have hd : (X.relativeDifferentials K).presheaf.map k.op ((X.universalDerivation K).d f) =
        (X.universalDerivation K).d (X.presheaf.map k.op f) :=
      ((X.universalDerivation K).d_map k.op f).symm
    have heq := (ihomEvalUnitApp_res (X.relativeDifferentials K) k (T.presheaf.map j.op s)
      ((X.universalDerivation K).d f)).symm.trans
      (congrArg₂ (ihomEvalUnitApp (X.relativeDifferentials K) (V ⊓ W)) hres_s hd)
    rw [heq]; exact hWmem (V ⊓ W) h' (X.presheaf.map k.op f) (D.map_mem_sections k hf)

/-- Definitional unfolding of `logTangentSubmodule`. -/
theorem logTangentSubmodule_def :
    logTangentSubmodule K X D =
      { obj := fun U ↦ (logTangentSubmodule K X D).obj U
        map := fun g ↦ (logTangentSubmodule K X D).map g
        isSheaf := (logTangentSubmodule K X D).isSheaf } := by rfl

/-- Membership in `(logTangentSubmodule K X D).toSubmodule.obj (op U)`. -/
@[simp]
theorem mem_logTangentSubmodule_iff (U : X.Opens)
    (δ : Γ((ihom (X.relativeDifferentials K)).obj (𝟙_ X.Modules), U)) :
    δ ∈ (logTangentSubmodule K X D).toSubmodule.obj (op U) ↔
      ∀ (V : X.Opens) (i : V ⟶ U) (f : Γ(X, V)), f ∈ D.sections V →
        (((Functor.ihomComparison (Scheme.Modules.sectionsFunctor V)
          (X.relativeDifferentials K)).app (𝟙_ X.Modules)).hom
            (((ihom (X.relativeDifferentials K)).obj (𝟙_ X.Modules)).presheaf.map i.op δ)).hom
          ((X.universalDerivation K).d f) ∈ D.sections V := by rfl

/-- The **logarithmic tangent sheaf** `𝒯_X(-log D)` of derivations preserving `D`. -/
noncomputable def logTangentSheaf : X.Modules := (logTangentSubmodule K X D).toSheafOfModules

/-- Definitional unfolding of `logTangentSheaf`. -/
theorem logTangentSheaf_def :
    logTangentSheaf K X D = (logTangentSubmodule K X D).toSheafOfModules := by rfl

/-- The canonical inclusion `logTangentSheaf K X D ⟶ (ihom (X.relativeDifferentials K)).obj 𝒪_X`.
-/
noncomputable def logTangentι :
    logTangentSheaf K X D ⟶ (ihom (X.relativeDifferentials K)).obj (𝟙_ X.Modules) :=
  (eqToIso (logTangentSheaf_def K X D)).hom ≫ (logTangentSubmodule K X D).ι

/-- Definitional unfolding of `logTangentι`. -/
theorem logTangentι_def :
    logTangentι K X D =
      (eqToIso (logTangentSheaf_def K X D)).hom ≫ (logTangentSubmodule K X D).ι := by rfl

instance instMono_logTangentι : Mono (logTangentι K X D) :=
  (_root_.SheafOfModules.forget X.ringCatSheaf).mono_of_mono_map
    (PresheafOfModules.mono_of_injective fun _ _ _ h ↦ Subtype.ext h)

/-- When `X` is smooth over `K`, `logTangentSheaf K X D` embeds into
`(relativeTangentSheaf K X).obj`. -/
noncomputable def logTangentToRelativeTangent [Smooth (X ↘ Spec (.of K))] :
    logTangentSheaf K X D ⟶ (relativeTangentSheaf K X).obj :=
  logTangentι K X D ≫ (eqToIso (relativeTangentSheaf_obj K X).symm).hom

/-- Definitional unfolding of `logTangentToRelativeTangent`. -/
theorem logTangentToRelativeTangent_def [Smooth (X ↘ Spec (.of K))] :
    logTangentToRelativeTangent K X D =
      logTangentι K X D ≫ (eqToIso (relativeTangentSheaf_obj K X).symm).hom := by rfl

instance instMono_logTangentToRelativeTangent [Smooth (X ↘ Spec (.of K))] :
    Mono (logTangentToRelativeTangent K X D) := by
  rw [logTangentToRelativeTangent_def]
  have : Mono (eqToIso (C := X.Modules) (relativeTangentSheaf_obj K X).symm).hom := inferInstance
  exact mono_comp _ _

/-- The **logarithmic cotangent sheaf** `Ω¹_X(log D) := (𝒯_X(-log D))^∨`. -/
noncomputable def logCotangentSheaf : X.Modules := (ihom (logTangentSheaf K X D)).obj (𝟙_ X.Modules)

/-- Definitional unfolding of `logCotangentSheaf`. -/
theorem logCotangentSheaf_def :
    logCotangentSheaf K X D = (ihom (logTangentSheaf K X D)).obj (𝟙_ X.Modules) := by rfl

/-- The canonical morphism `Ω¹_{X/K} ⟶ Ω¹_X(log D)` obtained by composing the double-dual map
`Ω¹_{X/K} ⟶ (Ω¹_{X/K})^∨∨` with the dual of `logTangentι`. -/
noncomputable def cotangentToLogCotangent :
    X.relativeDifferentials K ⟶ logCotangentSheaf K X D :=
  TauCeti.doubleDualMap (X.relativeDifferentials K) ≫
    (MonoidalClosed.pre (logTangentι K X D)).app (𝟙_ X.Modules) ≫
    (eqToIso (logCotangentSheaf_def K X D).symm).hom

/-- Definitional unfolding of `cotangentToLogCotangent`. -/
theorem cotangentToLogCotangent_def :
    cotangentToLogCotangent K X D =
      TauCeti.doubleDualMap (X.relativeDifferentials K) ≫
        (MonoidalClosed.pre (logTangentι K X D)).app (𝟙_ X.Modules) ≫
        (eqToIso (logCotangentSheaf_def K X D).symm).hom := by rfl

/-- On smooth `X / K`, the double-dual map on `X.relativeDifferentials K` is an isomorphism. -/
theorem isIso_doubleDualMap_relativeDifferentials [Smooth (X ↘ Spec (.of K))] :
    IsIso (TauCeti.doubleDualMap (X.relativeDifferentials K)) := by
  let _ : ExactPairing ((ihom (X.relativeDifferentials K)).obj (𝟙_ X.Modules))
      (X.relativeDifferentials K) := by
    have h0 := FiniteLocallyFreeSheaf.exactPairingDualObj
      (FiniteLocallyFreeSheaf.relativeDifferentials K X)
    rw [FiniteLocallyFreeSheaf.dual_obj, FiniteLocallyFreeSheaf.relativeDifferentials_obj] at h0
    exact h0
  exact TauCeti.isIso_doubleDualMap_of_exactPairing
    ((ihom (X.relativeDifferentials K)).obj (𝟙_ X.Modules))

section AffineChartComparison

variable {X D}

private noncomputable def unitSectionsEquiv {X : Scheme.{u}} (U : X.Opens) :
    Γ(𝟙_ X.Modules, U) ≃ₗ[Γ(X, U)] Γ(X, U) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- On an affine open `U` of smooth `X / K`, sections of `(relativeDifferentials K X).dual`
identify `Γ(X, U)`-linearly with `K`-derivations `Derivation K Γ(X, U) Γ(X, U)`. -/
noncomputable def tangentSectionsEquiv [Smooth (X ↘ Spec (.of K))] (U : X.affineOpens) :
    let : Algebra K Γ(X, U) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
    Γ((ihom (X.relativeDifferentials K)).obj (𝟙_ X.Modules), U) ≃ₗ[Γ(X, U)]
      Derivation K Γ(X, U) Γ(X, U) :=
  let : Algebra K Γ(X, U) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
  let _ : IsIso (((Functor.ihomComparison (Scheme.Modules.sectionsFunctor U.1)
      (X.relativeDifferentials K)).app (𝟙_ X.Modules))) :=
    (FiniteLocallyFreeSheaf.relativeDifferentials_obj K X) ▸
      isIso_ihomComparison_sectionsFunctor_unit
        (FiniteLocallyFreeSheaf.relativeDifferentials K X) U.2
  let eIso := (asIso (((Functor.ihomComparison (Scheme.Modules.sectionsFunctor U.1)
      (X.relativeDifferentials K)).app (𝟙_ X.Modules)))).toLinearEquiv
  let eHom : ((ihom ((Scheme.Modules.sectionsFunctor U.1).obj (X.relativeDifferentials K))).obj
        ((Scheme.Modules.sectionsFunctor U.1).obj (𝟙_ X.Modules))) ≃ₗ[Γ(X, U)]
      (Γ(X.relativeDifferentials K, U) →ₗ[Γ(X, U)] Γ(𝟙_ X.Modules, U.1)) :=
    { toFun := ModuleCat.Hom.hom, invFun := ModuleCat.ofHom, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let eDiff : (Γ(X.relativeDifferentials K, U) →ₗ[Γ(X, U)] Γ(𝟙_ X.Modules, U.1)) ≃ₗ[Γ(X, U)]
      (Ω[Γ(X, U)⁄K] →ₗ[Γ(X, U)] Γ(X, U)) :=
    LinearEquiv.arrowCongr (TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv K X U).symm
      (unitSectionsEquiv U.1)
  (eIso.trans eHom).trans (eDiff.trans (KaehlerDifferential.linearMapEquivDerivation K Γ(X, U)))

/-- Evaluating `tangentSectionsEquiv K U δ` on `a : Γ(X, U)` equals the evaluation pairing
on `(X.universalDerivation K).d a`. -/
@[simp]
theorem tangentSectionsEquiv_apply [Smooth (X ↘ Spec (.of K))] (U : X.affineOpens)
    (δ : Γ((ihom (X.relativeDifferentials K)).obj (𝟙_ X.Modules), U)) (a : Γ(X, U)) :
    let : Algebra K Γ(X, U) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
    tangentSectionsEquiv K U δ a =
      ((((Functor.ihomComparison (Scheme.Modules.sectionsFunctor U.1)
        (X.relativeDifferentials K)).app (𝟙_ X.Modules)).hom δ).hom
          ((X.universalDerivation K).d a) : Γ(X, U)) := by
  dsimp only
  let : Algebra K Γ(X, U) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
  change (KaehlerDifferential.linearMapEquivDerivation K Γ(X, U)) _ a = _
  rw [KaehlerDifferential.linearMapEquivDerivation_apply_apply]
  change (TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv K X U).symm.arrowCongr
      (unitSectionsEquiv U.1) _ (KaehlerDifferential.D K Γ(X, U) a) = _
  rw [LinearEquiv.arrowCongr_apply, LinearEquiv.symm_symm,
    TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv_D]
  rfl

private lemma mem_logTangentSubmodule_iff_mem_logDerivationSubmodule
    [Smooth (X ↘ Spec (.of K))] (U : X.affineOpens)
    (δ : Γ((ihom (X.relativeDifferentials K)).obj (𝟙_ X.Modules), U)) :
    let : Algebra K Γ(X, U) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
    δ ∈ (logTangentSubmodule K X D).toSubmodule.obj (op U.1) ↔
      tangentSectionsEquiv K U δ ∈ logDerivationSubmodule K (D.ideal U) := by
  dsimp only
  let : Algebra K Γ(X, U) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
  rw [mem_logTangentSubmodule_iff, mem_logDerivationSubmodule_iff]
  refine ⟨fun h f hf ↦ ?_, fun h V i f hf ↦ ?_⟩
  · rw [tangentSectionsEquiv_apply, ← D.sections_eq_ideal U]
    rw [← D.sections_eq_ideal U] at hf
    have h1 := h U.1 (𝟙 U.1) f hf
    let T := (ihom (X.relativeDifferentials K)).obj (𝟙_ X.Modules)
    have hid : T.presheaf.map (𝟙 U.1).op δ = δ := by
      rw [op_id, T.presheaf.map_id]
      rfl
    rwa [hid] at h1
  · refine D.mem_sections_of_forall_exists fun x hxV ↦ ?_
    obtain ⟨r, hrV, hxr⟩ := U.2.exists_basicOpen_le ⟨x, hxV⟩ (i.le hxV)
    let Waff : X.affineOpens := X.affineBasicOpen r
    refine ⟨Waff.1, homOfLE hrV, hxr, ?_⟩
    let j : Waff.1 ⟶ U.1 := homOfLE (X.basicOpen_le r)
    let k : Waff.1 ⟶ V := homOfLE hrV
    let res : Γ(X, U) →+* Γ(X, Waff.1) := (X.presheaf.map j.op).hom
    let T := (ihom (X.relativeDifferentials K)).obj (𝟙_ X.Modules)
    let φW := ihomEvalUnitLin (X.relativeDifferentials K) Waff.1 (T.presheaf.map j.op δ)
    have hkj : (k ≫ i : Waff.1 ⟶ U.1) = j := Subsingleton.elim _ _
    have heq_res : X.presheaf.map k.op (ihomEvalUnitApp (X.relativeDifferentials K) V
        (T.presheaf.map i.op δ) ((X.universalDerivation K).d f)) =
        φW ((X.universalDerivation K).d (X.presheaf.map k.op f)) := by
      have hres := ihomEvalUnitApp_res (X.relativeDifferentials K) k (T.presheaf.map i.op δ)
        ((X.universalDerivation K).d f)
      have hT : T.presheaf.map k.op (T.presheaf.map i.op δ) = T.presheaf.map j.op δ := by
        rw [← Functor.map_comp_apply, ← op_comp, hkj]
      rw [← hres, hT, (X.universalDerivation K).d_map]
      rfl
    change X.presheaf.map k.op (ihomEvalUnitApp (X.relativeDifferentials K) V
        (T.presheaf.map i.op δ) ((X.universalDerivation K).d f)) ∈ D.sections Waff.1
    rw [heq_res]
    have hmapW : Ideal.map res (D.ideal U) = D.ideal Waff := D.map_ideal_basicOpen U r
    have hmemW : (X.presheaf.map k.op f : Γ(X, Waff.1)) ∈ Ideal.map res (D.ideal U) := by
      have hm : (X.presheaf.map k.op f : Γ(X, Waff.1)) ∈ D.sections Waff.1 :=
        D.map_mem_sections k hf
      rwa [D.sections_eq_ideal Waff, ← hmapW] at hm
    rw [D.sections_eq_ideal Waff]
    refine Submodule.span_induction
      (p := fun s _ ↦ φW ((X.universalDerivation K).d s) ∈ D.ideal Waff)
      ?_ ?_ ?_ ?_ hmemW
    · rintro _ ⟨a, ha, rfl⟩
      have hres_a : φW ((X.universalDerivation K).d (res a)) =
          res (tangentSectionsEquiv K U δ a) := by
        have hd : (X.universalDerivation K).d (res a) =
            (X.relativeDifferentials K).presheaf.map j.op ((X.universalDerivation K).d a) :=
          (X.universalDerivation K).d_map j.op a
        have hres := ihomEvalUnitApp_res (X.relativeDifferentials K) j δ
          ((X.universalDerivation K).d a)
        have hstep := (congrArg (ihomEvalUnitApp (X.relativeDifferentials K) Waff.1
          (T.presheaf.map j.op δ)) hd).trans hres
        change ihomEvalUnitApp (X.relativeDifferentials K) Waff.1 (T.presheaf.map j.op δ)
          ((X.universalDerivation K).d (res a)) = _
        rw [hstep, tangentSectionsEquiv_apply]; rfl
      rw [hres_a, ← D.sections_eq_ideal Waff]
      exact D.map_mem_sections j (by
        rw [D.sections_eq_ideal U]; exact h a ha)
    · have hd0 : (X.universalDerivation K).d (0 : Γ(X, Waff.1)) = 0 := by
        have h0 := (X.universalDerivation K).d_mul (0 : Γ(X, Waff.1)) 0
        rw [mul_zero, zero_smul, add_zero] at h0; exact h0
      rw [show φW ((X.universalDerivation K).d 0) = 0 by rw [hd0]; exact φW.map_zero]
      exact (D.ideal Waff).zero_mem
    · intro x y _ _ hx hy
      rw [show φW ((X.universalDerivation K).d (x + y)) =
          φW ((X.universalDerivation K).d x) + φW ((X.universalDerivation K).d y) by
        rw [map_add]; exact φW.map_add _ _]
      exact (D.ideal Waff).add_mem hx hy
    · intro c x hxmem hx
      have hleib : φW ((X.universalDerivation K).d (c • x)) =
          c * φW ((X.universalDerivation K).d x) +
            x * φW ((X.universalDerivation K).d c) := by
        rw [smul_eq_mul, (X.universalDerivation K).d_mul]
        refine (φW.map_add _ _).trans ?_
        erw [LinearMap.map_smul, LinearMap.map_smul]
        rw [smul_eq_mul, smul_eq_mul]
      rw [hleib]
      exact (D.ideal Waff).add_mem ((D.ideal Waff).mul_mem_left c hx)
        ((D.ideal Waff).mul_mem_right _ (hmapW ▸ hxmem))

/-- On an affine open `U` of smooth `X / K`, sections of `logTangentSheaf K X D` identify
`Γ(X, U)`-linearly with `logDerivationSubmodule K (D.ideal U)`. -/
noncomputable def logTangentSectionsEquiv [Smooth (X ↘ Spec (.of K))] (U : X.affineOpens) :
    let : Algebra K Γ(X, U) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
    Γ(logTangentSheaf K X D, U) ≃ₗ[Γ(X, U)] logDerivationSubmodule K (D.ideal U) :=
  let : Algebra K Γ(X, U) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
  { toFun s := ⟨tangentSectionsEquiv K U (Scheme.Modules.Hom.app (logTangentι K X D) U.1 s),
      (mem_logTangentSubmodule_iff_mem_logDerivationSubmodule K U _).mp s.2⟩
    invFun d := ⟨(tangentSectionsEquiv K U).symm d.1,
      (mem_logTangentSubmodule_iff_mem_logDerivationSubmodule K U _).mpr (by
        simpa only [LinearEquiv.apply_symm_apply] using d.2)⟩
    left_inv s := Subtype.ext ((tangentSectionsEquiv K U).left_inv s.1)
    right_inv d := Subtype.ext ((tangentSectionsEquiv K U).right_inv d.1)
    map_add' s₁ s₂ := Subtype.ext (by
      have ha : Scheme.Modules.Hom.app (logTangentι K X D) U.1 (s₁ + s₂) =
          Scheme.Modules.Hom.app (logTangentι K X D) U.1 s₁ +
            Scheme.Modules.Hom.app (logTangentι K X D) U.1 s₂ :=
        (Scheme.Modules.Hom.app (logTangentι K X D) U.1).hom.map_add s₁ s₂
      change tangentSectionsEquiv K U (Scheme.Modules.Hom.app (logTangentι K X D) U.1 (s₁ + s₂)) =
        _
      rw [ha, (tangentSectionsEquiv K U).map_add]; rfl)
    map_smul' r s := Subtype.ext (by
      have hs : Scheme.Modules.Hom.app (logTangentι K X D) U.1 (r • s) =
          r • Scheme.Modules.Hom.app (logTangentι K X D) U.1 s :=
        Scheme.Modules.Hom.app_smul (logTangentι K X D) r s
      change tangentSectionsEquiv K U (Scheme.Modules.Hom.app (logTangentι K X D) U.1 (r • s)) =
        _
      rw [hs, (tangentSectionsEquiv K U).map_smul]; rfl) }

@[simp]
theorem logTangentSectionsEquiv_apply [Smooth (X ↘ Spec (.of K))] (U : X.affineOpens)
    (s : Γ(logTangentSheaf K X D, U)) :
    let : Algebra K Γ(X, U) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
    (logTangentSectionsEquiv K U s : Derivation K Γ(X, U) Γ(X, U)) =
      tangentSectionsEquiv K U (Scheme.Modules.Hom.app (logTangentι K X D) U.1 s) := by
  rfl

private lemma isLocalizedModule_basicOpenRestrict_of_chart [Smooth (X ↘ Spec (.of K))]
    (U : X.affineOpens)
    (c : AlgebraicChart K (((X.baseRingToStructurePresheaf K).app (op U.1)).hom) (D.ideal U))
    (f : Γ(X, U)) :
    IsLocalizedModule.Away f ((logTangentSheaf K X D).basicOpenRestrict f) := by
  classical
  let W : X.affineOpens := X.affineBasicOpen f
  let j₀ : X.basicOpen f ⟶ U.1 := homOfLE (X.basicOpen_le f)
  let res₀ : Γ(X, U) →+* Γ(X, X.basicOpen f) := (X.presheaf.map j₀.op).hom
  let : Algebra Γ(X, U) Γ(X, X.basicOpen f) := res₀.toAlgebra
  have : IsLocalization.Away f Γ(X, X.basicOpen f) := U.2.isLocalization_basicOpen f
  have hres_etale : res₀.Etale :=
    RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway f)
  let j : W.1 ⟶ U.1 := homOfLE (X.basicOpen_le f)
  let res : Γ(X, U) →+* Γ(X, W) := (X.presheaf.map j.op).hom
  let cW : AlgebraicChart K (((X.baseRingToStructurePresheaf K).app (op W.1)).hom) (D.ideal W) :=
    { n := c.n
      r := c.r
      le := c.le
      coord := res.comp c.coord
      coord_comp_C := by
        rw [RingHom.comp_assoc, c.coord_comp_C, ← CommRingCat.hom_comp,
          ← (X.baseRingToStructurePresheaf K).naturality]; rfl
      etale := hres_etale.comp c.etale
      ideal_eq := by
        have h1 := congrArg (Ideal.map res) c.ideal_eq
        have h0 : (D.ideal U).map res = D.ideal W := D.map_ideal_basicOpen U f
        rw [← h0, h1, Ideal.map_span, Set.image_singleton]; rfl }
  let : Algebra K Γ(X, U) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
  let : Algebra K Γ(X, W) := ((X.baseRingToStructurePresheaf K).app (op W.1)).hom.toAlgebra
  let eU := logTangentSectionsEquiv K (D := D) U
  let eW := logTangentSectionsEquiv K (D := D) W
  let bU := (logDerivationBasis c rfl).map eU.symm
  let bW_raw := (logDerivationBasis cW rfl).map eW.symm
  let bW : Module.Basis (Fin c.n) Γ(X, X.basicOpen f)
      Γ(logTangentSheaf K X D, X.basicOpen f) :=
    bW_raw.reindex (Fin.castOrderIso (rfl : cW.n = c.n)).toEquiv
  have hmap_basis : ∀ i : Fin c.n, (logTangentSheaf K X D).basicOpenRestrict f (bU i) = bW i :=
    fun i ↦ by
      let iW : Fin cW.n := (Fin.castOrderIso (rfl : cW.n = c.n)).toEquiv.symm i
      let sW : Γ(logTangentSheaf K X D, W) := (logTangentSheaf K X D).basicOpenRestrict f (bU i)
      refine Eq.trans (b := bW_raw iW) ?_
        (show bW_raw iW = bW i from (Module.Basis.reindex_apply bW_raw _ i).symm)
      change sW = bW_raw iW; apply eW.injective; apply Subtype.ext
      let : Algebra (MvPolynomial (Fin cW.n) K) Γ(X, W) :=
        (cW.coord : MvPolynomial (Fin cW.n) K →+* Γ(X, W)).toAlgebra
      have : IsScalarTower K (MvPolynomial (Fin cW.n) K) Γ(X, W) :=
        IsScalarTower.of_algebraMap_eq' cW.coord_comp_C.symm
      have : Algebra.Etale (MvPolynomial (Fin cW.n) K) Γ(X, W) := cW.etale
      refine Derivation.eq_of_formallyUnramified (S := MvPolynomial (Fin cW.n) K) fun p ↦ ?_
      induction p using MvPolynomial.induction_on with
      | C a =>
        change (eW sW : Derivation K Γ(X, W) Γ(X, W)) (cW.coord (MvPolynomial.C a)) =
          (eW (bW_raw iW) : Derivation K Γ(X, W) Γ(X, W)) (cW.coord (MvPolynomial.C a))
        rw [cW.coord_C]; erw [Derivation.map_algebraMap, Derivation.map_algebraMap]
      | add p q hp hq =>
        change (eW sW : Derivation K Γ(X, W) Γ(X, W)) (cW.coord (p + q)) =
          (eW (bW_raw iW) : Derivation K Γ(X, W) Γ(X, W)) (cW.coord (p + q))
        rw [map_add, Derivation.map_add, Derivation.map_add]; exact congrArg₂ (· + ·) hp hq
      | mul_X p k hp =>
        have hk : ∀ m : Fin cW.n,
            (eW sW : Derivation K Γ(X, W) Γ(X, W)) (cW.coord (MvPolynomial.X m)) =
            (eW (bW_raw iW) : Derivation K Γ(X, W) Γ(X, W)) (cW.coord (MvPolynomial.X m)) :=
          fun m ↦ by
            let mU : Fin c.n := m
            have hres_s : Scheme.Modules.Hom.app (logTangentι K X D) W.1 sW =
                ((ihom (X.relativeDifferentials K)).obj (𝟙_ X.Modules)).presheaf.map j.op
                  (Scheme.Modules.Hom.app (logTangentι K X D) U.1 (bU i)) := by
              dsimp only [sW]; rw [Scheme.Modules.basicOpenRestrict_apply]; rfl
            have hLHS : (eW sW : Derivation K Γ(X, W) Γ(X, W)) (cW.coord (MvPolynomial.X m)) =
                res ((logDerivElem c rfl i : Derivation K Γ(X, U) Γ(X, U))
                  (c.coord (MvPolynomial.X mU))) := by
              dsimp only [eW]; rw [logTangentSectionsEquiv_apply, tangentSectionsEquiv_apply]
              have hstep := (congrArg₂ (ihomEvalUnitApp (X.relativeDifferentials K) W.1) hres_s
                ((X.universalDerivation K).d_map j.op (c.coord (MvPolynomial.X mU)))).trans
                  (ihomEvalUnitApp_res (X.relativeDifferentials K) j
                    (Scheme.Modules.Hom.app (logTangentι K X D) U.1 (bU i))
                    ((X.universalDerivation K).d (c.coord (MvPolynomial.X mU))))
              change ihomEvalUnitApp (X.relativeDifferentials K) W.1
                (Scheme.Modules.Hom.app (logTangentι K X D) W.1 sW)
                ((X.universalDerivation K).d (res (c.coord (MvPolynomial.X mU)))) = _
              rw [hstep]; congr 1
              have happ := tangentSectionsEquiv_apply K U
                (Scheme.Modules.Hom.app (logTangentι K X D) U.1 (bU i))
                (c.coord (MvPolynomial.X mU))
              change _ = ihomEvalUnitApp (X.relativeDifferentials K) U.1
                (Scheme.Modules.Hom.app (logTangentι K X D) U.1 (bU i))
                ((X.universalDerivation K).d (c.coord (MvPolynomial.X mU))) at happ
              rw [← happ, ← logTangentSectionsEquiv_apply]; simp [bU, eU]
            have hRHS : (eW (bW_raw iW) : Derivation K Γ(X, W) Γ(X, W))
                  (cW.coord (MvPolynomial.X m)) =
                (logDerivElem cW rfl iW : Derivation K Γ(X, W) Γ(X, W))
                  (cW.coord (MvPolynomial.X m)) := by
              dsimp only [bW_raw, eW]
              rw [Module.Basis.map_apply, LinearEquiv.apply_symm_apply, logDerivationBasis_apply]
            rw [hLHS, hRHS, coe_logDerivElem, coe_logDerivElem, smul_apply, smul_apply,
              smul_eq_mul, smul_eq_mul, coordDeriv_coord_X c rfl i mU,
              coordDeriv_coord_X cW rfl iW m]
            by_cases hm : mU = i
            · subst hm
              have hmi : m = iW := Fin.ext rfl
              have hval : (iW : ℕ) = (mU : ℕ) := rfl
              rw [hmi]; simp only [↓reduceIte, cW, hval, RingHom.comp_apply, mul_one]
              split_ifs with hir
              · exact congrArg (fun k : Fin c.n ↦ res (c.coord (MvPolynomial.X k))) (Fin.ext rfl)
              · rw [map_one]
            · have hne : m ≠ iW := fun h ↦ hm (Fin.ext (congrArg Fin.val h))
              simp [hm, hne]
        have hp' : (eW sW : Derivation K Γ(X, W) Γ(X, W)) (cW.coord p) =
            (eW (bW_raw iW) : Derivation K Γ(X, W) Γ(X, W)) (cW.coord p) := hp
        change (eW sW : Derivation K Γ(X, W) Γ(X, W)) (cW.coord (p * MvPolynomial.X k)) =
          (eW (bW_raw iW) : Derivation K Γ(X, W) Γ(X, W)) (cW.coord (p * MvPolynomial.X k))
        rw [map_mul, Derivation.leibniz, Derivation.leibniz, hp', hk k]
  let : IsScalarTower Γ(X, U) Γ(X, X.basicOpen f) Γ(logTangentSheaf K X D, X.basicOpen f) :=
    ⟨fun r a m ↦ by
      change (res₀ r * a) • m = r • (a • m)
      rw [mul_smul, Scheme.Modules.basicOpen_smul_def (logTangentSheaf K X D) f r (a • m)]⟩
  refine (isLocalizedModule_iff_isBaseChange (.powers f) Γ(X, X.basicOpen f)
    ((logTangentSheaf K X D).basicOpenRestrict f)).mpr ?_
  refine IsBaseChange.of_lift_unique _ fun Q _ _ _ _ g ↦ ?_
  refine ⟨bW.constr Γ(X, X.basicOpen f) (fun i ↦ g (bU i)),
    bU.ext fun i ↦ by simp [hmap_basis],
    fun g' hg' ↦ bW.ext fun i ↦ by
      rw [Module.Basis.constr_basis, ← hmap_basis i]; exact LinearMap.congr_fun hg' (bU i)⟩

/-- When `D` has normal crossings over `K`, `logTangentSheaf K X D` is quasi-coherent. -/
theorem isQuasicoherent_logTangentSheaf (hD : D.IsNormalCrossings K) :
    (logTangentSheaf K X D).IsQuasicoherent := by
  have : Smooth (X ↘ Spec (.of K)) := hD.smooth_over
  let cov := (Scheme.IdealSheafData.isNormalCrossings_iff_baseRingToStructurePresheaf K D).mp hD
  choose U hxU hc using cov
  refine Scheme.Modules.isQuasicoherent_of_isLocalizedModule (logTangentSheaf K X D)
    (fun x : X ↦ (U x).1) (fun x ↦ (U x).2)
    (eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxU x⟩) fun x f ↦ ?_
  obtain ⟨c⟩ := hc x
  exact isLocalizedModule_basicOpenRestrict_of_chart K (U x) c f

/-- When `D` has normal crossings over `K`, `logTangentSheaf K X D` is finite locally free. -/
theorem isFiniteLocallyFree_logTangentSheaf (hD : D.IsNormalCrossings K) :
    Scheme.Modules.isFiniteLocallyFree X (logTangentSheaf K X D) := by
  have : Smooth (X ↘ Spec (.of K)) := hD.smooth_over
  have : (logTangentSheaf K X D).IsQuasicoherent := isQuasicoherent_logTangentSheaf K hD
  let cov := (Scheme.IdealSheafData.isNormalCrossings_iff_baseRingToStructurePresheaf K D).mp hD
  choose U hxU hc using cov
  let 𝒰 : X.OpenCover := Scheme.Cover.mkOfCovers X (fun x : X ↦ Spec Γ(X, U x))
    (fun x ↦ (U x).2.fromSpec)
    (fun x ↦ by
      have : IsOpenImmersion (U x).2.fromSpec := (U x).2.isOpenImmersion_fromSpec
      obtain ⟨p, hp⟩ : x ∈ Set.range (U x).2.fromSpec :=
        Scheme.Hom.mem_opensRange.mp ((U x).2.opensRange_fromSpec.symm ▸ hxU x)
      exact ⟨x, p, hp⟩)
    (fun x ↦ (U x).2.isOpenImmersion_fromSpec)
  refine (Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback 𝒰
    (logTangentSheaf K X D)).mpr fun x ↦ ?_
  have : IsOpenImmersion (U x).2.fromSpec := (U x).2.isOpenImmersion_fromSpec
  let R : CommRingCat.{u} := Γ(X, U x)
  obtain ⟨c⟩ := hc x
  let : Algebra K R := ((X.baseRingToStructurePresheaf K).app (op (U x).1)).hom.toAlgebra
  let eSec := (logTangentSectionsEquiv K (U x)).trans (logDerivationBasis c rfl).repr
  let eMod : ((Scheme.Modules.pullback (U x).2.fromSpec).obj (logTangentSheaf K X D)) ≅
      tilde (ModuleCat.of R (Fin c.n →₀ R)) := by
    have : ((logTangentSheaf K X D).restrict (U x).2.fromSpec).IsQuasicoherent :=
      Scheme.Modules.isQuasicoherent_restrictFunctor _ _
    let eR := ((Scheme.Modules.restrictFunctorIsoPullback (U x).2.fromSpec).app
      (logTangentSheaf K X D)).symm
    let eT : ((logTangentSheaf K X D).restrict (U x).2.fromSpec) ≅
        tilde (moduleSpecΓFunctor.obj ((logTangentSheaf K X D).restrict (U x).2.fromSpec)) :=
      (@asIso _ _ _ _ ((logTangentSheaf K X D).restrict (U x).2.fromSpec).fromTildeΓ
        (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent _)).symm
    let eG := (U x).2.restrictFromSpecCompModuleSpecΓFunctorIso.app (logTangentSheaf K X D) ≪≫
      eSec.toModuleIso
    exact eR ≪≫ eT ≪≫ (tilde.functor R).mapIso eG
  have : Module.Finite R (Fin c.n →₀ R) := Module.Finite.of_basis Finsupp.basisSingleOne
  have : Module.Projective R (Fin c.n →₀ R) := Module.Projective.of_basis Finsupp.basisSingleOne
  exact (Scheme.Modules.isFiniteLocallyFree (Spec R)).prop_of_iso eMod.symm
    (TauCeti.AlgebraicGeometry.isFiniteLocallyFree_tilde
      (R := R) (M := ModuleCat.of R (Fin c.n →₀ R)))

/-- When `D` has normal crossings over `K`, `logTangentSheaf K X D` as a `FiniteLocallyFreeSheaf`.
-/
noncomputable def FiniteLocallyFreeSheaf.logTangent (hD : D.IsNormalCrossings K) :
    FiniteLocallyFreeSheaf X :=
  ⟨logTangentSheaf K X D, isFiniteLocallyFree_logTangentSheaf K hD⟩

theorem FiniteLocallyFreeSheaf.logTangent_def (hD : D.IsNormalCrossings K) :
    FiniteLocallyFreeSheaf.logTangent K hD =
      ⟨logTangentSheaf K X D, isFiniteLocallyFree_logTangentSheaf K hD⟩ := by
  rfl

@[simp]
theorem FiniteLocallyFreeSheaf.logTangent_obj (hD : D.IsNormalCrossings K) :
    (FiniteLocallyFreeSheaf.logTangent K hD).obj = logTangentSheaf K X D := by
  rfl

/-- When `D` has normal crossings over `K`, `logCotangentSheaf K X D` as a
`FiniteLocallyFreeSheaf`. -/
noncomputable def FiniteLocallyFreeSheaf.logCotangent (hD : D.IsNormalCrossings K) :
    FiniteLocallyFreeSheaf X :=
  FiniteLocallyFreeSheaf.dual (FiniteLocallyFreeSheaf.logTangent K hD)

theorem FiniteLocallyFreeSheaf.logCotangent_def (hD : D.IsNormalCrossings K) :
    FiniteLocallyFreeSheaf.logCotangent K hD =
      FiniteLocallyFreeSheaf.dual (FiniteLocallyFreeSheaf.logTangent K hD) := by
  rfl

@[simp]
theorem FiniteLocallyFreeSheaf.logCotangent_obj (hD : D.IsNormalCrossings K) :
    (FiniteLocallyFreeSheaf.logCotangent K hD).obj = logCotangentSheaf K X D := by
  rfl

/-- When `D` has normal crossings over `K`, `logCotangentSheaf K X D` is finite locally free. -/
theorem isFiniteLocallyFree_logCotangentSheaf (hD : D.IsNormalCrossings K) :
    Scheme.Modules.isFiniteLocallyFree X (logCotangentSheaf K X D) :=
  (FiniteLocallyFreeSheaf.logCotangent K hD).2

/-- When `D` has normal crossings over `K`, `logCotangentSheaf K X D` is quasi-coherent. -/
theorem isQuasicoherent_logCotangentSheaf (hD : D.IsNormalCrossings K) :
    (logCotangentSheaf K X D).IsQuasicoherent :=
  ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.toQuasicoherent X).obj
    (FiniteLocallyFreeSheaf.logCotangent K hD)).2

private noncomputable def pullbackSectionsEquiv {Y : Scheme.{u}} {U : Y.Opens}
    (hU : IsAffineOpen U) (E : FiniteLocallyFreeSheaf Y) :
    (moduleSpecΓFunctor (R := Γ(Y, U))).obj
        ((FiniteLocallyFreeSheaf.pullback hU.fromSpec).obj E).obj ≃ₗ[Γ(Y, U)]
      Γ(E.obj, U) :=
  let _ := hU.isOpenImmersion_fromSpec
  let e1 := eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj hU.fromSpec E) ≪≫
    ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).app E.obj).symm
  ((moduleSpecΓFunctor (R := Γ(Y, U))).mapIso e1 ≪≫
    hU.restrictFromSpecCompModuleSpecΓFunctorIso.app E.obj).toLinearEquiv

private lemma rank_eq_of_sectionsBasis {Y : Scheme.{u}} (E : FiniteLocallyFreeSheaf Y)
    {U : Y.Opens} (hU : IsAffineOpen U) {x : Y} (hxU : x ∈ U) {n : ℕ}
    (b : Module.Basis (Fin n) Γ(Y, U) Γ(E.obj, U)) :
    E.rank x = n := by
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  obtain ⟨p, hp⟩ : x ∈ Set.range hU.fromSpec :=
    Scheme.Hom.mem_opensRange.mp (hU.opensRange_fromSpec.symm ▸ hxU)
  let ePull := FiniteLocallyFreeSheaf.isoFreeOfBasis
    ((FiniteLocallyFreeSheaf.pullback hU.fromSpec).obj E)
    ((b.map (pullbackSectionsEquiv hU E).symm).reindex Equiv.ulift.symm)
  have hrank := DFunLike.congr_fun
    (FiniteLocallyFreeSheaf.rank_eq_of_iso ((ObjectProperty.ι _).mapIso ePull)) p
  rw [FiniteLocallyFreeSheaf.rank_pullback_apply, FiniteLocallyFreeSheaf.rank_free_apply, hp,
    Nat.card_ulift, Nat.card_fin] at hrank
  exact hrank

private lemma rank_dual_apply {Y : Scheme.{u}} (E : FiniteLocallyFreeSheaf Y) (x : Y) :
    (FiniteLocallyFreeSheaf.dual E).rank x = E.rank x := by
  obtain ⟨U, hxU, hU, ⟨b⟩⟩ := exists_affineOpen_basis E x
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  obtain ⟨p, hp⟩ : x ∈ Set.range hU.fromSpec :=
    Scheme.Hom.mem_opensRange.mp (hU.opensRange_fromSpec.symm ▸ hxU)
  let ePull := FiniteLocallyFreeSheaf.isoFreeOfBasis
    ((FiniteLocallyFreeSheaf.pullback hU.fromSpec).obj E)
    ((b.map (pullbackSectionsEquiv hU E).symm).reindex Equiv.ulift.symm)
  let eDual : (FiniteLocallyFreeSheaf.pullback hU.fromSpec).obj
      (FiniteLocallyFreeSheaf.dual E) ≅
      FiniteLocallyFreeSheaf.free (Spec Γ(Y, U)) (ULift.{u} (Fin (E.rank x))) :=
    FiniteLocallyFreeSheaf.pullbackDualIso hU.fromSpec E ≪≫
      FiniteLocallyFreeSheaf.dualFunctor.mapIso ePull.symm.op ≪≫
      (FiniteLocallyFreeSheaf.freeIsoDual (Spec Γ(Y, U)) (ULift.{u} (Fin (E.rank x)))).symm
  have hrank := DFunLike.congr_fun
    (FiniteLocallyFreeSheaf.rank_eq_of_iso ((ObjectProperty.ι _).mapIso eDual)) p
  rw [FiniteLocallyFreeSheaf.rank_pullback_apply, FiniteLocallyFreeSheaf.rank_free_apply, hp,
    Nat.card_ulift, Nat.card_fin] at hrank
  exact hrank

/-- At every point `x : X`, `logTangent` has the same rank as `relativeDifferentials K X`. -/
theorem rank_logTangent_apply (hD : D.IsNormalCrossings K) (x : X) :
    have : Smooth (X ↘ Spec (.of K)) := hD.smooth_over
    (FiniteLocallyFreeSheaf.logTangent K hD).rank x =
      (FiniteLocallyFreeSheaf.relativeDifferentials K X).rank x := by
  have : Smooth (X ↘ Spec (.of K)) := hD.smooth_over
  obtain ⟨U, hxU, ⟨c⟩⟩ :=
    (Scheme.IdealSheafData.isNormalCrossings_iff_baseRingToStructurePresheaf K D).mp hD x
  let : Algebra K Γ(X, U) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
  have h1 := rank_eq_of_sectionsBasis (FiniteLocallyFreeSheaf.logTangent K hD) U.2 hxU
    ((logDerivationBasis c rfl).map (logTangentSectionsEquiv K U).symm)
  let eRT : Γ((ihom (X.relativeDifferentials K)).obj (𝟙_ X.Modules), U) ≃ₗ[Γ(X, U)]
      Γ((relativeTangentSheaf K X).obj, U) :=
    (Scheme.Modules.sectionsLinearEquiv (eqToIso (relativeTangentSheaf_obj K X).symm) U.1)
  have h2 := rank_eq_of_sectionsBasis (relativeTangentSheaf K X) U.2 hxU
    (((coordDerivationBasis c rfl).map (tangentSectionsEquiv K U).symm).map eRT)
  rw [h1, ← h2, relativeTangentSheaf_def, rank_dual_apply]

/-- At every point `x : X`, `logCotangent` has the same rank as `relativeDifferentials K X`. -/
theorem rank_logCotangent_apply (hD : D.IsNormalCrossings K) (x : X) :
    have : Smooth (X ↘ Spec (.of K)) := hD.smooth_over
    (FiniteLocallyFreeSheaf.logCotangent K hD).rank x =
      (FiniteLocallyFreeSheaf.relativeDifferentials K X).rank x := by
  rw [FiniteLocallyFreeSheaf.logCotangent_def, rank_dual_apply]
  exact rank_logTangent_apply K hD x

/-- When `D` has normal crossings over `K`, `cotangentToLogCotangent K X D` is a monomorphism. -/
theorem mono_cotangentToLogCotangent (hD : D.IsNormalCrossings K) :
    Mono (cotangentToLogCotangent K X D) := by
  have : Smooth (X ↘ Spec (.of K)) := hD.smooth_over
  have : (logCotangentSheaf K X D).IsQuasicoherent := isQuasicoherent_logCotangentSheaf K hD
  refine mono_of_forall_sectionsFunctor (cotangentToLogCotangent K X D) fun x ↦ ?_
  obtain ⟨U, hxU, ⟨c⟩⟩ :=
    (Scheme.IdealSheafData.isNormalCrossings_iff_baseRingToStructurePresheaf K D).mp hD x
  refine ⟨U.1, hxU, U.2, (ConcreteCategory.mono_iff_injective_of_preservesPullback _).mpr ?_⟩
  rw [injective_iff_map_eq_zero]
  intro ω hω
  let ω₀ : Γ(X.relativeDifferentials K, U.1) := ω
  let : Algebra K Γ(X, U) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
  let : Algebra (MvPolynomial (Fin c.n) K) Γ(X, U) := c.coord.toAlgebra
  have : IsScalarTower K (MvPolynomial (Fin c.n) K) Γ(X, U) :=
    IsScalarTower.of_algebraMap_eq' c.coord_comp_C.symm
  have : Algebra.Etale (MvPolynomial (Fin c.n) K) Γ(X, U) := c.etale
  let eDiff := TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv K X U
  let bK : Module.Basis (Fin c.n) Γ(X, U) Ω[Γ(X, U)⁄K] :=
    TauCeti.kaehlerBasisOfFormallyEtale K (MvPolynomial (Fin c.n) K) Γ(X, U)
      (KaehlerDifferential.mvPolynomialBasis K (Fin c.n))
  have hbK : ∀ i : Fin c.n, eDiff (bK i) =
      (X.universalDerivation K).d (c.coord (MvPolynomial.X i)) := fun i ↦ by
    have hb0 : bK i = KaehlerDifferential.D K Γ(X, U) (c.coord (MvPolynomial.X i)) := by
      rw [TauCeti.kaehlerBasisOfFormallyEtale_apply, KaehlerDifferential.mvPolynomialBasis_apply,
        KaehlerDifferential.map_D]
      rfl
    rw [hb0, TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv_D]
  let bΩ := bK.map eDiff
  have hcoeff : ∀ i : Fin c.n, bΩ.repr ω₀ i = 0 := fun i ↦ by
    let δL : Γ(logTangentSheaf K X D, U) :=
      (logTangentSectionsEquiv K U).symm (logDerivationBasis c rfl i)
    have h0 : ihomEvalUnitApp (logTangentSheaf K X D) U.1
        (((Scheme.Modules.sectionsFunctor U.1).map (cotangentToLogCotangent K X D)).hom ω)
        δL = 0 := by
      rw [hω]; exact ihomEvalUnitApp_zero _ _ _
    have hev : ihomEvalUnitApp (logTangentSheaf K X D) U.1
        (((Scheme.Modules.sectionsFunctor U.1).map (cotangentToLogCotangent K X D)).hom ω) δL =
        ihomEvalUnitApp (X.relativeDifferentials K) U.1
          (Scheme.Modules.Hom.app (logTangentι K X D) U.1 δL) ω₀ := by
      have hcmp : ((Scheme.Modules.sectionsFunctor U.1).map (cotangentToLogCotangent K X D)).hom ω =
          ((Scheme.Modules.sectionsFunctor U.1).map
            ((MonoidalClosed.pre (logTangentι K X D)).app (𝟙_ X.Modules))).hom
              ((TauCeti.doubleDualMap (X.relativeDifferentials K)).app U.1 ω₀) := by
        rw [cotangentToLogCotangent_def, Functor.map_comp, Functor.map_comp]
        rfl
      rw [hcmp, ihomEvalUnitApp_pre, ihomEvalUnitApp_doubleDualMap]
    rw [hev] at h0
    have hsum_eval : ihomEvalUnitApp (X.relativeDifferentials K) U.1
        (Scheme.Modules.Hom.app (logTangentι K X D) U.1 δL) ω₀ =
        ∑ j : Fin c.n, bΩ.repr ω₀ j * ihomEvalUnitApp (X.relativeDifferentials K) U.1
          (Scheme.Modules.Hom.app (logTangentι K X D) U.1 δL) (bΩ j) := by
      conv_lhs => rw [← bΩ.sum_repr ω₀]
      change ihomEvalUnitLin (X.relativeDifferentials K) U.1 _
          (∑ j : Fin c.n, bΩ.repr ω₀ j • bΩ j) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [LinearMap.map_smul, smul_eq_mul]; rfl
    have hbasis_eval : ∀ j : Fin c.n,
        ihomEvalUnitApp (X.relativeDifferentials K) U.1
          (Scheme.Modules.Hom.app (logTangentι K X D) U.1 δL) (bΩ j) =
          if j = i then (if (i : ℕ) < c.r then c.coord (MvPolynomial.X i) else 1) else 0 := by
      intro j
      change ihomEvalUnitApp (X.relativeDifferentials K) U.1
          (Scheme.Modules.Hom.app (logTangentι K X D) U.1 δL) (eDiff (bK j)) = _
      rw [hbK j]
      have happ := tangentSectionsEquiv_apply K U
        (Scheme.Modules.Hom.app (logTangentι K X D) U.1 δL) (c.coord (MvPolynomial.X j))
      have happ' : ihomEvalUnitApp (X.relativeDifferentials K) U.1
          (Scheme.Modules.Hom.app (logTangentι K X D) U.1 δL)
          ((X.universalDerivation K).d (c.coord (MvPolynomial.X j))) =
          tangentSectionsEquiv K U (Scheme.Modules.Hom.app (logTangentι K X D) U.1 δL)
            (c.coord (MvPolynomial.X j)) :=
        happ.symm
      rw [happ', ← logTangentSectionsEquiv_apply]
      simp only [δL, LinearEquiv.apply_symm_apply, logDerivationBasis_apply, coe_logDerivElem,
        smul_apply, smul_eq_mul, coordDeriv_coord_X]
      split_ifs <;> simp
    simp only [hbasis_eval, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      at hsum_eval
    rw [hsum_eval] at h0
    by_cases hir : (i : ℕ) < c.r
    · simp only [hir, ↓reduceIte] at h0
      have hdvd : c.coord (MvPolynomial.X i) ∣ c.generator := by
        rw [c.generator_eq_prod, show i = Fin.castLE c.le ⟨i.1, hir⟩ from rfl]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_univ (⟨i.1, hir⟩ : Fin c.r))
      obtain ⟨q, hq⟩ := hdvd
      exact (mem_nonZeroDivisors_iff.mp c.generator_mem_nonZeroDivisors).1 (bΩ.repr ω₀ i) (by
        calc c.generator * bΩ.repr ω₀ i = q * (bΩ.repr ω₀ i * c.coord (MvPolynomial.X i)) := by
              rw [hq]; ring
          _ = 0 := by rw [h0, mul_zero])
    · simpa [hir] using h0
  change ω₀ = 0
  rw [← bΩ.sum_repr ω₀]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hcoeff i, zero_smul]

end AffineChartComparison

end SchemeLogSheaves

end AlgebraicGeometry

