module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Cohen-Type Equicharacteristic DVR Completion and Formal Taylor Jets

Let $R$ be a commutative local $k$-algebra with principal maximal ideal
$\mathfrak{m}_R = (\varpi)$ and $\mathfrak{m}_R$-adic completion
$\widehat{R} = \varprojlim_n R / \mathfrak{m}_R^n$. Given a commutative $k$-algebra $\kappa$ and a
$k$-algebra homomorphism $s : \kappa \to \widehat{R}$, truncated evaluation in $\varpi$ defines
compatible $k$-algebra maps
$\Phi_n : \kappa\llbracket X \rrbracket \to R / \mathfrak{m}_R^n$ assembling into
$\Phi_{\varpi, s} : \kappa\llbracket X \rrbracket \to \widehat{R}$.

When $R$ is an integral domain and a discrete valuation ring,
$e_{\mathrm{Res}} : R / \mathfrak{m}_R \simeq_k \kappa$ is a $k$-algebra isomorphism, and $s$ lifts
$e_{\mathrm{Res}}^{-1}$ modulo $\mathfrak{m}_R$, $\Phi_{\varpi, s}$ is bijective; its inverse
$\Psi_{\varpi, e_{\mathrm{Res}}, s} : \widehat{R} \simeq_k \kappa\llbracket X \rrbracket$ is the
equicharacteristic adic completion isomorphism, and precomposing with $R \to \widehat{R}$ yields the
injective formal Taylor jet homomorphism $J_{\varpi, e_{\mathrm{Res}}, s} : R \to
\kappa\llbracket X \rrbracket$, along with canonical specializations at a $k$-rational residue
identification $R / \mathfrak{m}_R \simeq_k k$.

## Main declarations

- `IsLocalRing.powerSeriesTruncEvalAlgHom`, `IsLocalRing.powerSeriesToAdicCompletion`: level-$n$
  truncated evaluation $\kappa\llbracket X \rrbracket \to_{\mathrm{Alg}} R / \mathfrak{m}_R^n$ and
  its inverse-limit lift $\kappa\llbracket X \rrbracket \to_{\mathrm{Alg}} \widehat{R}$.
- `IsDiscreteValuationRing.adicCompletionAlgEquiv`, `IsDiscreteValuationRing.adicJet`,
  `IsDiscreteValuationRing.adicJet_injective`: Cohen-type $k$-algebra isomorphism
  $\widehat{R} \simeq_{\mathrm{Alg}} \kappa\llbracket X \rrbracket$ and injective formal Taylor jet
  $R \to_{\mathrm{Alg}} \kappa\llbracket X \rrbracket$.
- `IsDiscreteValuationRing.rationalAdicCompletionAlgEquiv`,
  `IsDiscreteValuationRing.rationalAdicJet`, `IsDiscreteValuationRing.rationalAdicJet_injective`:
  rational specializations $\widehat{R} \simeq_{\mathrm{Alg}} k\llbracket X \rrbracket$ and
  $R \to_{\mathrm{Alg}} k\llbracket X \rrbracket$ at $e_{\mathrm{Res}} : R / \mathfrak{m}_R
  \simeq_{\mathrm{Alg}} k$.
-/

@[expose] public section

namespace IsLocalRing

local notation "R̂(" R ")" => AdicCompletion (maximalIdeal R) R

section TruncatedPowerSeriesEvaluation

open scoped PowerSeries

variable {k R κ : Type*} [CommRing k] [CommRing R] [IsLocalRing R] [Algebra k R]
  [CommRing κ] [Algebra k κ]

private lemma mk_uniformizer_pow_eq_zero {ϖ : R} (hϖ : maximalIdeal R = Ideal.span {ϖ})
    {n d : ℕ} (hd : n ≤ d) :
    (Ideal.Quotient.mk (maximalIdeal R ^ n) ϖ) ^ d = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, hϖ, Ideal.span_singleton_pow]
  exact Ideal.mem_span_singleton.mpr ⟨ϖ ^ (d - n), by rw [← pow_add, Nat.add_sub_of_le hd]⟩

private noncomputable def powerSeriesTruncEvalFun (ϖ : R)
    (s : κ →ₐ[k] R̂(R)) (n : ℕ) (f : κ⟦X⟧) :
    R ⧸ maximalIdeal R ^ n :=
  ∑ j ∈ Finset.range n,
    AdicCompletion.evalₐ (maximalIdeal R) n (s (PowerSeries.coeff j f)) *
      (Ideal.Quotient.mk (maximalIdeal R ^ n) ϖ) ^ j

private lemma powerSeriesTruncEvalFun_one (ϖ : R)
    (s : κ →ₐ[k] R̂(R)) (n : ℕ) :
    powerSeriesTruncEvalFun ϖ s n 1 = 1 := by
  dsimp only [powerSeriesTruncEvalFun]
  rcases n with _ | n
  · have : Subsingleton (R ⧸ maximalIdeal R ^ 0) :=
      Submodule.Quotient.subsingleton_iff.mpr (by simp)
    exact Subsingleton.elim _ _
  · rw [Finset.sum_eq_single 0
      (fun j _ hj0 ↦ by
        rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h hj0,
          map_zero, map_zero, zero_mul])
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h)]
    simp

private lemma powerSeriesTruncEvalFun_mul (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (s : κ →ₐ[k] R̂(R)) (n : ℕ) (f g : κ⟦X⟧) :
    powerSeriesTruncEvalFun ϖ s n (f * g) =
      powerSeriesTruncEvalFun ϖ s n f * powerSeriesTruncEvalFun ϖ s n g := by
  dsimp only [powerSeriesTruncEvalFun]
  have hmul_sum :
      (∑ i ∈ Finset.range n,
        AdicCompletion.evalₐ (maximalIdeal R) n (s (PowerSeries.coeff i f)) *
          (Ideal.Quotient.mk (maximalIdeal R ^ n) ϖ) ^ i) *
      (∑ j ∈ Finset.range n,
        AdicCompletion.evalₐ (maximalIdeal R) n (s (PowerSeries.coeff j g)) *
          (Ideal.Quotient.mk (maximalIdeal R ^ n) ϖ) ^ j) =
      ∑ ij ∈ Finset.range n ×ˢ Finset.range n,
        AdicCompletion.evalₐ (maximalIdeal R) n
          (s (PowerSeries.coeff ij.1 f * PowerSeries.coeff ij.2 g)) *
          (Ideal.Quotient.mk (maximalIdeal R ^ n) ϖ) ^ (ij.1 + ij.2) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [map_mul, map_mul, pow_add]; ring
  rw [hmul_sum]
  have hsplit : ∑ ij ∈ Finset.range n ×ˢ Finset.range n,
        AdicCompletion.evalₐ (maximalIdeal R) n
          (s (PowerSeries.coeff ij.1 f * PowerSeries.coeff ij.2 g)) *
          (Ideal.Quotient.mk (maximalIdeal R ^ n) ϖ) ^ (ij.1 + ij.2) =
      ∑ ij ∈ (Finset.range n ×ˢ Finset.range n).filter (fun ij ↦ ij.1 + ij.2 < n),
        AdicCompletion.evalₐ (maximalIdeal R) n
          (s (PowerSeries.coeff ij.1 f * PowerSeries.coeff ij.2 g)) *
          (Ideal.Quotient.mk (maximalIdeal R ^ n) ϖ) ^ (ij.1 + ij.2) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun ij hij hnot ↦ ?_
    have hge : n ≤ ij.1 + ij.2 := by
      by_contra hlt
      exact hnot (Finset.mem_filter.mpr ⟨hij, Nat.lt_of_not_ge hlt⟩)
    rw [mk_uniformizer_pow_eq_zero hϖ hge, mul_zero]
  rw [hsplit]
  have hbij : (Finset.range n ×ˢ Finset.range n).filter (fun ij ↦ ij.1 + ij.2 < n) =
      (Finset.range n).biUnion (fun j : ℕ ↦ Finset.HasAntidiagonal.antidiagonal j) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
      Finset.HasAntidiagonal.mem_antidiagonal]
    refine ⟨fun ⟨_, hlt⟩ ↦ ⟨a + b, hlt, rfl⟩, fun ⟨d, hd, hab⟩ ↦ ?_⟩; omega
  rw [hbij, Finset.sum_biUnion fun d₁ _ d₂ _ hne ↦
    Finset.disjoint_left.mpr fun ij h1 h2 ↦
      hne ((Finset.HasAntidiagonal.mem_antidiagonal.mp h1).symm.trans
        (Finset.HasAntidiagonal.mem_antidiagonal.mp h2))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PowerSeries.coeff_mul, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hij]

private lemma powerSeriesTruncEvalFun_algebraMap (ϖ : R)
    (s : κ →ₐ[k] R̂(R)) (n : ℕ) (c : k) :
    powerSeriesTruncEvalFun ϖ s n (algebraMap k κ⟦X⟧ c) =
      algebraMap k (R ⧸ maximalIdeal R ^ n) c := by
  dsimp only [powerSeriesTruncEvalFun]
  rcases n with _ | n
  · have : Subsingleton (R ⧸ maximalIdeal R ^ 0) :=
      Submodule.Quotient.subsingleton_iff.mpr (by simp)
    exact Subsingleton.elim _ _
  · rw [Finset.sum_eq_single 0
      (fun j _ hj0 ↦ by
        rw [IsScalarTower.algebraMap_apply k κ κ⟦X⟧, PowerSeries.algebraMap_eq,
          PowerSeries.coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h hj0,
          map_zero, map_zero, zero_mul])
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h)]
    rw [IsScalarTower.algebraMap_apply k κ κ⟦X⟧, PowerSeries.algebraMap_eq,
      PowerSeries.coeff_zero_C, pow_zero, mul_one, s.commutes,
      AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of,
      IsScalarTower.algebraMap_apply k R (R ⧸ maximalIdeal R ^ (n + 1)),
      Ideal.Quotient.algebraMap_eq]

/-- Level-$n$ truncated $k$-algebra homomorphism $\kappa\llbracket X \rrbracket \to
R / \mathfrak{m}_R^n$ evaluating a formal power series at the uniformizer class
$\overline{\varpi} \in R / \mathfrak{m}_R^n$ along $s : \kappa \to \widehat{R}$. -/
noncomputable def powerSeriesTruncEvalAlgHom (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (s : κ →ₐ[k] R̂(R)) (n : ℕ) :
    κ⟦X⟧ →ₐ[k] R ⧸ maximalIdeal R ^ n where
  toFun f := ∑ j ∈ Finset.range n,
    AdicCompletion.evalₐ (maximalIdeal R) n (s (PowerSeries.coeff j f)) *
      (Ideal.Quotient.mk (maximalIdeal R ^ n) ϖ) ^ j
  map_one' := by exact powerSeriesTruncEvalFun_one ϖ s n
  map_mul' := by exact powerSeriesTruncEvalFun_mul ϖ hϖ s n
  map_zero' := by simp
  map_add' f g := by simp [map_add, add_mul, Finset.sum_add_distrib]
  commutes' := by exact powerSeriesTruncEvalFun_algebraMap ϖ s n

lemma powerSeriesTruncEvalAlgHom_def (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (s : κ →ₐ[k] R̂(R)) (n : ℕ) :
    (powerSeriesTruncEvalAlgHom ϖ hϖ s n : κ⟦X⟧ → R ⧸ maximalIdeal R ^ n) =
      fun f ↦ ∑ j ∈ Finset.range n,
        AdicCompletion.evalₐ (maximalIdeal R) n (s (PowerSeries.coeff j f)) *
          (Ideal.Quotient.mk (maximalIdeal R ^ n) ϖ) ^ j := rfl

@[simp, grind =] lemma powerSeriesTruncEvalAlgHom_apply
    (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (s : κ →ₐ[k] R̂(R)) (n : ℕ) (f : κ⟦X⟧) :
    powerSeriesTruncEvalAlgHom ϖ hϖ s n f = ∑ j ∈ Finset.range n,
      AdicCompletion.evalₐ (maximalIdeal R) n (s (PowerSeries.coeff j f)) *
        (Ideal.Quotient.mk (maximalIdeal R ^ n) ϖ) ^ j := rfl

@[simp, grind =] lemma factor_powerSeriesTruncEvalAlgHom
    (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (s : κ →ₐ[k] R̂(R)) {a b : ℕ} (hab : a ≤ b) :
    (Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right hab)).comp
      (powerSeriesTruncEvalAlgHom ϖ hϖ s b) = powerSeriesTruncEvalAlgHom ϖ hϖ s a := by
  ext f
  simp only [AlgHom.comp_apply, powerSeriesTruncEvalAlgHom_apply, map_sum, map_mul, map_pow]
  rw [← Finset.sum_subset (Finset.range_mono hab)]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfac : Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right hab)
        (AdicCompletion.evalₐ (maximalIdeal R) b (s (PowerSeries.coeff j f))) =
        AdicCompletion.evalₐ (maximalIdeal R) a (s (PowerSeries.coeff j f)) :=
      AdicCompletion.factor_evalₐ hab (s (PowerSeries.coeff j f))
    rw [hfac]; rfl
  · intro j _ hnot
    have hge : a ≤ j := Nat.le_of_not_lt (Finset.mem_range.not.mp hnot)
    have hmk : Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right hab)
        (Ideal.Quotient.mk (maximalIdeal R ^ b) ϖ) =
        Ideal.Quotient.mk (maximalIdeal R ^ a) ϖ := rfl
    rw [hmk, mk_uniformizer_pow_eq_zero hϖ hge, mul_zero]

/-- Canonical $k$-algebra homomorphism $\kappa\llbracket X \rrbracket \to \widehat{R}$ sending
coefficients via $s : \kappa \to \widehat{R}$ and $X$ to the image of $\varpi \in \mathfrak{m}_R$.
-/
noncomputable def powerSeriesToAdicCompletion (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (s : κ →ₐ[k] R̂(R)) :
    κ⟦X⟧ →ₐ[k] R̂(R) :=
  AdicCompletion.liftAlgHom (maximalIdeal R)
    (powerSeriesTruncEvalAlgHom ϖ hϖ s) (fun hle ↦ factor_powerSeriesTruncEvalAlgHom ϖ hϖ s hle)

lemma powerSeriesToAdicCompletion_def (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (s : κ →ₐ[k] R̂(R)) :
    powerSeriesToAdicCompletion ϖ hϖ s =
      AdicCompletion.liftAlgHom (maximalIdeal R)
        (powerSeriesTruncEvalAlgHom ϖ hϖ s)
        (fun hle ↦ factor_powerSeriesTruncEvalAlgHom ϖ hϖ s hle) := rfl

@[simp, grind =] lemma evalₐ_powerSeriesToAdicCompletion
    (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (s : κ →ₐ[k] R̂(R)) (n : ℕ) (f : κ⟦X⟧) :
    AdicCompletion.evalₐ (maximalIdeal R) n (powerSeriesToAdicCompletion ϖ hϖ s f) =
      powerSeriesTruncEvalAlgHom ϖ hϖ s n f := by
  rw [powerSeriesToAdicCompletion_def, AdicCompletion.evalₐ_liftAlgHom]

@[simp, grind =] lemma powerSeriesToAdicCompletion_X
    (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ}) (s : κ →ₐ[k] R̂(R)) :
    powerSeriesToAdicCompletion ϖ hϖ s PowerSeries.X =
      algebraMap R (R̂(R)) ϖ := by
  refine AdicCompletion.ext_evalₐ fun n ↦ ?_
  rw [evalₐ_powerSeriesToAdicCompletion, powerSeriesTruncEvalAlgHom_apply,
    AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of, Algebra.algebraMap_self_apply]
  rcases n with _ | _ | n
  · have : Subsingleton (R ⧸ maximalIdeal R ^ 0) :=
      Submodule.Quotient.subsingleton_iff.mpr (by simp)
    exact Subsingleton.elim _ _
  · rw [Finset.sum_range_one, PowerSeries.coeff_zero_X, map_zero, map_zero, zero_mul]
    simpa using (mk_uniformizer_pow_eq_zero hϖ (le_rfl : 1 ≤ 1)).symm
  · rw [Finset.sum_eq_single 1
      (fun j _ hj1 ↦ by
        rw [PowerSeries.coeff_X, ite_eq_right_iff.mpr fun h ↦ absurd h hj1,
          map_zero, map_zero, zero_mul])
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega : 1 < n + 2)) h)]
    simp

@[simp, grind =] lemma powerSeriesToAdicCompletion_C (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (s : κ →ₐ[k] R̂(R)) (c : κ) :
    powerSeriesToAdicCompletion ϖ hϖ s (PowerSeries.C c) = s c := by
  refine AdicCompletion.ext_evalₐ fun n ↦ ?_
  rw [evalₐ_powerSeriesToAdicCompletion, powerSeriesTruncEvalAlgHom_apply]
  rcases n with _ | n
  · have : Subsingleton (R ⧸ maximalIdeal R ^ 0) :=
      Submodule.Quotient.subsingleton_iff.mpr (by simp)
    exact Subsingleton.elim _ _
  · rw [Finset.sum_eq_single 0
      (fun j _ hj0 ↦ by
        rw [PowerSeries.coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h hj0,
          map_zero, map_zero, zero_mul])
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h)]
    simp

/-- Evaluating `IsLocalRing.powerSeriesToAdicCompletion` modulo $\mathfrak{m}_R$. -/
lemma evalOneₐ_powerSeriesToAdicCompletion (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] κ) (s : κ →ₐ[k] R̂(R))
    (hs : ((AdicCompletion.evalOneₐ (maximalIdeal R)).restrictScalars k).comp s =
      eRes.symm.toAlgHom) (f : κ⟦X⟧) :
    AdicCompletion.evalOneₐ (maximalIdeal R) (powerSeriesToAdicCompletion ϖ hϖ s f) =
      eRes.symm (PowerSeries.constantCoeff f) := by
  have hsec : AdicCompletion.evalOneₐ (maximalIdeal R) (s (PowerSeries.constantCoeff f)) =
      eRes.symm (PowerSeries.constantCoeff f) :=
    DFunLike.congr_fun hs (PowerSeries.constantCoeff f)
  rw [← hsec]
  change Ideal.Quotient.factor (Ideal.pow_le_self one_ne_zero)
      (AdicCompletion.evalₐ (maximalIdeal R) 1 (powerSeriesToAdicCompletion ϖ hϖ s f)) =
    Ideal.Quotient.factor (Ideal.pow_le_self one_ne_zero)
      (AdicCompletion.evalₐ (maximalIdeal R) 1 (s (PowerSeries.constantCoeff f)))
  rw [evalₐ_powerSeriesToAdicCompletion, powerSeriesTruncEvalAlgHom_apply, Finset.sum_range_one,
    pow_zero, mul_one, PowerSeries.coeff_zero_eq_constantCoeff]

end TruncatedPowerSeriesEvaluation

end IsLocalRing

namespace IsDiscreteValuationRing

open IsLocalRing

local notation "R̂(" R ")" => AdicCompletion (maximalIdeal R) R

section AdicDivisionHelpers

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

private lemma uniformizer_ne_zero_of_maximalIdeal_eq {ϖ : R}
    (hϖ : maximalIdeal R = Ideal.span {ϖ}) : ϖ ≠ 0 := by
  rintro rfl; exact IsDiscreteValuationRing.not_a_field R (by simp [hϖ])

private lemma eq_zero_of_forall_mem_maximalIdeal_pow {r : R}
    (hall : ∀ n : ℕ, r ∈ maximalIdeal R ^ n) : r = 0 := by
  refine IsDiscreteValuationRing.addVal_eq_top_iff.mp ?_
  by_contra htop
  have hle : (((IsDiscreteValuationRing.addVal R r).toNat + 1 : ℕ) : ℕ∞) ≤
      ((IsDiscreteValuationRing.addVal R r).toNat : ℕ∞) := by
    rw [ENat.natCast_toNat htop]
    exact TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal.mp
      (hall ((IsDiscreteValuationRing.addVal R r).toNat + 1))
  exact Nat.not_succ_le_self _ (Nat.cast_le.mp hle)

private lemma adic_exists_uniformizer_mul {ϖ : R}
    (hϖ : maximalIdeal R = Ideal.span {ϖ})
    {z : R̂(R)}
    (hz0 : AdicCompletion.evalOneₐ (maximalIdeal R) z = 0) :
    ∃ y : R̂(R),
      algebraMap R (R̂(R)) ϖ * y = z := by
  have hϖ0 : ϖ ≠ 0 := uniformizer_ne_zero_of_maximalIdeal_eq hϖ
  choose r hr using fun n : ℕ ↦
    Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal R) (n + 1) z)
  have hr_mem : ∀ n : ℕ, r n ∈ Ideal.span {ϖ} := fun n ↦ by
    rw [← hϖ, ← Ideal.Quotient.eq_zero_iff_mem]
    have hfac1 := AdicCompletion.factor_evalₐ (Nat.succ_le_succ (Nat.zero_le n)) z
    have h1 : Ideal.Quotient.mk (maximalIdeal R) (r n) =
        AdicCompletion.evalOneₐ (maximalIdeal R) z := by
      calc
        Ideal.Quotient.mk (maximalIdeal R) (r n) =
            Ideal.Quotient.factor (Ideal.pow_le_self one_ne_zero)
              (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ (Nat.zero_le n)))
                (Ideal.Quotient.mk (maximalIdeal R ^ (n + 1)) (r n))) := rfl
        _ = Ideal.Quotient.factor (Ideal.pow_le_self one_ne_zero)
              (AdicCompletion.evalₐ (maximalIdeal R) 1 z) := by rw [hr n, hfac1]
        _ = AdicCompletion.evalOneₐ (maximalIdeal R) z := rfl
    exact h1.trans hz0
  choose q hq using fun n : ℕ ↦ Ideal.mem_span_singleton.mp (hr_mem n)
  have hcauchy : ∀ {i j : ℕ}, i ≤ j →
      q i ≡ q j [SMOD (maximalIdeal R ^ i • ⊤ : Ideal R)] := by
    intro i j hij
    have hfac := AdicCompletion.factor_evalₐ (Nat.succ_le_succ hij) z
    have hmk_eq : Ideal.Quotient.mk (maximalIdeal R ^ (i + 1)) (r j) =
        Ideal.Quotient.mk (maximalIdeal R ^ (i + 1)) (r i) := by
      calc
        Ideal.Quotient.mk (maximalIdeal R ^ (i + 1)) (r j) =
            Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ hij))
              (Ideal.Quotient.mk (maximalIdeal R ^ (j + 1)) (r j)) := rfl
        _ = AdicCompletion.evalₐ (maximalIdeal R) (i + 1) z := by rw [hr j, hfac]
        _ = Ideal.Quotient.mk (maximalIdeal R ^ (i + 1)) (r i) := (hr i).symm
    have hdiff : r i - r j ∈ Ideal.span {ϖ ^ (i + 1)} := by
      rw [← Ideal.span_singleton_pow, ← hϖ, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, hmk_eq,
        sub_self]
    rcases Ideal.mem_span_singleton.mp hdiff with ⟨u, hu⟩
    have hq_diff : q i - q j = ϖ ^ i * u :=
      mul_left_cancel₀ hϖ0 (by linear_combination (hq i).symm - (hq j).symm + hu)
    rw [SModEq.sub_mem]
    have htop : (maximalIdeal R ^ i • ⊤ : Ideal R) = Ideal.span {ϖ ^ i} := by
      have h1 : (maximalIdeal R ^ i • ⊤ : Ideal R) =
          maximalIdeal R ^ i := by ext x; simp
      rw [h1, hϖ, Ideal.span_singleton_pow]
    rw [htop]; exact Ideal.mem_span_singleton.mpr ⟨u, hq_diff⟩
  let seq : AdicCompletion.AdicCauchySequence (maximalIdeal R) R :=
    ⟨q, fun hij ↦ hcauchy hij⟩
  refine ⟨AdicCompletion.mk (maximalIdeal R) R seq,
    AdicCompletion.ext_evalₐ fun n ↦ ?_⟩
  rw [map_mul, AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_mk,
    ← map_mul, ← AdicCompletion.factor_evalₐ n.le_succ z, ← hr n, Ideal.Quotient.factor_mk]
  exact congr_arg (Ideal.Quotient.mk (maximalIdeal R ^ n)) (hq n).symm

end AdicDivisionHelpers

section AdicCompletionEquivAndJet

open scoped PowerSeries

variable {k R κ : Type*} [CommRing k] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Algebra k R] [CommRing κ] [Algebra k κ]

private lemma evalOneₐ_sub_section_eq_zero
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] κ) {s : κ →ₐ[k] R̂(R)}
    (hs : ((AdicCompletion.evalOneₐ (maximalIdeal R)).restrictScalars k).comp s =
      eRes.symm.toAlgHom)
    (x : R̂(R)) :
    AdicCompletion.evalOneₐ (maximalIdeal R)
      (x - s (eRes (AdicCompletion.evalOneₐ (maximalIdeal R) x))) = 0 := by
  let m := maximalIdeal R
  rw [map_sub]
  have hsec : AdicCompletion.evalOneₐ m (s (eRes (AdicCompletion.evalOneₐ m x))) =
      eRes.symm (eRes (AdicCompletion.evalOneₐ m x)) :=
    DFunLike.congr_fun hs (eRes (AdicCompletion.evalOneₐ m x))
  rw [hsec, eRes.symm_apply_apply, sub_self]

private noncomputable def adicShift {ϖ : R} (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] κ) {s : κ →ₐ[k] R̂(R)}
    (hs : ((AdicCompletion.evalOneₐ (maximalIdeal R)).restrictScalars k).comp s =
      eRes.symm.toAlgHom)
    (x : R̂(R)) :
    R̂(R) :=
  (adic_exists_uniformizer_mul hϖ (evalOneₐ_sub_section_eq_zero eRes hs x)).choose

private lemma adicShift_spec {ϖ : R} (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] κ) {s : κ →ₐ[k] R̂(R)}
    (hs : ((AdicCompletion.evalOneₐ (maximalIdeal R)).restrictScalars k).comp s =
      eRes.symm.toAlgHom)
    (x : R̂(R)) :
    x = s (eRes (AdicCompletion.evalOneₐ (maximalIdeal R) x)) +
      algebraMap R (R̂(R)) ϖ *
        adicShift hϖ eRes hs x :=
  eq_add_of_sub_eq'
    (adic_exists_uniformizer_mul hϖ (evalOneₐ_sub_section_eq_zero eRes hs x)).choose_spec.symm

private noncomputable def adicRem {ϖ : R} (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] κ) {s : κ →ₐ[k] R̂(R)}
    (hs : ((AdicCompletion.evalOneₐ (maximalIdeal R)).restrictScalars k).comp s =
      eRes.symm.toAlgHom) :
    ℕ → R̂(R) →
      R̂(R)
  | 0, x => x
  | n + 1, x => adicShift hϖ eRes hs (adicRem hϖ eRes hs n x)

private lemma adicRem_expansion {ϖ : R} (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] κ) {s : κ →ₐ[k] R̂(R)}
    (hs : ((AdicCompletion.evalOneₐ (maximalIdeal R)).restrictScalars k).comp s =
      eRes.symm.toAlgHom)
    (n : ℕ) (x : R̂(R)) :
    x = (∑ j ∈ Finset.range n,
        s (eRes (AdicCompletion.evalOneₐ (maximalIdeal R) (adicRem hϖ eRes hs j x))) *
          (algebraMap R (R̂(R)) ϖ) ^ j) +
      (algebraMap R (R̂(R)) ϖ) ^ n *
        adicRem hϖ eRes hs n x := by
  induction n with
  | zero => simp [adicRem]
  | succ n ih =>
    have hstep := adicShift_spec hϖ eRes hs (adicRem hϖ eRes hs n x)
    rw [Finset.sum_range_succ, adicRem]
    conv_lhs => rw [ih, hstep]
    ring

/-- Over a discrete valuation ring $R$ with uniformizer $\varpi \in \mathfrak{m}_R$ and section
$s : \kappa \to \widehat{R}$ of $e_{\mathrm{Res}} : R / \mathfrak{m}_R \simeq_k \kappa$,
`IsLocalRing.powerSeriesToAdicCompletion` is bijective. -/
theorem powerSeriesToAdicCompletion_bijective (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] κ) (s : κ →ₐ[k] R̂(R))
    (hs : ((AdicCompletion.evalOneₐ (maximalIdeal R)).restrictScalars k).comp s =
      eRes.symm.toAlgHom) :
    Function.Bijective (IsLocalRing.powerSeriesToAdicCompletion ϖ hϖ s) := by
  have hϖ0 : ϖ ≠ 0 := uniformizer_ne_zero_of_maximalIdeal_eq hϖ
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [RingHom.injective_iff_ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf
    have hf0 : IsLocalRing.powerSeriesToAdicCompletion ϖ hϖ s f = 0 := hf
    have hcoeff : ∀ n : ℕ, PowerSeries.coeff n f = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        have hev := congr_arg (AdicCompletion.evalₐ (maximalIdeal R) (n + 1)) hf0
        rw [map_zero, IsLocalRing.evalₐ_powerSeriesToAdicCompletion,
          IsLocalRing.powerSeriesTruncEvalAlgHom_apply, Finset.sum_range_succ,
          Finset.sum_eq_zero (fun j hj ↦ by
            rw [ih j (Finset.mem_range.mp hj), map_zero, map_zero, zero_mul]),
          zero_add] at hev
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
          (AdicCompletion.evalₐ (maximalIdeal R) (n + 1) (s (PowerSeries.coeff n f)))
        rw [← hr, ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, hϖ,
          Ideal.span_singleton_pow] at hev
        rcases Ideal.mem_span_singleton.mp hev with ⟨q, hq⟩
        have hr_eq : r = ϖ * q :=
          mul_left_cancel₀ (pow_ne_zero n hϖ0) (by linear_combination hq)
        have hr_mem : r ∈ maximalIdeal R := by
          rw [hϖ]; exact Ideal.mem_span_singleton.mpr ⟨q, hr_eq⟩
        have hev1 : AdicCompletion.evalOneₐ (maximalIdeal R)
            (s (PowerSeries.coeff n f)) = 0 := by
          have hfac1 := AdicCompletion.factor_evalₐ
            (Nat.succ_le_succ (Nat.zero_le n)) (s (PowerSeries.coeff n f))
          calc
            AdicCompletion.evalOneₐ (maximalIdeal R) (s (PowerSeries.coeff n f)) =
                Ideal.Quotient.factor (Ideal.pow_le_self one_ne_zero)
                  (AdicCompletion.evalₐ (maximalIdeal R) 1 (s (PowerSeries.coeff n f))) := rfl
            _ = Ideal.Quotient.factor (Ideal.pow_le_self one_ne_zero)
                  (Ideal.Quotient.factor
                    (Ideal.pow_le_pow_right (Nat.succ_le_succ (Nat.zero_le n)))
                    (Ideal.Quotient.mk (maximalIdeal R ^ (n + 1)) r)) := by rw [← hfac1, ← hr]
            _ = Ideal.Quotient.mk (maximalIdeal R) r := rfl
            _ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hr_mem
        have hsec : AdicCompletion.evalOneₐ (maximalIdeal R)
            (s (PowerSeries.coeff n f)) = eRes.symm (PowerSeries.coeff n f) :=
          DFunLike.congr_fun hs (PowerSeries.coeff n f)
        exact eRes.symm.injective (by rw [← hsec, hev1, map_zero])
    ext n; simpa using hcoeff n
  · let f : κ⟦X⟧ := PowerSeries.mk fun j ↦
      eRes (AdicCompletion.evalOneₐ (maximalIdeal R) (adicRem hϖ eRes hs j x))
    refine ⟨f, AdicCompletion.ext_evalₐ fun n ↦ ?_⟩
    have hexp := congr_arg (AdicCompletion.evalₐ (maximalIdeal R) n)
      (adicRem_expansion hϖ eRes hs n x)
    have hpow0 : (Ideal.Quotient.mk (maximalIdeal R ^ n) ϖ) ^ n = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, hϖ, Ideal.span_singleton_pow]
      exact Ideal.mem_span_singleton_self (ϖ ^ n)
    rw [map_add, map_sum, map_mul, map_pow, AdicCompletion.algebraMap_apply,
      AdicCompletion.evalₐ_of, Algebra.algebraMap_self_apply, hpow0, zero_mul, add_zero] at hexp
    rw [IsLocalRing.evalₐ_powerSeriesToAdicCompletion,
      IsLocalRing.powerSeriesTruncEvalAlgHom_apply, hexp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PowerSeries.coeff_mk, map_mul, map_pow, AdicCompletion.evalₐ_of]

/-- Cohen-type $k$-algebra isomorphism $\widehat{R} \simeq_k \kappa\llbracket X \rrbracket$ along
uniformizer $\varpi \in \mathfrak{m}_R$ and section $s : \kappa \to \widehat{R}$ of
$e_{\mathrm{Res}} : R / \mathfrak{m}_R \simeq_k \kappa$. -/
noncomputable def adicCompletionAlgEquiv (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] κ) (s : κ →ₐ[k] R̂(R))
    (hs : ((AdicCompletion.evalOneₐ (maximalIdeal R)).restrictScalars k).comp s =
      eRes.symm.toAlgHom) : R̂(R) ≃ₐ[k] κ⟦X⟧ :=
  (AlgEquiv.ofBijective (IsLocalRing.powerSeriesToAdicCompletion ϖ hϖ s)
    (powerSeriesToAdicCompletion_bijective ϖ hϖ eRes s hs)).symm

lemma adicCompletionAlgEquiv_def (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] κ) (s : κ →ₐ[k] R̂(R))
    (hs : ((AdicCompletion.evalOneₐ (maximalIdeal R)).restrictScalars k).comp s =
      eRes.symm.toAlgHom) :
    adicCompletionAlgEquiv ϖ hϖ eRes s hs =
      (AlgEquiv.ofBijective (IsLocalRing.powerSeriesToAdicCompletion ϖ hϖ s)
        (powerSeriesToAdicCompletion_bijective ϖ hϖ eRes s hs)).symm := rfl

@[simp, grind =] lemma adicCompletionAlgEquiv_symm_apply
    (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] κ) (s : κ →ₐ[k] R̂(R))
    (hs : ((AdicCompletion.evalOneₐ (maximalIdeal R)).restrictScalars k).comp s =
      eRes.symm.toAlgHom) (f : κ⟦X⟧) :
    (adicCompletionAlgEquiv ϖ hϖ eRes s hs).symm f =
      IsLocalRing.powerSeriesToAdicCompletion ϖ hϖ s f := rfl

/-- `IsDiscreteValuationRing.adicCompletionAlgEquiv` sends $\iota_R(\varpi)$ to $X$. -/
@[simp, grind =] theorem adicCompletionAlgEquiv_uniformizer
    (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] κ) (s : κ →ₐ[k] R̂(R))
    (hs : ((AdicCompletion.evalOneₐ (maximalIdeal R)).restrictScalars k).comp s =
      eRes.symm.toAlgHom) :
    adicCompletionAlgEquiv ϖ hϖ eRes s hs (algebraMap R (R̂(R)) ϖ) = PowerSeries.X := by
  apply (adicCompletionAlgEquiv ϖ hϖ eRes s hs).symm.injective
  rw [AlgEquiv.symm_apply_apply, adicCompletionAlgEquiv_symm_apply,
    IsLocalRing.powerSeriesToAdicCompletion_X]

/-- `IsDiscreteValuationRing.adicCompletionAlgEquiv` sends $s(c)$ to $C(c)$. -/
@[simp, grind =] theorem adicCompletionAlgEquiv_section
    (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] κ) (s : κ →ₐ[k] R̂(R))
    (hs : ((AdicCompletion.evalOneₐ (maximalIdeal R)).restrictScalars k).comp s =
      eRes.symm.toAlgHom) (c : κ) :
    adicCompletionAlgEquiv ϖ hϖ eRes s hs (s c) = PowerSeries.C c := by
  apply (adicCompletionAlgEquiv ϖ hϖ eRes s hs).symm.injective
  rw [AlgEquiv.symm_apply_apply, adicCompletionAlgEquiv_symm_apply,
    IsLocalRing.powerSeriesToAdicCompletion_C]

/-- The constant coefficient of `IsDiscreteValuationRing.adicCompletionAlgEquiv` at $x$ equals
$e_{\mathrm{Res}}(\mathrm{ev}_1(x))$. -/
@[simp, grind =] theorem constantCoeff_adicCompletionAlgEquiv
    (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] κ) (s : κ →ₐ[k] R̂(R))
    (hs : ((AdicCompletion.evalOneₐ (maximalIdeal R)).restrictScalars k).comp s =
      eRes.symm.toAlgHom) (x : R̂(R)) :
    PowerSeries.constantCoeff (adicCompletionAlgEquiv ϖ hϖ eRes s hs x) =
      eRes (AdicCompletion.evalOneₐ (maximalIdeal R) x) := by
  apply eRes.symm.injective
  rw [eRes.symm_apply_apply, ← IsLocalRing.evalOneₐ_powerSeriesToAdicCompletion ϖ hϖ eRes s hs,
    ← adicCompletionAlgEquiv_symm_apply ϖ hϖ eRes s hs, AlgEquiv.symm_apply_apply]

/-- Formal Taylor jet homomorphism $R \to \kappa\llbracket X \rrbracket$ along $\varpi$ and section
$s : \kappa \to \widehat{R}$ of $e_{\mathrm{Res}} : R / \mathfrak{m}_R \simeq_k \kappa$. -/
noncomputable def adicJet (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] κ) (s : κ →ₐ[k] R̂(R))
    (hs : ((AdicCompletion.evalOneₐ (maximalIdeal R)).restrictScalars k).comp s =
      eRes.symm.toAlgHom) : R →ₐ[k] κ⟦X⟧ :=
  (adicCompletionAlgEquiv ϖ hϖ eRes s hs).toAlgHom.comp (IsScalarTower.toAlgHom k R (R̂(R)))

lemma adicJet_def (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] κ) (s : κ →ₐ[k] R̂(R))
    (hs : ((AdicCompletion.evalOneₐ (maximalIdeal R)).restrictScalars k).comp s =
      eRes.symm.toAlgHom) :
    adicJet ϖ hϖ eRes s hs =
      (adicCompletionAlgEquiv ϖ hϖ eRes s hs).toAlgHom.comp
        (IsScalarTower.toAlgHom k R (R̂(R))) := rfl

@[simp, grind =] lemma adicJet_apply (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] κ) (s : κ →ₐ[k] R̂(R))
    (hs : ((AdicCompletion.evalOneₐ (maximalIdeal R)).restrictScalars k).comp s =
      eRes.symm.toAlgHom) (r : R) :
    adicJet ϖ hϖ eRes s hs r =
      adicCompletionAlgEquiv ϖ hϖ eRes s hs (algebraMap R (R̂(R)) r) := rfl

/-- `IsDiscreteValuationRing.adicJet` sends $\varpi \in R$ to $X$. -/
theorem adicJet_uniformizer (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] κ) (s : κ →ₐ[k] R̂(R))
    (hs : ((AdicCompletion.evalOneₐ (maximalIdeal R)).restrictScalars k).comp s =
      eRes.symm.toAlgHom) :
    adicJet ϖ hϖ eRes s hs ϖ = PowerSeries.X := by
  rw [adicJet_apply, adicCompletionAlgEquiv_uniformizer]

/-- `[X^0]` of `IsDiscreteValuationRing.adicJet` at $r$ equals $e_{\mathrm{Res}}(\overline{r})$. -/
theorem constantCoeff_adicJet (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] κ) (s : κ →ₐ[k] R̂(R))
    (hs : ((AdicCompletion.evalOneₐ (maximalIdeal R)).restrictScalars k).comp s =
      eRes.symm.toAlgHom) (r : R) :
    PowerSeries.constantCoeff (adicJet ϖ hϖ eRes s hs r) =
      eRes (Ideal.Quotient.mk (maximalIdeal R) r) := by
  rw [adicJet_apply, constantCoeff_adicCompletionAlgEquiv, AdicCompletion.algebraMap_apply,
    AdicCompletion.evalOneₐ_of, Algebra.algebraMap_self_apply]

/-- `IsDiscreteValuationRing.adicJet` $R \to \kappa\llbracket X \rrbracket$ is injective. -/
theorem adicJet_injective (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] κ) (s : κ →ₐ[k] R̂(R))
    (hs : ((AdicCompletion.evalOneₐ (maximalIdeal R)).restrictScalars k).comp s =
      eRes.symm.toAlgHom) :
    Function.Injective (adicJet ϖ hϖ eRes s hs) := by
  let m := maximalIdeal R
  rw [RingHom.injective_iff_ker_eq_bot, Submodule.eq_bot_iff]
  intro r hr
  have hr_adic : algebraMap R (AdicCompletion m R) r = 0 :=
    (adicCompletionAlgEquiv ϖ hϖ eRes s hs).injective
      ((adicJet_apply ϖ hϖ eRes s hs r).symm.trans (hr.trans (map_zero _).symm))
  refine eq_zero_of_forall_mem_maximalIdeal_pow fun n ↦ ?_
  have hev := congr_arg (AdicCompletion.evalₐ m n) hr_adic
  rw [AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of, map_zero] at hev
  exact Ideal.Quotient.eq_zero_iff_mem.mp hev

end AdicCompletionEquivAndJet

section RationalSection

variable {k R : Type*} [CommRing k] [CommRing R] [IsLocalRing R] [Algebra k R]

/-- At $e_{\mathrm{Res}} : R / \mathfrak{m}_R \simeq_k k$, the structure map $k \to \widehat{R}$
lifts $e_{\mathrm{Res}}^{-1}$ modulo $\mathfrak{m}_R$. -/
lemma rationalSection_comp_evalOne (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] k) :
    ((AdicCompletion.evalOneₐ (maximalIdeal R)).restrictScalars k).comp
      (Algebra.ofId k (R̂(R))) = eRes.symm.toAlgHom := by
  ext

end RationalSection

section RationalAdicCompletion

open scoped PowerSeries

variable {k R : Type*} [CommRing k] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Algebra k R]

/-- Rational $k$-algebra isomorphism $\widehat{R} \simeq_k k\llbracket X \rrbracket$ at
$e_{\mathrm{Res}} : R / \mathfrak{m}_R \simeq_k k$ and uniformizer $\varpi$. -/
noncomputable def rationalAdicCompletionAlgEquiv (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] k) : R̂(R) ≃ₐ[k] k⟦X⟧ :=
  adicCompletionAlgEquiv ϖ hϖ eRes (Algebra.ofId k (R̂(R))) (rationalSection_comp_evalOne eRes)

lemma rationalAdicCompletionAlgEquiv_def (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] k) :
    rationalAdicCompletionAlgEquiv ϖ hϖ eRes =
      adicCompletionAlgEquiv ϖ hϖ eRes (Algebra.ofId k (R̂(R)))
        (rationalSection_comp_evalOne eRes) := rfl

@[simp, grind =] lemma rationalAdicCompletionAlgEquiv_symm_apply
    (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] k) (f : k⟦X⟧) :
    (rationalAdicCompletionAlgEquiv ϖ hϖ eRes).symm f =
      IsLocalRing.powerSeriesToAdicCompletion ϖ hϖ (Algebra.ofId k (R̂(R))) f := rfl

/-- `IsDiscreteValuationRing.rationalAdicCompletionAlgEquiv` sends $\iota_R(\varpi)$ to $X$. -/
@[simp, grind =] theorem rationalAdicCompletionAlgEquiv_uniformizer
    (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ}) (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] k) :
    rationalAdicCompletionAlgEquiv ϖ hϖ eRes (algebraMap R (R̂(R)) ϖ) = PowerSeries.X :=
  adicCompletionAlgEquiv_uniformizer ϖ hϖ eRes _ (rationalSection_comp_evalOne eRes)

/-- Constant coefficient of `IsDiscreteValuationRing.rationalAdicCompletionAlgEquiv` at $x$. -/
@[simp, grind =] theorem constantCoeff_rationalAdicCompletionAlgEquiv
    (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ}) (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] k)
    (x : R̂(R)) :
    PowerSeries.constantCoeff (rationalAdicCompletionAlgEquiv ϖ hϖ eRes x) =
      eRes (AdicCompletion.evalOneₐ (maximalIdeal R) x) :=
  constantCoeff_adicCompletionAlgEquiv ϖ hϖ eRes _ (rationalSection_comp_evalOne eRes) x

/-- Rational formal Taylor jet homomorphism $R \to k\llbracket X \rrbracket$ at
$e_{\mathrm{Res}} : R / \mathfrak{m}_R \simeq_k k$ and uniformizer $\varpi$. -/
noncomputable def rationalAdicJet (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] k) : R →ₐ[k] k⟦X⟧ :=
  adicJet ϖ hϖ eRes (Algebra.ofId k (R̂(R))) (rationalSection_comp_evalOne eRes)

lemma rationalAdicJet_def (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] k) :
    rationalAdicJet ϖ hϖ eRes =
      adicJet ϖ hϖ eRes (Algebra.ofId k (R̂(R))) (rationalSection_comp_evalOne eRes) := rfl

@[simp, grind =] lemma rationalAdicJet_apply (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] k) (r : R) :
    rationalAdicJet ϖ hϖ eRes r =
      rationalAdicCompletionAlgEquiv ϖ hϖ eRes (algebraMap R (R̂(R)) r) := rfl

/-- `IsDiscreteValuationRing.rationalAdicJet` sends the uniformizer $\varpi$ to $X$. -/
theorem rationalAdicJet_uniformizer (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] k) :
    rationalAdicJet ϖ hϖ eRes ϖ = PowerSeries.X :=
  adicJet_uniformizer ϖ hϖ eRes _ (rationalSection_comp_evalOne eRes)

/-- Constant coefficient of `IsDiscreteValuationRing.rationalAdicJet` at $r$. -/
theorem constantCoeff_rationalAdicJet (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] k) (r : R) :
    PowerSeries.constantCoeff (rationalAdicJet ϖ hϖ eRes r) =
      eRes (Ideal.Quotient.mk (maximalIdeal R) r) :=
  constantCoeff_adicJet ϖ hϖ eRes _ (rationalSection_comp_evalOne eRes) r

/-- `IsDiscreteValuationRing.rationalAdicJet` $R \to k\llbracket X \rrbracket$ is injective. -/
theorem rationalAdicJet_injective (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] k) :
    Function.Injective (rationalAdicJet ϖ hϖ eRes) :=
  adicJet_injective ϖ hϖ eRes _ (rationalSection_comp_evalOne eRes)

end RationalAdicCompletion

end IsDiscreteValuationRing
