module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.Basic
public import TauCeti.NumberTheory.Padics.PrincipalUnits
public import TauCeti.RingTheory.Iwasawa.Char.Ideal
public import TauCeti.RingTheory.Iwasawa.LambdaInvariant
public import TauCeti.RingTheory.Iwasawa.MuInvariant
public import TauCeti.RingTheory.Iwasawa.PseudoIsomorphism
public import PaperLib.NumberTheory.Iwasawa.TateSpectralSouleCokernel.IwasawaTateDescent

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Index
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.PowerSeries
import TauCeti.NumberTheory.Padics.PowerSeriesIdeal
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.Iwasawa.PseudoNull
import TauCeti.RingTheory.Iwasawa.StructureTheorem
import TauCeti.RingTheory.Polynomial.Distinguished
import TauCeti.RingTheory.PowerSeries.Weierstrass.HeightOne
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Cyclotomic Descent, Evaluation Quotients, and Finiteness Criteria over $\Lambda$

Under standard Lean axioms, this module develops the algebraic and $p$-adic analytic descent
machinery connecting the Iwasawa algebra $\Lambda = \mathbb{Z}_p\llbracket X \rrbracket$,
Tate-twist evaluation quotients, norm-compatible $p$-adic unit towers, and $p^m$-power
quotient surjectivity for finite-index unit subgroups.

## Main declarations

1. **Evaluation algebra homomorphism and quotient $\Lambda / (X - a) \simeq \mathbb{Z}_p$**:
   `evalPadicPowerSeries_mul`, `evalPadicPowerSeries_coe_poly`,
   `evalPadicAlgHom`, `ker_evalPadicAlgHom`, `quotSpanXSubCEquivPadicInt`,
   `isPrime_span_X_sub_C`, `prime_X_sub_C`, `dvd_X_sub_C_iff_eval_eq_zero`.
2. **Five-way TFAE finiteness criterion and Tate-twist exceptional weights**:
   `finite_ker_iff_of_isPseudoIsomorphism`, `finite_quotSMulTop_iff_of_isPseudoIsomorphism`,
   `tfae_finite_quotSMulTop_X_sub_C`, `finite_exceptional_tateTwist_weights`,
   `finite_exceptional_tateTwist_weights_nat`, `forall_finite_of_charIdeal_eq_top`,
   `tfae_finite_isotypic_X_sub_C`.
3. **Norm-compatible $p$-adic unit towers and finite-index unit surjectivity**:
   `padicCompletionUnitsMapLinear`, `NormCompatibleUnitTower`, `iwasawaUnits`,
   `iwasawaUnitsProj`, `surjective_modPowQuot_of_coprime_index`,
   `surjective_modPowQuot_units_of_index_eq_classNumber`,
   `surjective_padicCompletionUnits_proj_of_index_eq_classNumber`.
4. **Instantiated non-vacuity examples and constant unit towers**:
   `classNumber_cyclotomicField_three`, `surjective_modPowQuot_cyclotomicField_three`,
   `constantUnitTower`, `constantIwasawaUnit`.
-/

public section

open IsLocalRing PowerSeries PaperLib.Iwasawa.TateDescent
open scoped Pointwise Polynomial PowerSeries NumberField

namespace PaperLib.Iwasawa.CyclotomicDescent

/-! ### 1. Evaluation Algebra Homomorphism and Quotient $\Lambda / (X - a) \simeq \mathbb{Z}_p$ -/

section EvaluationAlgHom

variable {p : ℕ} [hp : Fact p.Prime]

private lemma hasEval_of_dvd {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a) : PowerSeries.HasEval a :=
  TauCeti.Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.mpr ha

private lemma evalPadicPowerSeries_eq_aeval {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a)
    (F : ℤ_[p]⟦X⟧) :
    evalPadicPowerSeries F a = PowerSeries.aeval (hasEval_of_dvd ha) F := by
  rw [evalPadicPowerSeries_def]
  exact (PowerSeries.hasSum_smul_pow_aeval (A := ℤ_[p]) (R := ℤ_[p]) (S := ℤ_[p])
    (hasEval_of_dvd ha) (f := F) (c := fun n ↦ F.coeff n) (fun _ ↦ rfl)).tsum_eq

/-- **Multiplicativity of $p$-adic power series evaluation on $p \mathbb{Z}_p$.** -/
theorem evalPadicPowerSeries_mul {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a) (F G : ℤ_[p]⟦X⟧) :
    evalPadicPowerSeries (F * G) a = evalPadicPowerSeries F a * evalPadicPowerSeries G a := by
  simp only [evalPadicPowerSeries_eq_aeval ha, map_mul]

/-- Evaluating the power-series coercion of $P \in \mathbb{Z}_p[X]$ at $a \in \mathbb{Z}_p$
coincides with polynomial evaluation $P(a)$. -/
theorem evalPadicPowerSeries_coe_poly (P : ℤ_[p][X]) (a : ℤ_[p]) :
    evalPadicPowerSeries (P : ℤ_[p]⟦X⟧) a = P.eval a := by
  rw [evalPadicPowerSeries_def, Polynomial.eval_eq_sum, Polynomial.sum_def]
  simp only [Polynomial.coeff_coe]
  exact (hasSum_sum_of_ne_finset_zero (s := P.support) fun n hn ↦ by
    rw [Polynomial.notMem_support_iff.mp hn, zero_mul]).tsum_eq

/-- The **evaluation $\mathbb{Z}_p$-algebra homomorphism**
$\mathrm{ev}_a : \mathbb{Z}_p\llbracket X \rrbracket \to \mathbb{Z}_p$, $F \mapsto F(a)$,
for any $a \in p \mathbb{Z}_p$. -/
noncomputable def evalPadicAlgHom {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a) :
    ℤ_[p]⟦X⟧ →ₐ[ℤ_[p]] ℤ_[p] where
  toFun F := evalPadicPowerSeries F a
  map_one' := by rw [← map_one PowerSeries.C, evalPadicPowerSeries_C]
  map_mul' := evalPadicPowerSeries_mul ha
  map_zero' := zero_evalPadicPowerSeries a
  map_add' F G := evalPadicPowerSeries_add F G ha
  commutes' r := evalPadicPowerSeries_C r a

/-- Applying `evalPadicAlgHom` recovers `evalPadicPowerSeries`. -/
@[simp] theorem evalPadicAlgHom_apply {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a) (F : ℤ_[p]⟦X⟧) :
    evalPadicAlgHom ha F = evalPadicPowerSeries F a := by rw [evalPadicAlgHom]; rfl

/-- `evalPadicAlgHom` sends $X$ to $a$. -/
theorem evalPadicAlgHom_X {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a) :
    evalPadicAlgHom ha PowerSeries.X = a := evalPadicPowerSeries_X a

/-- `evalPadicAlgHom` fixes constants $C(c)$. -/
theorem evalPadicAlgHom_C {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a) (c : ℤ_[p]) :
    evalPadicAlgHom ha (PowerSeries.C c) = c := evalPadicPowerSeries_C c a

/-- `evalPadicAlgHom` agrees with polynomial evaluation on $\mathbb{Z}_p[X]$. -/
theorem evalPadicAlgHom_coe_poly {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a) (P : ℤ_[p][X]) :
    evalPadicAlgHom ha (P : ℤ_[p]⟦X⟧) = P.eval a := evalPadicPowerSeries_coe_poly P a

/-- `evalPadicAlgHom` is surjective onto $\mathbb{Z}_p$. -/
theorem evalPadicAlgHom_surjective {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a) :
    Function.Surjective (evalPadicAlgHom ha) :=
  fun r ↦ ⟨PowerSeries.C r, evalPadicAlgHom_C ha r⟩

/-- Explicit Weierstrass division by $X - a$ in $\mathbb{Z}_p\llbracket X \rrbracket$:
$(X - a) Q = F - F(a)$. -/
theorem exists_X_sub_C_mul_eq_sub_eval {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a) (F : ℤ_[p]⟦X⟧) :
    ∃ Q : ℤ_[p]⟦X⟧,
      (PowerSeries.X - PowerSeries.C a) * Q =
        F - PowerSeries.C (evalPadicPowerSeries F a) := by
  refine ⟨PowerSeries.divXSubC (hasEval_of_dvd ha) F, ?_⟩
  rw [evalPadicPowerSeries_eq_aeval ha]
  exact eq_sub_of_add_eq (PadicInt.X_sub_C_mul_divXSubC_add_C_aeval ha F)

/-- **Exact kernel of $p$-adic evaluation**: $\ker(\mathrm{ev}_a) = (X - a)$. -/
theorem ker_evalPadicAlgHom {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a) :
    RingHom.ker (evalPadicAlgHom ha).toRingHom =
      Ideal.span {(PowerSeries.X - PowerSeries.C a : ℤ_[p]⟦X⟧)} := by
  apply le_antisymm
  · intro F hF
    rw [RingHom.mem_ker] at hF
    have hF0 : evalPadicPowerSeries F a = 0 := by
      simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evalPadicAlgHom_apply] using hF
    obtain ⟨Q, hQ⟩ := exists_X_sub_C_mul_eq_sub_eval ha F
    rw [hF0, map_zero, sub_zero] at hQ
    exact Ideal.mem_span_singleton.mpr ⟨Q, hQ.symm⟩
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change evalPadicAlgHom ha (PowerSeries.X - PowerSeries.C a) = 0
    rw [map_sub, evalPadicAlgHom_X, evalPadicAlgHom_C, sub_self]

/-- **Quotient isomorphism $\Lambda / (X - a) \simeq_{\mathbb{Z}_p} \mathbb{Z}_p$.** -/
noncomputable def quotSpanXSubCEquivPadicInt {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a) :
    (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(PowerSeries.X - PowerSeries.C a : ℤ_[p]⟦X⟧)}) ≃ₐ[ℤ_[p]] ℤ_[p] :=
  (Ideal.quotientEquivAlgOfEq ℤ_[p] (ker_evalPadicAlgHom ha).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (evalPadicAlgHom_surjective ha))

/-- Applying `quotSpanXSubCEquivPadicInt` to a residue class evaluates at $a$. -/
@[simp] theorem quotSpanXSubCEquivPadicInt_mk {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a) (F : ℤ_[p]⟦X⟧) :
    quotSpanXSubCEquivPadicInt ha (Ideal.Quotient.mk _ F) = evalPadicPowerSeries F a := by
  rw [quotSpanXSubCEquivPadicInt]; exact evalPadicAlgHom_apply ha F

/-- The linear factor $X - C(a)$ is nonzero in $\mathbb{Z}_p\llbracket X \rrbracket$. -/
theorem X_sub_C_ne_zero (a : ℤ_[p]) :
    (PowerSeries.X - PowerSeries.C a : ℤ_[p]⟦X⟧) ≠ 0 := by
  intro h
  have h1 := congrArg (PowerSeries.coeff 1) h
  simp only [map_sub, PowerSeries.coeff_one_X, PowerSeries.coeff_C, one_ne_zero, ↓reduceIte,
    sub_zero, map_zero] at h1

/-- The principal ideal $(X - a)$ is prime in $\mathbb{Z}_p\llbracket X \rrbracket$ for
$a \in p\mathbb{Z}_p$. -/
theorem isPrime_span_X_sub_C {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a) :
    (Ideal.span {(PowerSeries.X - PowerSeries.C a : ℤ_[p]⟦X⟧)}).IsPrime := by
  rw [← ker_evalPadicAlgHom ha]; exact RingHom.ker_isPrime _

/-- **Primality of $X - a$ in $\mathbb{Z}_p\llbracket X \rrbracket$.** -/
theorem prime_X_sub_C {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a) :
    Prime (PowerSeries.X - PowerSeries.C a : ℤ_[p]⟦X⟧) :=
  (Ideal.span_singleton_prime (X_sub_C_ne_zero a)).mp (isPrime_span_X_sub_C ha)

/-- **Divisibility by $X - a$ via vanishing at $a$**: $(X - a) \mid F \iff F(a) = 0$. -/
theorem dvd_X_sub_C_iff_eval_eq_zero {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a) (F : ℤ_[p]⟦X⟧) :
    (PowerSeries.X - PowerSeries.C a) ∣ F ↔ evalPadicPowerSeries F a = 0 := by
  rw [evalPadicPowerSeries_eq_aeval ha]; exact PadicInt.X_sub_C_dvd_iff_aeval_eq_zero ha F

/-- The linear polynomial $X - C(a) \in \mathbb{Z}_p[X]$ is distinguished at
$\mathfrak{m}_{\mathbb{Z}_p}$ whenever $a \in p \mathbb{Z}_p$. -/
theorem isDistinguishedAt_X_sub_C {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a) :
    (Polynomial.X - Polynomial.C a : ℤ_[p][X]).IsDistinguishedAt (maximalIdeal ℤ_[p]) := by
  refine ⟨⟨fun {i} hi ↦ ?_⟩, Polynomial.monic_X_sub_C a⟩
  rw [Polynomial.natDegree_X_sub_C] at hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub,
    PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  exact dvd_neg.mpr ha

/-- The linear polynomial $X - C(a) \in \mathbb{Z}_p[X]$ is irreducible for
$a \in p \mathbb{Z}_p$. -/
theorem irreducible_poly_X_sub_C {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a) :
    Irreducible (Polynomial.X - Polynomial.C a : ℤ_[p][X]) := by
  have hcoe : ((Polynomial.X - Polynomial.C a : ℤ_[p][X]) : ℤ_[p]⟦X⟧) =
      PowerSeries.X - PowerSeries.C a := by simp
  have hpr : Prime (Polynomial.X - Polynomial.C a : ℤ_[p][X]) :=
    ((isDistinguishedAt_X_sub_C ha).prime_coe_iff).mp (hcoe.symm ▸ prime_X_sub_C ha)
  exact hpr.irreducible

/-- The prime ideal $(X - a)$ has height $1$ in $\mathbb{Z}_p\llbracket X \rrbracket$. -/
theorem height_span_X_sub_C {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a) :
    (Ideal.span {(PowerSeries.X - PowerSeries.C a : ℤ_[p]⟦X⟧)}).height = 1 := by
  have : (Ideal.span {(PowerSeries.X - PowerSeries.C a : ℤ_[p]⟦X⟧)}).IsPrime :=
    isPrime_span_X_sub_C ha
  rw [PowerSeries.height_eq_one_iff_of_isDiscreteValuationRing PadicInt.irreducible_p]
  exact Or.inr ⟨Polynomial.X - Polynomial.C a, isDistinguishedAt_X_sub_C ha,
    irreducible_poly_X_sub_C ha, by simp⟩

end EvaluationAlgHom

/-! ### 2. Five-Way TFAE Finiteness Criterion for Finitely Generated Torsion $\Lambda$-Modules -/

section TFAE

variable {p : ℕ} [hp : Fact p.Prime]

private lemma ringKrullDim_padicPowerSeries : ringKrullDim ℤ_[p]⟦X⟧ = 2 :=
  TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing

/-- **Snake-lemma kernel finiteness transfer under pseudo-isomorphisms.** -/
theorem finite_ker_iff_of_isPseudoIsomorphism {M N : Type*}
    [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] [AddCommGroup N] [Module ℤ_[p]⟦X⟧ N]
    {f : M →ₗ[ℤ_[p]⟦X⟧] N} (hf : TauCeti.Iwasawa.IsPseudoIsomorphism f) (g : ℤ_[p]⟦X⟧) :
    Finite (LinearMap.ker (LinearMap.lsmul ℤ_[p]⟦X⟧ M g)) ↔
      Finite (LinearMap.ker (LinearMap.lsmul ℤ_[p]⟦X⟧ N g)) := by
  rw [← Submodule.torsionBy_eq_ker_lsmul, ← Submodule.torsionBy_eq_ker_lsmul]
  exact hf.finite_torsionBy_iff (ringKrullDim_padicPowerSeries (p := p)) g

/-- **Snake-lemma cokernel finiteness transfer under pseudo-isomorphisms.** -/
theorem finite_quotSMulTop_iff_of_isPseudoIsomorphism {M N : Type*}
    [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] [AddCommGroup N] [Module ℤ_[p]⟦X⟧ N]
    {f : M →ₗ[ℤ_[p]⟦X⟧] N} (hf : TauCeti.Iwasawa.IsPseudoIsomorphism f) (g : ℤ_[p]⟦X⟧) :
    Finite (M ⧸ g • (⊤ : Submodule ℤ_[p]⟦X⟧ M)) ↔
      Finite (N ⧸ g • (⊤ : Submodule ℤ_[p]⟦X⟧ N)) :=
  hf.finite_quotSMulTop_iff (ringKrullDim_padicPowerSeries (p := p)) g

private lemma finite_quotSMulTop_quotient_pow_of_notMem {𝔭 : Ideal ℤ_[p]⟦X⟧} [𝔭.IsPrime]
    (hht : 𝔭.height = 1) {g : ℤ_[p]⟦X⟧} (hg : g ∉ 𝔭) (n : ℕ) :
    Finite ((ℤ_[p]⟦X⟧ ⧸ 𝔭 ^ n) ⧸ g • (⊤ : Submodule ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ 𝔭 ^ n))) := by
  let I : Ideal ℤ_[p]⟦X⟧ := 𝔭 ^ n ⊔ Ideal.span {g}
  have hpn : TauCeti.Iwasawa.IsPseudoNull ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ I) := by
    rw [TauCeti.Iwasawa.isPseudoNull_quotient_iff]
    intro 𝔮 hI𝔮
    have h𝔭𝔮 : 𝔭 ≤ 𝔮.asIdeal := 𝔮.isPrime.le_of_pow_le (le_sup_left.trans hI𝔮)
    have hg𝔮 : g ∈ 𝔮.asIdeal := (le_sup_right.trans hI𝔮) (Ideal.mem_span_singleton_self g)
    simpa only [hht] using
      Ideal.height_strict_mono_of_isPrime (lt_of_le_of_ne h𝔭𝔮 fun heq ↦ hg (heq ▸ hg𝔮))
  have : Finite (ℤ_[p]⟦X⟧ ⧸ I) :=
    (TauCeti.Iwasawa.isPseudoNull_iff_finite (ringKrullDim_padicPowerSeries (p := p))).mp hpn
  let q : ℤ_[p]⟦X⟧ →ₗ[ℤ_[p]⟦X⟧]
      (ℤ_[p]⟦X⟧ ⧸ 𝔭 ^ n) ⧸ g • (⊤ : Submodule ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ 𝔭 ^ n)) :=
    (g • (⊤ : Submodule ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ 𝔭 ^ n))).mkQ.comp (𝔭 ^ n).mkQ
  have hle : I ≤ LinearMap.ker q := sup_le
    (fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero (𝔭 ^ n)).mpr hx, Submodule.Quotient.mk_zero])
    ((Ideal.span_singleton_le_iff_mem _).mpr <| by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ⟨(𝔭 ^ n).mkQ 1, Submodule.mem_top, by
        change g • (𝔭 ^ n).mkQ 1 = (𝔭 ^ n).mkQ g; rw [← map_smul, smul_eq_mul, mul_one]⟩)
  refine Finite.of_surjective (Submodule.liftQ I q hle) fun y ↦ ?_
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (𝔭 ^ n) z
  exact ⟨Submodule.Quotient.mk x, rfl⟩

private lemma finite_ker_quotient_pow_of_notMem {𝔭 : Ideal ℤ_[p]⟦X⟧} [𝔭.IsPrime]
    (hht : 𝔭.height = 1) {g : ℤ_[p]⟦X⟧} (hg : g ∉ 𝔭) (n : ℕ) :
    Finite (LinearMap.ker (LinearMap.lsmul ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ 𝔭 ^ n) g)) := by
  obtain ⟨π, hπ_eq⟩ : ∃ π : ℤ_[p]⟦X⟧, 𝔭 = Ideal.span {π} := by
    rcases (PowerSeries.height_eq_one_iff_of_isDiscreteValuationRing
      PadicInt.irreducible_p 𝔭).mp hht with rfl | ⟨F, -, -, rfl⟩
    · exact ⟨PowerSeries.C (p : ℤ_[p]), rfl⟩
    · exact ⟨(F : ℤ_[p]⟦X⟧), rfl⟩
  have hπ_ne : π ≠ 0 := by
    intro h0
    have hbot : 𝔭 = ⊥ := by rw [hπ_eq, h0, Ideal.span_singleton_zero]
    rw [hbot, Ideal.height_bot] at hht; exact zero_ne_one hht
  have hπ_prime : Prime π := (Ideal.span_singleton_prime hπ_ne).mp (hπ_eq ▸ inferInstance)
  have hnot_dvd : ¬ π ∣ g := by rwa [← Ideal.mem_span_singleton, ← hπ_eq]
  have hdvd_pow : ∀ (k : ℕ) (r : ℤ_[p]⟦X⟧), π ^ k ∣ g * r → π ^ k ∣ r := by
    intro k
    induction k with
    | zero => intro _ _; simp
    | succ k ih =>
      intro r hmem
      have hπ_dvd_r : π ∣ r :=
        (hπ_prime.dvd_or_dvd (dvd_trans (dvd_pow_self π (Nat.succ_ne_zero k)) hmem)).resolve_left
          hnot_dvd
      obtain ⟨s, rfl⟩ := hπ_dvd_r
      rw [pow_succ'] at hmem ⊢
      exact mul_dvd_mul_left π (ih s ((mul_dvd_mul_iff_left hπ_ne).mp
        (by simpa only [mul_left_comm] using hmem)))
  have hker_bot : LinearMap.ker (LinearMap.lsmul ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ 𝔭 ^ n) g) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [LinearMap.mem_ker, LinearMap.lsmul_apply] at hx
    have hmem : g * r ∈ 𝔭 ^ n := (Ideal.Quotient.eq_zero_iff_mem).mp hx
    rw [hπ_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
    rw [Ideal.Quotient.eq_zero_iff_mem, hπ_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact hdvd_pow n r hmem
  rw [hker_bot]; infer_instance

private lemma not_finite_quotSMulTop_span_X_sub_C_pow {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a)
    {n : ℕ} (hn : n ≠ 0) :
    ¬ Finite ((ℤ_[p]⟦X⟧ ⧸ Ideal.span {(PowerSeries.X - PowerSeries.C a : ℤ_[p]⟦X⟧)} ^ n) ⧸
      (PowerSeries.X - PowerSeries.C a) •
        (⊤ : Submodule ℤ_[p]⟦X⟧
          (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(PowerSeries.X - PowerSeries.C a : ℤ_[p]⟦X⟧)} ^ n))) := by
  let g : ℤ_[p]⟦X⟧ := PowerSeries.X - PowerSeries.C a
  let I : Ideal ℤ_[p]⟦X⟧ := Ideal.span {g}
  let q : ℤ_[p]⟦X⟧ ⧸ I ^ n →ₗ[ℤ_[p]⟦X⟧] ℤ_[p]⟦X⟧ ⧸ I :=
    Submodule.mapQ (I ^ n) I LinearMap.id (Ideal.pow_le_self hn)
  have hle : g • (⊤ : Submodule ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ I ^ n)) ≤ LinearMap.ker q := by
    rintro _ ⟨y, -, rfl⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [LinearMap.mem_ker]
    change (Submodule.Quotient.mk (g * r) : ℤ_[p]⟦X⟧ ⧸ I) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact Ideal.mul_mem_right r I (Ideal.mem_span_singleton_self g)
  let surj := fun x ↦ quotSpanXSubCEquivPadicInt ha (Submodule.liftQ _ q hle x)
  have hsurj : Function.Surjective surj := fun y ↦ by
    obtain ⟨r, hr⟩ := evalPadicAlgHom_surjective ha y
    refine ⟨Submodule.Quotient.mk (Ideal.Quotient.mk (I ^ n) r), ?_⟩
    change quotSpanXSubCEquivPadicInt ha (Ideal.Quotient.mk I r) = y
    rw [quotSpanXSubCEquivPadicInt_mk]; exact hr
  intro hfin
  have : Finite ℤ_[p] := Finite.of_surjective surj hsurj
  exact not_finite ℤ_[p]

private lemma not_finite_ker_span_X_sub_C_pow {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a)
    {n : ℕ} (hn : n ≠ 0) :
    ¬ Finite (LinearMap.ker (LinearMap.lsmul ℤ_[p]⟦X⟧
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(PowerSeries.X - PowerSeries.C a : ℤ_[p]⟦X⟧)} ^ n)
      (PowerSeries.X - PowerSeries.C a))) := by
  let g : ℤ_[p]⟦X⟧ := PowerSeries.X - PowerSeries.C a
  let I : Ideal ℤ_[p]⟦X⟧ := Ideal.span {g}
  have hgn : g * g ^ (n - 1) = g ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
  let φ0 : ℤ_[p]⟦X⟧ →ₗ[ℤ_[p]⟦X⟧] ℤ_[p]⟦X⟧ ⧸ I ^ n :=
    (I ^ n).mkQ.comp (LinearMap.lsmul ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧ (g ^ (n - 1)))
  have hI_le : I ≤ LinearMap.ker φ0 := by
    rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker, LinearMap.comp_apply,
      LinearMap.lsmul_apply, smul_eq_mul, mul_comm, hgn, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton_self (g ^ n)
  let φ : ℤ_[p]⟦X⟧ ⧸ I →ₗ[ℤ_[p]⟦X⟧] ℤ_[p]⟦X⟧ ⧸ I ^ n := Submodule.liftQ I φ0 hI_le
  have hrange : ∀ x : ℤ_[p]⟦X⟧ ⧸ I,
      φ x ∈ LinearMap.ker (LinearMap.lsmul ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ I ^ n) g) := fun x ↦ by
    obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective I x
    rw [LinearMap.mem_ker, LinearMap.lsmul_apply]
    change g • (I ^ n).mkQ (g ^ (n - 1) * r) = 0
    rw [← map_smul, smul_eq_mul, ← mul_assoc, hgn, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Ideal.span_singleton_pow]
    exact Ideal.mul_mem_right r _ (Ideal.mem_span_singleton_self (g ^ n))
  let ψ : ℤ_[p]⟦X⟧ ⧸ I →
      LinearMap.ker (LinearMap.lsmul ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ I ^ n) g) :=
    fun x ↦ ⟨φ x, hrange x⟩
  have hinj : Function.Injective ψ := fun x y hxy ↦ by
    have h0 : φ (x - y) = 0 := by rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hxy
    obtain ⟨r, hr⟩ := Submodule.mkQ_surjective I (x - y)
    rw [← hr] at h0
    have hmem : g ^ (n - 1) * r ∈ I ^ n := (Submodule.Quotient.mk_eq_zero (I ^ n)).mp h0
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← hgn, mul_comm g] at hmem
    have hgr : g ∣ r := (mul_dvd_mul_iff_left (pow_ne_zero (n - 1) (X_sub_C_ne_zero a))).mp hmem
    exact sub_eq_zero.mp (by
      rw [← hr, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]; exact Ideal.mem_span_singleton.mpr hgr)
  intro hfin
  have : Finite (ℤ_[p]⟦X⟧ ⧸ I) := Finite.of_injective ψ hinj
  have : Finite ℤ_[p] := Finite.of_equiv (ℤ_[p]⟦X⟧ ⧸ I) (quotSpanXSubCEquivPadicInt ha).toEquiv
  exact not_finite ℤ_[p]

private lemma eq_span_X_sub_C_of_mem_of_height_one {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a)
    {𝔭 : Ideal ℤ_[p]⟦X⟧} (hht : 𝔭.height = 1)
    (hmem : (PowerSeries.X - PowerSeries.C a : ℤ_[p]⟦X⟧) ∈ 𝔭) :
    𝔭 = Ideal.span {(PowerSeries.X - PowerSeries.C a : ℤ_[p]⟦X⟧)} := by
  have : (Ideal.span {(PowerSeries.X - PowerSeries.C a : ℤ_[p]⟦X⟧)}).IsPrime :=
    isPrime_span_X_sub_C ha
  by_contra hne
  have hlt := Ideal.height_strict_mono_of_isPrime
    (lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem 𝔭).mpr hmem) (Ne.symm hne))
  rw [height_span_X_sub_C ha, hht] at hlt; exact lt_irrefl 1 hlt

private noncomputable def quotSMulTop_pi_equiv {A : Type*} [CommRing A] {ι : Type*}
    (F : ι → Type*) [∀ i, AddCommGroup (F i)] [∀ i, Module A (F i)] (g : A) :
    ((∀ i, F i) ⧸ g • (⊤ : Submodule A (∀ i, F i))) ≃ₗ[A]
      ∀ i, (F i ⧸ g • (⊤ : Submodule A (F i))) := by
  let ψ : (∀ i, F i) →ₗ[A] ∀ i, (F i ⧸ g • (⊤ : Submodule A (F i))) :=
    LinearMap.pi fun i ↦ (g • (⊤ : Submodule A (F i))).mkQ.comp (LinearMap.proj i)
  have hker : LinearMap.ker ψ = g • (⊤ : Submodule A (∀ i, F i)) := by
    ext e
    simp only [LinearMap.mem_ker, Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top,
      true_and]
    constructor
    · intro he
      have hcoord : ∀ i, ∃ y : F i, g • y = e i := fun i ↦ by
        have hi := congrFun he i
        simp only [ψ, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
          LinearMap.proj_apply, Pi.zero_apply, Submodule.Quotient.mk_eq_zero,
          Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and] at hi
        exact hi
      choose y hy using hcoord; exact ⟨y, funext hy⟩
    · rintro ⟨y, rfl⟩; ext i
      simp only [ψ, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
        LinearMap.proj_apply, Pi.zero_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨y i, Submodule.mem_top, rfl⟩
  have hsurj : Function.Surjective ψ := fun y ↦ by
    choose x hx using fun i ↦ Submodule.mkQ_surjective (g • (⊤ : Submodule A (F i))) (y i)
    exact ⟨x, funext hx⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (ψ.quotKerEquivOfSurjective hsurj)

private def ker_lsmul_pi_equiv {A : Type*} [CommRing A] {ι : Type*}
    (F : ι → Type*) [∀ i, AddCommGroup (F i)] [∀ i, Module A (F i)] (g : A) :
    LinearMap.ker (LinearMap.lsmul A (∀ i, F i) g) ≃ₗ[A]
      ∀ i, LinearMap.ker (LinearMap.lsmul A (F i) g) :=
  { toFun := fun x i ↦ ⟨x.1 i, LinearMap.mem_ker.mpr (congrFun (LinearMap.mem_ker.mp x.2) i)⟩
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    invFun := fun y ↦ ⟨fun i ↦ (y i).1, LinearMap.mem_ker.mpr (funext fun i ↦
      LinearMap.mem_ker.mp (y i).2)⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

private lemma exists_ideal_le_of_prod_le_prime {A : Type*} [CommRing A] {ι : Type*}
    (s : Finset ι) (I : ι → Ideal A) {𝔮 : Ideal A} [h𝔮 : 𝔮.IsPrime]
    (hle : ∏ i ∈ s, I i ≤ 𝔮) : ∃ i ∈ s, I i ≤ 𝔮 := by
  classical
  by_contra hall
  push Not at hall
  have hex : ∀ i ∈ s, ∃ x ∈ I i, x ∉ 𝔮 := fun i hi ↦ IsConcreteLE.not_le_iff_exists.mp (hall i hi)
  choose x hx_mem hx_not using hex
  have hpm : ∏ i ∈ s.attach, x i.1 i.2 ∈ ∏ i ∈ s, I i := by
    rw [← Finset.prod_attach]; exact Ideal.prod_mem_prod fun i _ ↦ hx_mem i.1 i.2
  obtain ⟨i, _, hi⟩ := h𝔮.prod_mem_iff.mp (hle hpm)
  exact hx_not i.1 i.2 hi

/-- **Five-way TFAE finiteness criterion for finitely generated torsion
$\mathbb{Z}_p\llbracket X \rrbracket$-modules.** -/
theorem tfae_finite_quotSMulTop_X_sub_C {M : Type*}
    [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M]
    (hM : Module.IsTorsion ℤ_[p]⟦X⟧ M) {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a) :
    List.TFAE [
      Finite (M ⧸ (PowerSeries.X - PowerSeries.C a : ℤ_[p]⟦X⟧) • (⊤ : Submodule ℤ_[p]⟦X⟧ M)),
      Finite (LinearMap.ker (LinearMap.lsmul ℤ_[p]⟦X⟧ M (PowerSeries.X - PowerSeries.C a))),
      ¬ (TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M ≤
          Ideal.span {(PowerSeries.X - PowerSeries.C a : ℤ_[p]⟦X⟧)}),
      ∀ f : ℤ_[p]⟦X⟧, TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M = Ideal.span {f} →
        evalPadicPowerSeries f a ≠ 0,
      ¬ ((Polynomial.X - Polynomial.C a : ℤ_[p][X]) ∣ TauCeti.Iwasawa.charPoly ℤ_[p] M)
    ] := by
  classical
  let g : ℤ_[p]⟦X⟧ := PowerSeries.X - PowerSeries.C a
  have : (Ideal.span {g}).IsPrime := isPrime_span_X_sub_C ha
  have hdim : ringKrullDim ℤ_[p]⟦X⟧ = 2 := ringKrullDim_padicPowerSeries
  have : UniqueFactorizationMonoid ℤ_[p]⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid (R := ℤ_[p]⟦X⟧) hdim.le
  obtain ⟨ι, hι, 𝔭, n, h𝔭n, φ, hφ⟩ :=
    TauCeti.Iwasawa.exists_isPseudoIsomorphism_pi_quotient_pow (A := ℤ_[p]⟦X⟧) hM
  have : Finite ι := Finite.of_fintype ι
  let F : ι → Type _ := fun i ↦ ℤ_[p]⟦X⟧ ⧸ (𝔭 i).asIdeal ^ n i
  let E := ∀ i : ι, F i
  have hE_tors : Module.IsTorsion ℤ_[p]⟦X⟧ E := by
    have hfac : ∀ i : ι, ∃ r : ℤ_[p]⟦X⟧, r ≠ 0 ∧ r ∈ (𝔭 i).asIdeal ^ n i := fun i ↦ by
      have hne : (𝔭 i).asIdeal ≠ ⊥ := fun hbot ↦ by have := (h𝔭n i).1; simp [hbot] at this
      obtain ⟨r, hr_mem, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact ⟨r ^ n i, pow_ne_zero _ hr0, Ideal.pow_mem_pow hr_mem _⟩
    choose r hr0 hr_mem using hfac
    intro e
    refine ⟨⟨∏ i, r i, mem_nonZeroDivisors_of_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hr0 i)⟩, funext fun i ↦ ?_⟩
    change (∏ j, r j) • e i = 0
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_smul]
    obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective _ (e i)
    rw [← hs, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero, smul_eq_mul, smul_eq_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (hr_mem i))
  have h0_iff : Finite (M ⧸ g • (⊤ : Submodule ℤ_[p]⟦X⟧ M)) ↔ ∀ i : ι, g ∉ (𝔭 i).asIdeal := by
    rw [finite_quotSMulTop_iff_of_isPseudoIsomorphism hφ g,
      Equiv.finite_iff (quotSMulTop_pi_equiv F g).toEquiv]
    refine ⟨fun hfin i hmem ↦ ?_, fun hnot ↦ ?_⟩
    · have hfi : Finite (F i ⧸ g • (⊤ : Submodule ℤ_[p]⟦X⟧ (F i))) :=
        @Finite.of_surjective _ _ hfin (fun x : ∀ j, _ ↦ x i) (Function.surjective_eval i)
      exact not_finite_quotSMulTop_span_X_sub_C_pow ha (h𝔭n i).2
        (eq_span_X_sub_C_of_mem_of_height_one ha (h𝔭n i).1 hmem ▸ hfi)
    · have : ∀ i, Finite (F i ⧸ g • (⊤ : Submodule ℤ_[p]⟦X⟧ (F i))) :=
        fun i ↦ finite_quotSMulTop_quotient_pow_of_notMem (h𝔭n i).1 (hnot i) (n i)
      exact Pi.finite
  have h1_iff : Finite (LinearMap.ker (LinearMap.lsmul ℤ_[p]⟦X⟧ M g)) ↔
      ∀ i : ι, g ∉ (𝔭 i).asIdeal := by
    rw [finite_ker_iff_of_isPseudoIsomorphism hφ g,
      Equiv.finite_iff (ker_lsmul_pi_equiv F g).toEquiv]
    refine ⟨fun hfin i hmem ↦ ?_, fun hnot ↦ ?_⟩
    · have hfi : Finite (LinearMap.ker (LinearMap.lsmul ℤ_[p]⟦X⟧ (F i) g)) :=
        @Finite.of_surjective _ _ hfin (fun x : ∀ j, _ ↦ x i) (Function.surjective_eval i)
      exact not_finite_ker_span_X_sub_C_pow ha (h𝔭n i).2
        (eq_span_X_sub_C_of_mem_of_height_one ha (h𝔭n i).1 hmem ▸ hfi)
    · have : ∀ i, Finite (LinearMap.ker (LinearMap.lsmul ℤ_[p]⟦X⟧ (F i) g)) :=
        fun i ↦ finite_ker_quotient_pow_of_notMem (h𝔭n i).1 (hnot i) (n i)
      exact Pi.finite
  have h2_iff : ¬ (TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M ≤ Ideal.span {g}) ↔
      ∀ i : ι, g ∉ (𝔭 i).asIdeal := by
    rw [hφ.charIdeal_eq]
    refine ⟨fun hnot i hmem ↦ hnot ?_, fun hnot hle ↦ ?_⟩
    · have hsupp_i : 𝔭 i ∈ Module.support ℤ_[p]⟦X⟧ (F i) := by
        rw [Module.mem_support_iff_of_finite, Ideal.annihilator_quotient]
        exact Ideal.pow_le_self (h𝔭n i).2
      have hdiv_mem : 𝔭 i ∈ (TauCeti.Iwasawa.charDivisor ℤ_[p]⟦X⟧ E).support :=
        (TauCeti.Iwasawa.mem_support_charDivisor hE_tors).mpr
          ⟨Module.support_subset_of_surjective (LinearMap.proj i) (LinearMap.proj_surjective i)
            hsupp_i, (h𝔭n i).1⟩
      have hchar_le : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ E ≤ (𝔭 i).asIdeal := by
        rw [TauCeti.Iwasawa.charIdeal_def, Finsupp.prod, ← Finset.prod_erase_mul _ _ hdiv_mem]
        exact Ideal.mul_le_right.trans (Ideal.pow_le_self (Finsupp.mem_support_iff.mp hdiv_mem))
      exact hchar_le.trans (eq_span_X_sub_C_of_mem_of_height_one ha (h𝔭n i).1 hmem).le
    · rw [TauCeti.Iwasawa.charIdeal_def, Finsupp.prod] at hle
      obtain ⟨𝔮, h𝔮_supp, h𝔮_le⟩ := exists_ideal_le_of_prod_le_prime _ _ hle
      have h𝔮_le' : 𝔮.asIdeal ≤ Ideal.span {g} := (isPrime_span_X_sub_C ha).le_of_pow_le h𝔮_le
      have h𝔮_suppE := ((TauCeti.Iwasawa.mem_support_charDivisor hE_tors).mp h𝔮_supp).1
      have h𝔮_ht := ((TauCeti.Iwasawa.mem_support_charDivisor hE_tors).mp h𝔮_supp).2
      have h𝔮_eq : 𝔮.asIdeal = Ideal.span {g} := by
        by_contra hne
        have hlt := Ideal.height_strict_mono_of_isPrime (lt_of_le_of_ne h𝔮_le' hne)
        rw [h𝔮_ht, height_span_X_sub_C ha] at hlt; exact lt_irrefl 1 hlt
      rw [Module.mem_support_iff_of_finite] at h𝔮_suppE
      have hprod_ann : ∏ i : ι, (𝔭 i).asIdeal ^ n i ≤ Module.annihilator ℤ_[p]⟦X⟧ E := by
        intro r hr; rw [Module.mem_annihilator]; intro e; ext i
        rw [Pi.smul_apply, Pi.zero_apply]
        obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective _ (e i)
        rw [← hs, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
        have hle_i : ∏ j : ι, (𝔭 j).asIdeal ^ n j ≤ (𝔭 i).asIdeal ^ n i := by
          rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]; exact Ideal.mul_le_right
        exact Ideal.mul_mem_right s _ (hle_i hr)
      obtain ⟨i, -, hi_le⟩ := exists_ideal_le_of_prod_le_prime Finset.univ
        (fun i ↦ (𝔭 i).asIdeal ^ n i) (hprod_ann.trans h𝔮_suppE)
      have hi_eq : (𝔭 i).asIdeal = 𝔮.asIdeal := by
        by_contra hne
        have hlt := Ideal.height_strict_mono_of_isPrime
          (lt_of_le_of_ne (𝔮.isPrime.le_of_pow_le hi_le) hne)
        rw [(h𝔭n i).1, h𝔮_ht] at hlt; exact lt_irrefl 1 hlt
      exact hnot i (hi_eq ▸ h𝔮_eq ▸ Ideal.mem_span_singleton_self g)
  have hchar_std : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M =
      Ideal.span {PowerSeries.C ((p : ℤ_[p]) ^ TauCeti.Iwasawa.muInvariant ℤ_[p] M) *
        (TauCeti.Iwasawa.charPoly ℤ_[p] M : ℤ_[p]⟦X⟧)} :=
    TauCeti.Iwasawa.charIdeal_eq_span_C_pow_mul_charPoly PadicInt.irreducible_p hM
  set f0 : ℤ_[p]⟦X⟧ :=
    PowerSeries.C ((p : ℤ_[p]) ^ TauCeti.Iwasawa.muInvariant ℤ_[p] M) *
      (TauCeti.Iwasawa.charPoly ℤ_[p] M : ℤ_[p]⟦X⟧)
  have h2_iff_3 : ¬ (TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M ≤ Ideal.span {g}) ↔
      ∀ f : ℤ_[p]⟦X⟧, TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M = Ideal.span {f} →
        evalPadicPowerSeries f a ≠ 0 := by
    refine ⟨fun hnot f hf heval ↦ hnot ?_, fun hall hle ↦ ?_⟩
    · rw [hf, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact (dvd_X_sub_C_iff_eval_eq_zero ha f).mpr heval
    · exact hall f0 hchar_std ((dvd_X_sub_C_iff_eval_eq_zero ha f0).mp
        (Ideal.mem_span_singleton.mp ((hchar_std ▸ hle) (Ideal.mem_span_singleton_self f0))))
  have h3_iff_4 : (∀ f : ℤ_[p]⟦X⟧, TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M = Ideal.span {f} →
        evalPadicPowerSeries f a ≠ 0) ↔
      ¬ ((Polynomial.X - Polynomial.C a : ℤ_[p][X]) ∣ TauCeti.Iwasawa.charPoly ℤ_[p] M) := by
    have hf0_eval : evalPadicPowerSeries f0 a =
        (p : ℤ_[p]) ^ TauCeti.Iwasawa.muInvariant ℤ_[p] M *
          (TauCeti.Iwasawa.charPoly ℤ_[p] M).eval a := by
      rw [evalPadicPowerSeries_mul ha, evalPadicPowerSeries_C, evalPadicPowerSeries_coe_poly]
    have hp_ne : (p : ℤ_[p]) ^ TauCeti.Iwasawa.muInvariant ℤ_[p] M ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
    refine ⟨fun hall hroot ↦ hall f0 hchar_std (by rw [hf0_eval, hroot, mul_zero]),
      fun hne f hf ↦ ?_⟩
    obtain ⟨u, rfl⟩ := Ideal.span_singleton_eq_span_singleton.mp (hchar_std.symm.trans hf)
    rw [evalPadicPowerSeries_mul ha, hf0_eval]
    exact mul_ne_zero (mul_ne_zero hp_ne hne)
      ((evalPadicAlgHom ha).toRingHom.isUnit_map u.isUnit).ne_zero
  tfae_have 1 ↔ 2 := h0_iff.trans h1_iff.symm
  tfae_have 2 ↔ 3 := h1_iff.trans h2_iff.symm
  tfae_have 3 ↔ 4 := h2_iff_3
  tfae_have 4 ↔ 5 := h3_iff_4
  tfae_finish

private lemma not_isOfFinOrder_of_principal_unit {u : ℤ_[p]ˣ}
    (hu : u ∈ TauCeti.unitsPrincipal p 1) (hu2 : p = 2 → u ∈ TauCeti.unitsPrincipal p 2)
    (hu1 : u ≠ 1) : ¬ IsOfFinOrder u := by
  by_cases hp2 : p = 2
  · exact TauCeti.not_isOfFinOrder_of_mem_unitsPrincipal (p := p) (f := 2)
      (by decide) (fun _ ↦ le_rfl) (hu2 hp2) hu1
  · exact TauCeti.not_isOfFinOrder_of_mem_unitsPrincipal (p := p) (f := 1)
      Nat.one_pos (fun h ↦ absurd h hp2) hu hu1

private lemma tateTwist_param_dvd {u : ℤ_[p]ˣ} (hu : u ∈ TauCeti.unitsPrincipal p 1) (i : ℤ) :
    (p : ℤ_[p]) ∣ (((u⁻¹ ^ (i - 1) : ℤ_[p]ˣ) : ℤ_[p]) - 1) := by
  simpa only [pow_one] using (TauCeti.mem_unitsPrincipal_iff (f := 1)).mp
    (Subgroup.zpow_mem _ (Subgroup.inv_mem _ hu) (i - 1))

private lemma tateTwist_param_injective {u : ℤ_[p]ˣ}
    (hu : u ∈ TauCeti.unitsPrincipal p 1) (hu2 : p = 2 → u ∈ TauCeti.unitsPrincipal p 2)
    (hu1 : u ≠ 1) :
    Function.Injective fun i : ℤ ↦ (((u⁻¹ ^ (i - 1) : ℤ_[p]ˣ) : ℤ_[p]) - 1) := by
  have hinf := not_isOfFinOrder_of_principal_unit hu hu2 hu1
  intro i j hij
  have heq : u⁻¹ ^ (i - 1) = u⁻¹ ^ (j - 1) := Units.ext (sub_left_inj.mp hij)
  have hpow : u ^ (j - i) = 1 := by
    have h1 : u ^ (i - 1) * u ^ (-(j - 1)) = 1 := by
      have h0 : (u⁻¹ ^ (i - 1))⁻¹ * (u⁻¹ ^ (j - 1)) = 1 := by rw [heq, inv_mul_cancel]
      simpa only [inv_zpow, inv_inv, zpow_neg] using h0
    rw [← zpow_add, show (i - 1) + -(j - 1) = i - j by ring] at h1
    simpa only [neg_sub] using (show u ^ (-(i - j)) = 1 by rw [zpow_neg, h1, inv_one])
  by_contra hne
  have hnat : u ^ (j - i).natAbs = 1 := by
    rcases Int.natAbs_eq (j - i) with hpos | hneg
    · have : (u ^ ((j - i).natAbs : ℤ)) = 1 := by rw [← hpos]; exact hpow
      exact_mod_cast this
    · have h1 : u ^ (-(j - i).natAbs : ℤ) = 1 := by rw [← hneg]; exact hpow
      rw [zpow_neg, inv_eq_one] at h1; exact_mod_cast h1
  exact hinf (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨(j - i).natAbs, Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne)), hnat⟩)

/-- **Finiteness of exceptional Tate-twist weights (integer version).** For a finitely
generated torsion $\Lambda$-module $M$ and a non-trivial principal unit $u \in 1 + p\mathbb{Z}_p$
($u \in 1 + 4\mathbb{Z}_2$ if $p = 2$, $u \neq 1$), the exceptional weights $i \in \mathbb{Z}$
form a finite set of cardinality at most $\lambda(M)$. -/
theorem finite_exceptional_tateTwist_weights {M : Type*}
    [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M]
    (hM : Module.IsTorsion ℤ_[p]⟦X⟧ M) {u : ℤ_[p]ˣ}
    (hu : u ∈ TauCeti.unitsPrincipal p 1) (hu2 : p = 2 → u ∈ TauCeti.unitsPrincipal p 2)
    (hu1 : u ≠ 1) :
    let S : Set ℤ :=
      {i : ℤ | ¬ Finite (M ⧸
        (PowerSeries.X - PowerSeries.C ((((u⁻¹ ^ (i - 1) : ℤ_[p]ˣ) : ℤ_[p]) - 1))) •
          (⊤ : Submodule ℤ_[p]⟦X⟧ M))}
    S.Finite ∧ S.ncard ≤ TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M := by
  classical
  intro S
  let φ : ℤ → ℤ_[p] := fun i ↦ (((u⁻¹ ^ (i - 1) : ℤ_[p]ˣ) : ℤ_[p]) - 1)
  have hinj : Function.Injective φ := tateTwist_param_injective hu hu2 hu1
  let P : ℤ_[p][X] := TauCeti.Iwasawa.charPoly ℤ_[p] M
  have hP_ne : P ≠ 0 := (TauCeti.Iwasawa.monic_charPoly (O := ℤ_[p]) (M := M)).ne_zero
  have himg : φ '' S ⊆ (P.roots.toFinset : Set ℤ_[p]) := by
    rintro _ ⟨i, hi, rfl⟩
    have hdvd : (Polynomial.X - Polynomial.C (φ i) : ℤ_[p][X]) ∣ P := by
      have htfae := tfae_finite_quotSMulTop_X_sub_C hM (tateTwist_param_dvd hu i)
      by_contra hndvd; exact hi ((htfae.out 1 5).mpr hndvd)
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
    exact Polynomial.dvd_iff_isRoot.mp hdvd
  have hfin : S.Finite := (P.roots.toFinset.finite_toSet.subset himg).of_finite_image hinj.injOn
  refine ⟨hfin, ?_⟩
  calc S.ncard
      = (φ '' S).ncard := (Set.ncard_image_of_injective S hinj).symm
    _ ≤ (P.roots.toFinset : Set ℤ_[p]).ncard :=
        Set.ncard_le_ncard himg P.roots.toFinset.finite_toSet
    _ = P.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ = TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M := TauCeti.Iwasawa.lambdaInvariant_def.symm

/-- **Finiteness of exceptional Tate-twist weights ($i \ge 2$ natural-number version).** -/
theorem finite_exceptional_tateTwist_weights_nat {M : Type*}
    [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M]
    (hM : Module.IsTorsion ℤ_[p]⟦X⟧ M) {u : ℤ_[p]ˣ}
    (hu : u ∈ TauCeti.unitsPrincipal p 1) (hu2 : p = 2 → u ∈ TauCeti.unitsPrincipal p 2)
    (hu1 : u ≠ 1) :
    let S : Set ℕ :=
      {i : ℕ | 2 ≤ i ∧ ¬ Finite (M ⧸
        (PowerSeries.X - PowerSeries.C ((((u⁻¹ ^ ((i : ℤ) - 1) : ℤ_[p]ˣ) : ℤ_[p]) - 1))) •
          (⊤ : Submodule ℤ_[p]⟦X⟧ M))}
    S.Finite ∧ S.ncard ≤ TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M := by
  intro S
  obtain ⟨hfinZ, hcardZ⟩ := finite_exceptional_tateTwist_weights hM hu hu2 hu1
  have hsub : (Nat.cast : ℕ → ℤ) '' S ⊆
      {i : ℤ | ¬ Finite (M ⧸
        (PowerSeries.X - PowerSeries.C ((((u⁻¹ ^ (i - 1) : ℤ_[p]ˣ) : ℤ_[p]) - 1))) •
          (⊤ : Submodule ℤ_[p]⟦X⟧ M))} := by rintro _ ⟨i, hi, rfl⟩; exact hi.2
  refine ⟨(hfinZ.subset hsub).of_finite_image Nat.cast_injective.injOn, ?_⟩
  calc S.ncard
      = ((Nat.cast : ℕ → ℤ) '' S).ncard := (Set.ncard_image_of_injective S Nat.cast_injective).symm
    _ ≤ _ := Set.ncard_le_ncard hsub hfinZ
    _ ≤ TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M := hcardZ

/-- **Zero-exception finiteness when $\mathrm{char}_\Lambda(M) = \Lambda$.** -/
theorem forall_finite_of_charIdeal_eq_top {M : Type*}
    [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M]
    (hM : Module.IsTorsion ℤ_[p]⟦X⟧ M)
    (htop : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M = ⊤)
    {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a) :
    Finite (M ⧸ (PowerSeries.X - PowerSeries.C a : ℤ_[p]⟦X⟧) • (⊤ : Submodule ℤ_[p]⟦X⟧ M)) ∧
      Finite (LinearMap.ker (LinearMap.lsmul ℤ_[p]⟦X⟧ M (PowerSeries.X - PowerSeries.C a))) := by
  have hne : ¬ (TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M ≤
      Ideal.span {(PowerSeries.X - PowerSeries.C a : ℤ_[p]⟦X⟧)}) := by
    rw [htop, top_le_iff]; exact (isPrime_span_X_sub_C ha).ne_top
  have htfae := tfae_finite_quotSMulTop_X_sub_C hM ha
  exact ⟨(htfae.out 1 3).mpr hne, (htfae.out 2 3).mpr hne⟩

section Isotypic

variable {Δ M : Type*} [Group Δ] [Fintype Δ] [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M]
  [DistribMulAction Δ M] [SMulCommClass Δ ℤ_[p]⟦X⟧ M]

/-- **Isotypic five-way TFAE finiteness criterion.** -/
theorem tfae_finite_isotypic_X_sub_C [Module.Finite ℤ_[p]⟦X⟧ M]
    (hM : Module.IsTorsion ℤ_[p]⟦X⟧ M) (hcard : IsUnit (Nat.card Δ : ℤ_[p]))
    (χ : Δ →* ℤ_[p]ˣ) {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a) :
    let N := PaperLib.Iwasawa.TateDescent.isotypicSubmodule hcard χ M
    List.TFAE [
      Finite (N ⧸ (PowerSeries.X - PowerSeries.C a : ℤ_[p]⟦X⟧) • (⊤ : Submodule ℤ_[p]⟦X⟧ N)),
      Finite (LinearMap.ker (LinearMap.lsmul ℤ_[p]⟦X⟧ N (PowerSeries.X - PowerSeries.C a))),
      ¬ (TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ N ≤
          Ideal.span {(PowerSeries.X - PowerSeries.C a : ℤ_[p]⟦X⟧)}),
      ∀ f : ℤ_[p]⟦X⟧, TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ N = Ideal.span {f} →
        evalPadicPowerSeries f a ≠ 0,
      ¬ ((Polynomial.X - Polynomial.C a : ℤ_[p][X]) ∣ TauCeti.Iwasawa.charPoly ℤ_[p] N)
    ] := by
  intro N
  have hN_tors : Module.IsTorsion ℤ_[p]⟦X⟧ N := fun x ↦ by
    obtain ⟨r, hr⟩ := @hM x.1; exact ⟨r, Subtype.ext hr⟩
  exact tfae_finite_quotSMulTop_X_sub_C hN_tors ha

end Isotypic

end TFAE

/-! ### 3. Norm-Compatible $p$-Adic Unit Towers and Finite-Index Unit Surjectivity -/

section UnitTowers

variable (p : ℕ) [hp : Fact p.Prime]

/-- Functorial lift of $\varphi : L^\times \to K^\times$ to a $\mathbb{Z}_p$-linear map on
`TauCeti.padicCompletionUnits`. -/
noncomputable def padicCompletionUnitsMapLinear {L K : Type*} [CommMonoid L] [CommMonoid K]
    (φ : Lˣ →* Kˣ) :
    Additive ↑(TauCeti.padicCompletionUnits p L) →ₗ[ℤ_[p]]
      Additive ↑(TauCeti.padicCompletionUnits p K) := by
  let f : ∀ m : ℕ,
      (Lˣ ⧸ (powMonoidHom (p ^ m) : Lˣ →* Lˣ).range) →*
        (Kˣ ⧸ (powMonoidHom (p ^ m) : Kˣ →* Kˣ).range) := fun m ↦
    QuotientGroup.map _ _ φ fun x hx ↦ by
      obtain ⟨y, rfl⟩ := hx; exact ⟨φ y, by simp [powMonoidHom_apply]⟩
  have hf : ∀ m x,
      TauCeti.padicCompletionTransition p K m (f (m + 1) x) =
        f m (TauCeti.padicCompletionTransition p L m x) := fun m x ↦ by
    induction x using QuotientGroup.induction_on with
    | H u =>
      simp only [f, TauCeti.padicCompletionTransition_mk]
      exact TauCeti.padicCompletionTransition_mk p K m (φ u)
  let g := TauCeti.padicCompletionUnitsLift p L K f hf
  refine
    { toFun := fun x ↦ Additive.ofMul (g x.toMul)
      map_add' := fun x y ↦ by
        change Additive.ofMul (g (x.toMul * y.toMul)) = Additive.ofMul (g x.toMul * g y.toMul)
        rw [map_mul]
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply]
        apply Additive.toMul.injective; apply Subtype.ext; ext m
        rw [TauCeti.padicCompletionUnits_smul_apply]
        change (g (c • x).toMul).1 m = (g x.toMul).1 m ^ c.appr m
        simp only [g, TauCeti.padicCompletionUnitsLift_apply,
          TauCeti.padicCompletionUnits_smul_apply, map_pow] }

/-- Coordinate formula for `padicCompletionUnitsMapLinear` on elements from $L^\times$. -/
@[simp] theorem padicCompletionUnitsMapLinear_of {L K : Type*} [CommMonoid L] [CommMonoid K]
    (φ : Lˣ →* Kˣ) (u : Lˣ) (m : ℕ) :
    (padicCompletionUnitsMapLinear p φ
      (Additive.ofMul (TauCeti.padicCompletionUnitsOf p L u))).toMul.1 m =
        QuotientGroup.mk' _ (φ u) := by
  change (TauCeti.padicCompletionUnitsLift p L K _ _ (TauCeti.padicCompletionUnitsOf p L u)).1 m =
    QuotientGroup.mk' _ (φ u)
  rw [TauCeti.padicCompletionUnitsLift_apply, TauCeti.padicCompletionUnitsOf_apply]; rfl

/-- A **norm-compatible $p$-adic unit tower** consists of commutative rings $R_n$ with
$\mathbb{Z}_p$-linear norm transition maps on `TauCeti.padicCompletionUnits p (R n)`. -/
structure NormCompatibleUnitTower where
  /-- The commutative ring at level $n$ of the tower. -/
  ring : ℕ → Type*
  /-- Commutative ring structure at level $n$. -/
  [commRing : ∀ n, CommRing (ring n)]
  /-- The $\mathbb{Z}_p$-linear norm transition map from level $n + 1$ to level $n$. -/
  normMap : ∀ n : ℕ,
    Additive ↑(TauCeti.padicCompletionUnits p (ring (n + 1))) →ₗ[ℤ_[p]]
      Additive ↑(TauCeti.padicCompletionUnits p (ring n))

attribute [instance] NormCompatibleUnitTower.commRing

/-- Construct a `NormCompatibleUnitTower` from multiplicative norm homomorphisms
$N_n : R_{n+1}^\times \to R_n^\times$. -/
noncomputable def NormCompatibleUnitTower.ofUnitNorm (R : ℕ → Type*) [∀ n, CommRing (R n)]
    (N : ∀ n : ℕ, (R (n + 1))ˣ →* (R n)ˣ) : NormCompatibleUnitTower p where
  ring := R
  normMap n := padicCompletionUnitsMapLinear p (N n)

end UnitTowers

section IwasawaUnits

variable {p : ℕ} [Fact p.Prime]

/-- The **Iwasawa module of norm-compatible $p$-adic units** as the canonical inverse-limit
$\mathbb{Z}_p$-submodule. -/
def iwasawaUnits (T : NormCompatibleUnitTower p) :
    Submodule ℤ_[p] (∀ n : ℕ, Additive ↑(TauCeti.padicCompletionUnits p (T.ring n))) where
  carrier := {u | ∀ n : ℕ, T.normMap n (u (n + 1)) = u n}
  add_mem' hu hv n := by simp only [Pi.add_apply, map_add, hu n, hv n]
  zero_mem' n := by simp only [Pi.zero_apply, map_zero]
  smul_mem' c u hu n := by simp only [Pi.smul_apply, map_smul, hu n]

/-- Membership criterion for `iwasawaUnits`. -/
theorem mem_iwasawaUnits_iff (T : NormCompatibleUnitTower p)
    (u : ∀ n : ℕ, Additive ↑(TauCeti.padicCompletionUnits p (T.ring n))) :
    u ∈ iwasawaUnits T ↔ ∀ n : ℕ, T.normMap n (u (n + 1)) = u n := Iff.rfl

/-- Canonical $\mathbb{Z}_p$-linear projection from `iwasawaUnits T` to level $n$. -/
noncomputable def iwasawaUnitsProj (T : NormCompatibleUnitTower p) (n : ℕ) :
    iwasawaUnits T →ₗ[ℤ_[p]] Additive ↑(TauCeti.padicCompletionUnits p (T.ring n)) :=
  (LinearMap.proj n).comp (iwasawaUnits T).subtype

/-- Definitional formula for `iwasawaUnitsProj`. -/
theorem iwasawaUnitsProj_def (T : NormCompatibleUnitTower p) (n : ℕ) :
    iwasawaUnitsProj T n = (LinearMap.proj n).comp (iwasawaUnits T).subtype := by
  rw [iwasawaUnitsProj]

/-- Coordinate evaluation formula for `iwasawaUnitsProj`. -/
theorem iwasawaUnitsProj_apply (T : NormCompatibleUnitTower p) (n : ℕ)
    (u : iwasawaUnits T) : iwasawaUnitsProj T n u = u.1 n := by
  rw [iwasawaUnitsProj_def]; rfl

/-- Norm compatibility of `iwasawaUnitsProj`. -/
@[simp] theorem normMap_iwasawaUnitsProj (T : NormCompatibleUnitTower p) (n : ℕ)
    (u : iwasawaUnits T) :
    T.normMap n (iwasawaUnitsProj T (n + 1) u) = iwasawaUnitsProj T n u := u.2 n

end IwasawaUnits

section ModPowSurjectivity

/-- **Bézout surjectivity onto $k$-th power quotients.** In any commutative group $G$, a
subgroup $H \le G$ whose index $[G : H]$ is coprime to $k$ surjects onto $G / G^k$. -/
theorem surjective_modPowQuot_of_coprime_index {G : Type*} [CommGroup G]
    (H : Subgroup G) {k : ℕ} (hcop : Nat.Coprime H.index k) :
    Function.Surjective
      ((QuotientGroup.mk' (powMonoidHom k : G →* G).range).comp H.subtype) := fun q ↦ by
  induction q using QuotientGroup.induction_on with
  | H g =>
    by_cases hk1 : k = 1
    · subst hk1; refine ⟨1, ?_⟩; simp only [map_one]; symm; rw [QuotientGroup.eq_one_iff]
      exact ⟨g, by simp [powMonoidHom_apply]⟩
    · have : H.FiniteIndex := ⟨fun h0 ↦ by rw [h0, Nat.coprime_zero_left] at hcop; exact hk1 hcop⟩
      have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
      have hpowH : g ^ H.index ∈ H := by
        let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
        have h1 : (QuotientGroup.mk g : G ⧸ H) ^ Fintype.card (G ⧸ H) = 1 := pow_card_eq_one
        rwa [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card H, ← QuotientGroup.mk_pow,
          QuotientGroup.eq_one_iff] at h1
      have hbez : (H.index : ℤ) * Nat.gcdA H.index k + (k : ℤ) * Nat.gcdB H.index k = 1 := by
        have h := Nat.gcd_eq_gcd_ab H.index k
        rw [hcop.gcd_eq_one, Nat.cast_one] at h; exact h.symm
      refine ⟨⟨(g ^ H.index) ^ Nat.gcdA H.index k,
        Subgroup.zpow_mem H hpowH (Nat.gcdA H.index k)⟩, ?_⟩
      simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, QuotientGroup.mk'_apply]
      rw [QuotientGroup.eq]
      refine ⟨g ^ Nat.gcdB H.index k, ?_⟩
      simp only [powMonoidHom_apply]
      calc (g ^ Nat.gcdB H.index k) ^ k
          = g ^ ((k : ℤ) * Nat.gcdB H.index k) := by rw [← zpow_natCast, ← zpow_mul, mul_comm]
        _ = g ^ (1 - (H.index : ℤ) * Nat.gcdA H.index k) := by congr 1; linarith
        _ = g * (g ^ ((H.index : ℤ) * Nat.gcdA H.index k))⁻¹ := by rw [zpow_sub, zpow_one]
        _ = ((g ^ H.index) ^ Nat.gcdA H.index k)⁻¹ * g := by rw [mul_comm, zpow_mul, zpow_natCast]

/-- **Unit subgroup surjectivity modulo $p^m$ when $p \nmid h(K)$ and $[E_K : C] = h(K)$.** -/
theorem surjective_modPowQuot_units_of_index_eq_classNumber (p : ℕ) [hp : Fact p.Prime]
    {K : Type*} [Field K] [NumberField K] (C : Subgroup (𝓞 K)ˣ)
    (hidx : C.index = NumberField.classNumber K) (hndvd : ¬ p ∣ NumberField.classNumber K)
    (m : ℕ) :
    Function.Surjective
      ((QuotientGroup.mk' (powMonoidHom (p ^ m) : (𝓞 K)ˣ →* (𝓞 K)ˣ).range).comp C.subtype) := by
  have hcop : Nat.Coprime C.index (p ^ m) := by
    rw [hidx]; exact ((hp.out.coprime_iff_not_dvd.mpr hndvd).symm).pow_right m
  exact surjective_modPowQuot_of_coprime_index C hcop

/-- **Levelwise surjectivity inside `TauCeti.padicCompletionUnits`.** -/
theorem surjective_padicCompletionUnits_proj_of_index_eq_classNumber (p : ℕ) [Fact p.Prime]
    {K : Type*} [Field K] [NumberField K] (C : Subgroup (𝓞 K)ˣ)
    (hidx : C.index = NumberField.classNumber K) (hndvd : ¬ p ∣ NumberField.classNumber K)
    (m : ℕ) :
    Function.Surjective fun u : C ↦
      (TauCeti.padicCompletionUnitsOf p (𝓞 K) u.1).1 m := fun q ↦ by
  obtain ⟨u, hu⟩ := surjective_modPowQuot_units_of_index_eq_classNumber p C hidx hndvd m q
  refine ⟨u, ?_⟩; dsimp only; rw [TauCeti.padicCompletionUnitsOf_apply]; exact hu

end ModPowSurjectivity

/-! ### 4. Instantiated Non-Vacuity Witnesses -/

section Witnesses

variable (p : ℕ) [hp : Fact p.Prime]

private lemma isTorsion_quotient_span_singleton {f : ℤ_[p]⟦X⟧} (hf : f ≠ 0) :
    Module.IsTorsion ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {f}) := fun x ↦ by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨⟨f, mem_nonZeroDivisors_of_ne_zero hf⟩, ?_⟩
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr
    (Ideal.mul_mem_right r _ (Ideal.mem_span_singleton_self f))

private lemma charPoly_quotient_X_sub_p :
    TauCeti.Iwasawa.charPoly ℤ_[p]
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(PowerSeries.X - PowerSeries.C (p : ℤ_[p]) : ℤ_[p]⟦X⟧)}) =
      Polynomial.X - Polynomial.C (p : ℤ_[p]) := by
  have h1 := TauCeti.Iwasawa.charPoly_quotient_span_pow
    (O := ℤ_[p]) (F := Polynomial.X - Polynomial.C (p : ℤ_[p]))
    (isDistinguishedAt_X_sub_C (dvd_refl (p : ℤ_[p])))
    (irreducible_poly_X_sub_C (dvd_refl (p : ℤ_[p]))) 1
  have hcoe : (((Polynomial.X - Polynomial.C (p : ℤ_[p]) : ℤ_[p][X]) ^ 1 : ℤ_[p][X]) :
      ℤ_[p]⟦X⟧) = PowerSeries.X - PowerSeries.C (p : ℤ_[p]) := by
    rw [pow_one, Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C]
  rwa [hcoe, pow_one] at h1

/-- **Positive TFAE witness at $a = 0$ on $\Lambda / (X - p)$.** The coinvariants are finite
of exact cardinality $p$, the characteristic generator evaluates to $-p \neq 0$, and
$X \nmid (X - p)$. -/
private theorem witness_X_sub_p_at_zero :
    let M := ℤ_[p]⟦X⟧ ⧸ Ideal.span {(PowerSeries.X - PowerSeries.C (p : ℤ_[p]) : ℤ_[p]⟦X⟧)}
    Finite (M ⧸ (PowerSeries.X - PowerSeries.C (0 : ℤ_[p]) : ℤ_[p]⟦X⟧) •
      (⊤ : Submodule ℤ_[p]⟦X⟧ M)) ∧
    Nat.card (M ⧸ (PowerSeries.X - PowerSeries.C (0 : ℤ_[p]) : ℤ_[p]⟦X⟧) •
      (⊤ : Submodule ℤ_[p]⟦X⟧ M)) = p ∧
    evalPadicPowerSeries (PowerSeries.X - PowerSeries.C (p : ℤ_[p])) 0 ≠ 0 ∧
    ¬ ((Polynomial.X - Polynomial.C (0 : ℤ_[p]) : ℤ_[p][X]) ∣
        TauCeti.Iwasawa.charPoly ℤ_[p] M) := by
  intro M
  have hM_tors : Module.IsTorsion ℤ_[p]⟦X⟧ M :=
    isTorsion_quotient_span_singleton p (X_sub_C_ne_zero (p : ℤ_[p]))
  have heval : evalPadicPowerSeries (PowerSeries.X - PowerSeries.C (p : ℤ_[p])) 0 ≠ 0 := by
    rw [evalPadicPowerSeries_sub _ _ (dvd_zero (p : ℤ_[p])),
      evalPadicPowerSeries_X, evalPadicPowerSeries_C, zero_sub, neg_ne_zero]
    exact Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hndvd : ¬ ((Polynomial.X - Polynomial.C (0 : ℤ_[p]) : ℤ_[p][X]) ∣
      TauCeti.Iwasawa.charPoly ℤ_[p] M) := by
    rw [charPoly_quotient_X_sub_p, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub, neg_eq_zero]
    exact Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hfin : Finite (M ⧸ (PowerSeries.X - PowerSeries.C (0 : ℤ_[p]) : ℤ_[p]⟦X⟧) •
      (⊤ : Submodule ℤ_[p]⟦X⟧ M)) :=
    ((tfae_finite_quotSMulTop_X_sub_C hM_tors (dvd_zero (p : ℤ_[p]))).out 1 5).mpr hndvd
  have hcard : Nat.card (M ⧸ (PowerSeries.X - PowerSeries.C (0 : ℤ_[p]) : ℤ_[p]⟦X⟧) •
      (⊤ : Submodule ℤ_[p]⟦X⟧ M)) = p := by
    let e := quotSpanXSubCEquivPadicInt (dvd_refl (p : ℤ_[p]))
    let φ : M →+ ZMod p := (PadicInt.toZMod (p := p)).toAddMonoidHom.comp e.toAddMonoidHom
    have hker : AddMonoidHom.ker φ =
        ((PowerSeries.X - PowerSeries.C (0 : ℤ_[p]) : ℤ_[p]⟦X⟧) •
          (⊤ : Submodule ℤ_[p]⟦X⟧ M)).toAddSubgroup := by
      ext x; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup,
        Submodule.mem_smul_pointwise_iff_exists]; simp only [Submodule.mem_top, true_and]
      have hφr : φ (Ideal.Quotient.mk _ r) =
          PadicInt.toZMod (evalPadicPowerSeries r (p : ℤ_[p])) := by
        change PadicInt.toZMod (e (Ideal.Quotient.mk _ r)) = _
        rw [quotSpanXSubCEquivPadicInt_mk]
      rw [hφr, PadicInt.toZMod_eq_zero_iff_dvd]
      refine ⟨fun ⟨c, hc⟩ ↦ ⟨Ideal.Quotient.mk _ (PowerSeries.C c), ?_⟩, fun ⟨y, hy⟩ ↦ ?_⟩
      · rw [map_zero, sub_zero]; apply e.injective
        change evalPadicPowerSeries (PowerSeries.X * PowerSeries.C c) (p : ℤ_[p]) =
          evalPadicPowerSeries r (p : ℤ_[p])
        rw [evalPadicPowerSeries_mul (dvd_refl (p : ℤ_[p])),
          evalPadicPowerSeries_X, evalPadicPowerSeries_C, hc]
      · obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
        have h1 := congrArg e hy; rw [map_zero, sub_zero] at h1
        change evalPadicPowerSeries (PowerSeries.X * s) (p : ℤ_[p]) =
          evalPadicPowerSeries r (p : ℤ_[p]) at h1
        rw [evalPadicPowerSeries_mul (dvd_refl (p : ℤ_[p])), evalPadicPowerSeries_X] at h1
        exact ⟨evalPadicPowerSeries s (p : ℤ_[p]), h1.symm⟩
    have hsurj : Function.Surjective φ := fun z ↦
      ⟨e.symm (z.val : ℤ_[p]), by change PadicInt.toZMod (e (e.symm _)) = z; simp⟩
    let eqv : (M ⧸ (PowerSeries.X - PowerSeries.C (0 : ℤ_[p]) : ℤ_[p]⟦X⟧) •
        (⊤ : Submodule ℤ_[p]⟦X⟧ M)) ≃+ ZMod p :=
      (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)
    rw [Nat.card_congr eqv.toEquiv, Nat.card_zmod p]
  exact ⟨hfin, hcard, heval, hndvd⟩

/-- **Negative TFAE witness at $a = p$ on $\Lambda / (X - p)$.** Both coinvariants and
invariants are infinite, the characteristic generator vanishes at $p$, and
$(X - p) \mid \mathrm{charPoly}_{\mathbb{Z}_p}(\Lambda / (X - p))$. -/
private theorem witness_X_sub_p_at_p :
    let M := ℤ_[p]⟦X⟧ ⧸ Ideal.span {(PowerSeries.X - PowerSeries.C (p : ℤ_[p]) : ℤ_[p]⟦X⟧)}
    Infinite (M ⧸ (PowerSeries.X - PowerSeries.C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) •
      (⊤ : Submodule ℤ_[p]⟦X⟧ M)) ∧
    Infinite (LinearMap.ker (LinearMap.lsmul ℤ_[p]⟦X⟧ M
      (PowerSeries.X - PowerSeries.C (p : ℤ_[p])))) ∧
    evalPadicPowerSeries (PowerSeries.X - PowerSeries.C (p : ℤ_[p])) p = 0 ∧
    (Polynomial.X - Polynomial.C (p : ℤ_[p]) : ℤ_[p][X]) ∣
      TauCeti.Iwasawa.charPoly ℤ_[p] M := by
  intro M
  have hM_tors := isTorsion_quotient_span_singleton p (X_sub_C_ne_zero (p : ℤ_[p]))
  have heval : evalPadicPowerSeries (PowerSeries.X - PowerSeries.C (p : ℤ_[p])) p = 0 := by
    rw [evalPadicPowerSeries_sub _ _ (dvd_refl (p : ℤ_[p])),
      evalPadicPowerSeries_X, evalPadicPowerSeries_C, sub_self]
  have hdvd : (Polynomial.X - Polynomial.C (p : ℤ_[p]) : ℤ_[p][X]) ∣
      TauCeti.Iwasawa.charPoly ℤ_[p] M := by rw [charPoly_quotient_X_sub_p]
  have htfae := tfae_finite_quotSMulTop_X_sub_C hM_tors (dvd_refl (p : ℤ_[p]))
  have h15 : Finite (M ⧸ (PowerSeries.X - PowerSeries.C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) •
      (⊤ : Submodule ℤ_[p]⟦X⟧ M)) ↔ ¬ ((Polynomial.X - Polynomial.C (p : ℤ_[p]) : ℤ_[p][X]) ∣
        TauCeti.Iwasawa.charPoly ℤ_[p] M) := htfae.out 1 5
  have h25 : Finite (LinearMap.ker (LinearMap.lsmul ℤ_[p]⟦X⟧ M
      (PowerSeries.X - PowerSeries.C (p : ℤ_[p])))) ↔
      ¬ ((Polynomial.X - Polynomial.C (p : ℤ_[p]) : ℤ_[p][X]) ∣
        TauCeti.Iwasawa.charPoly ℤ_[p] M) := htfae.out 2 5
  exact ⟨not_finite_iff_infinite.mp fun h ↦ h15.mp h hdvd,
    not_finite_iff_infinite.mp fun h ↦ h25.mp h hdvd, heval, hdvd⟩

/-- **Vertical witness $\Lambda / (p)$ ($\mu = 1, \lambda = 0$).** Both $(X - a)$-coinvariants
and invariants are finite for every $a \in p \mathbb{Z}_p$ with zero exceptions. -/
private theorem witness_vertical_mu_one :
    let M := ℤ_[p]⟦X⟧ ⧸ Ideal.span {(PowerSeries.C (p : ℤ_[p]) : ℤ_[p]⟦X⟧)}
    TauCeti.Iwasawa.muInvariant ℤ_[p] M = 1 ∧
    TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M = 0 ∧
    ∀ a : ℤ_[p], (p : ℤ_[p]) ∣ a →
      Finite (M ⧸ (PowerSeries.X - PowerSeries.C a : ℤ_[p]⟦X⟧) •
        (⊤ : Submodule ℤ_[p]⟦X⟧ M)) ∧
      Finite (LinearMap.ker (LinearMap.lsmul ℤ_[p]⟦X⟧ M (PowerSeries.X - PowerSeries.C a))) := by
  intro M
  have hpow : (p : ℤ_[p]) ^ 1 = (p : ℤ_[p]) := pow_one _
  have hmu : TauCeti.Iwasawa.muInvariant ℤ_[p] M = 1 := by
    have h := TauCeti.Iwasawa.muInvariant_quotient_span_C_pow (O := ℤ_[p])
      PadicInt.irreducible_p 1; rwa [hpow] at h
  have hlam : TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M = 0 := by
    have h := TauCeti.Iwasawa.lambdaInvariant_quotient_span_C_pow (O := ℤ_[p])
      PadicInt.irreducible_p 1; rwa [hpow] at h
  have hcp : TauCeti.Iwasawa.charPoly ℤ_[p] M = 1 := by
    have h := TauCeti.Iwasawa.charPoly_quotient_span_C_pow (O := ℤ_[p])
      PadicInt.irreducible_p 1; rwa [hpow] at h
  have hM_tors : Module.IsTorsion ℤ_[p]⟦X⟧ M :=
    isTorsion_quotient_span_singleton p fun h0 ↦ by
      have h1 := congrArg PowerSeries.constantCoeff h0
      simp only [PowerSeries.constantCoeff_C, map_zero] at h1
      exact Nat.cast_ne_zero.mpr hp.out.ne_zero h1
  refine ⟨hmu, hlam, fun a ha ↦ ?_⟩
  have hndvd : ¬ ((Polynomial.X - Polynomial.C a : ℤ_[p][X]) ∣
      TauCeti.Iwasawa.charPoly ℤ_[p] M) := by
    rw [hcp, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_one]; exact one_ne_zero
  have htfae := tfae_finite_quotSMulTop_X_sub_C hM_tors ha
  exact ⟨(htfae.out 1 5).mpr hndvd, (htfae.out 2 5).mpr hndvd⟩

/-- For $p = 3$, the third cyclotomic field $\mathbb{Q}(\zeta_3)$ has class number $1$. -/
theorem classNumber_cyclotomicField_three :
    NumberField.classNumber (CyclotomicField 3 ℚ) = 1 := by
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  exact NumberField.classNumber_eq_one_iff.mpr
    (IsCyclotomicExtension.Rat.three_pid (K := CyclotomicField 3 ℚ))

/-- **Concrete cyclotomic unit surjectivity witness for $p = 3$.** -/
theorem surjective_modPowQuot_cyclotomicField_three (C : Subgroup (𝓞 (CyclotomicField 3 ℚ))ˣ)
    (hidx : C.index = NumberField.classNumber (CyclotomicField 3 ℚ)) (m : ℕ) :
    Function.Surjective ((QuotientGroup.mk' (powMonoidHom (3 ^ m) :
      (𝓞 (CyclotomicField 3 ℚ))ˣ →* (𝓞 (CyclotomicField 3 ℚ))ˣ).range).comp C.subtype) :=
  surjective_modPowQuot_units_of_index_eq_classNumber 3 C hidx
    (by rw [classNumber_cyclotomicField_three]; decide) m

/-- A constant norm-compatible unit tower on any commutative ring $R$. -/
noncomputable def constantUnitTower (R : Type*) [CommRing R] : NormCompatibleUnitTower p :=
  NormCompatibleUnitTower.ofUnitNorm p (fun _ ↦ R) (fun _ ↦ MonoidHom.id Rˣ)

/-- Any unit $u \in R^\times$ induces a constant element of
`iwasawaUnits (constantUnitTower p R)`. -/
noncomputable def constantIwasawaUnit (R : Type*) [CommRing R] (u : Rˣ) :
    iwasawaUnits (constantUnitTower p R) :=
  ⟨fun _ ↦ Additive.ofMul (TauCeti.padicCompletionUnitsOf p R u), fun _ ↦ by
    apply Additive.toMul.injective; apply Subtype.ext; ext m
    change (padicCompletionUnitsMapLinear p (MonoidHom.id Rˣ)
      (Additive.ofMul (TauCeti.padicCompletionUnitsOf p R u))).toMul.1 m =
      (TauCeti.padicCompletionUnitsOf p R u).1 m
    rw [padicCompletionUnitsMapLinear_of, TauCeti.padicCompletionUnitsOf_apply]; rfl⟩

end Witnesses

end PaperLib.Iwasawa.CyclotomicDescent
