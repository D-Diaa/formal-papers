module

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Completion
public import TauCeti.NumberTheory.NumberField.NarrowClassGroup.CoprimeRepresentative

import Mathlib.Analysis.Complex.Exponential

/-!
# Hilbert Modular Congruence Subgroups, Cusp Forms, and Newforms

Foundational arithmetic and complex-analytic definitions for Hilbert modular cusp forms and
newforms over a totally real number field $F$:

1. **Local congruence subgroups $K_v(\mathfrak{n})$** (`HilbertModular.localCongruenceSubgroup`):
   for a non-archimedean place $v$ of $F$ and an integral ideal
   $\mathfrak{n} \subseteq \mathcal{O}_F$, the subgroup of $\mathrm{GL}_2(F_v)$ consisting of
   matrices $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ with $a, d \in \mathcal{O}_v$,
   $b \in \mathfrak{D}_v^{-1}$, $c \in \mathfrak{n}_v \mathfrak{D}_v$, and
   $ad - bc \in \mathcal{O}_v^\times$, together with the coprimality property
   $a \mathcal{O}_v + \mathfrak{n}_v = \mathcal{O}_v$.
2. **Narrow class representatives and global congruence subgroups $\Gamma_\mu(\mathfrak{n})$**
   (`HilbertModular.NarrowClassReps`, `HilbertModular.exists_narrowClassReps`,
   `HilbertModular.congruenceSubgroup`): integral ideal representatives $\mathfrak{t}_\mu$ coprime
   to $\mathfrak{n}$ with $\mathfrak{t}_1 = \mathcal{O}_F$, canonical local generators
   $t_{\mu, v} \in F_v^\times$ with $t_{\mu, v} = 1$ at $v \mid \mathfrak{n}$, the global
   congruence subgroups $\Gamma_\mu(\mathfrak{n}) \le \mathrm{GL}_2(F)$, and their local-global
   characterization.
3. **Hilbert weights, slash operator, cusp forms, newforms, and coefficient fields**
   (`HilbertModular.HilbertWeight`, `HilbertModular.maxWeight`, `HilbertModular.IsParallelParity`,
   `HilbertModular.hilbertSlash`, `HilbertModular.hilbertSlash_mul`,
   `HilbertModular.localCyclotomicUnit`, `HilbertModular.HilbertCuspForm`,
   `HilbertModular.HilbertNewform`, `HilbertModular.normFourierCoeff`,
   `HilbertModular.hilbertCoeffField`, `HilbertModular.hilbertCuspCoeffField`):
   multi-index weights $k : \Sigma_\infty(F) \to \mathbb{Z}$,
   the slash operator $f \mathbin{\|_k} \alpha$ on $\mathbb{H}^{\Sigma_\infty(F)}$, cocycle
   compatibility, local cyclotomic character units $\alpha_{\tau, v} \in \mathcal{O}_v^\times$,
   holomorphic Hilbert cusp forms with convergent Fourier expansions, a bundled interface for
   normalized cuspidal Hilbert newforms packaging their adelic/local Whittaker newform Euler
   products and Shimura Galois equivariance as explicit structure fields, Shimura's normalized
   Fourier coefficients $c_\mu(\xi; f)$, and the coefficient subfields
   $\mathbb{Q}(\mathbf{f}), \mathbb{Q}(\mathbf{f}, \mu, \sigma) \subseteq \mathbb{C}$.

## Main declarations

- `HilbertModular.localIdeal`, `HilbertModular.localFracIdeal`,
  `HilbertModular.localDifferentIdeal`, `HilbertModular.localCongruenceSubgroup`,
  `HilbertModular.mem_localCongruenceSubgroup_iff`,
  `HilbertModular.sup_span_apply_zero_zero_localIdeal_eq_top`
- `HilbertModular.NarrowClassReps`, `HilbertModular.NarrowClassReps.fracIdeal`,
  `HilbertModular.NarrowClassReps.fracIdeal_ne_zero`, `HilbertModular.exists_narrowClassReps`,
  `HilbertModular.totallyPositiveUnitSubgroup`, `HilbertModular.congruenceSubgroup`,
  `HilbertModular.mem_congruenceSubgroup_iff`,
  `HilbertModular.isTotallyPositive_det_of_mem_congruenceSubgroup`,
  `HilbertModular.diagonalGL`, `HilbertModular.embedGL2Completion`,
  `HilbertModular.mem_congruenceSubgroup_iff_local`
- `HilbertModular.basePrimeSpectrum`, `HilbertModular.residuePrime`,
  `HilbertModular.padicIntToCompletionIntegers`, `HilbertModular.localCyclotomicUnit`
- `HilbertModular.HilbertWeight`, `HilbertModular.maxWeight`, `HilbertModular.IsParallelParity`,
  `HilbertModular.realEmbedding`, `HilbertModular.embedGL2`, `HilbertModular.hilbertSlash`,
  `HilbertModular.hilbertSlash_mul`, `HilbertModular.hilbertTrace`,
  `HilbertModular.hilbertAdditiveChar`, `HilbertModular.HilbertCuspForm`,
  `HilbertModular.HilbertCuspForm.zero`, `HilbertModular.normFourierCoeff`,
  `HilbertModular.normFourierCoeff_of_not_isTotallyPositive`,
  `HilbertModular.normFourierCoeff_one_one`, `HilbertModular.HilbertNewform`,
  `HilbertModular.hilbertCoeffField`, `HilbertModular.cuspFourierCoeff`,
  `HilbertModular.hilbertCuspCoeffField`
-/

@[expose] public noncomputable section

open scoped UpperHalfPlane MatrixGroups NumberField nonZeroDivisors Valued
open IsDedekindDomain NumberField ValuativeRel

namespace HilbertModular

/-! ### 1. Local Congruence Subgroups $K_v(\mathfrak{n})$ -/

section LocalCongruence

variable (F : Type*) [Field F] [NumberField F]

/-- Extension of an integral ideal $I \subseteq \mathcal{O}_F$ to the completed ring of integers
$\mathcal{O}_v$. -/
def localIdeal (v : HeightOneSpectrum (𝓞 F)) (I : Ideal (𝓞 F)) :
    Ideal (v.adicCompletionIntegers F) :=
  I.map (algebraMap (𝓞 F) (v.adicCompletionIntegers F))

lemma localIdeal_def (v : HeightOneSpectrum (𝓞 F)) (I : Ideal (𝓞 F)) :
    localIdeal F v I = I.map (algebraMap (𝓞 F) (v.adicCompletionIntegers F)) := rfl

/-- Fractional ideal in $F_v$ generated by an integral ideal $I \subseteq \mathcal{O}_F$. -/
def localFracIdeal (v : HeightOneSpectrum (𝓞 F)) (I : Ideal (𝓞 F)) :
    FractionalIdeal (v.adicCompletionIntegers F)⁰ (v.adicCompletion F) :=
  (localIdeal F v I : FractionalIdeal (v.adicCompletionIntegers F)⁰ (v.adicCompletion F))

lemma localFracIdeal_def (v : HeightOneSpectrum (𝓞 F)) (I : Ideal (𝓞 F)) :
    localFracIdeal F v I =
      (localIdeal F v I : FractionalIdeal (v.adicCompletionIntegers F)⁰ (v.adicCompletion F)) :=
  rfl

/-- Local absolute different $\mathfrak{D}_v = \mathfrak{D}_F \mathcal{O}_v$ as a fractional
ideal of $\mathcal{O}_v$. -/
def localDifferentIdeal (v : HeightOneSpectrum (𝓞 F)) :
    FractionalIdeal (v.adicCompletionIntegers F)⁰ (v.adicCompletion F) :=
  localFracIdeal F v (differentIdeal ℤ (𝓞 F))

lemma localDifferentIdeal_def (v : HeightOneSpectrum (𝓞 F)) :
    localDifferentIdeal F v = localFracIdeal F v (differentIdeal ℤ (𝓞 F)) := rfl

private lemma localDifferentIdeal_ne_zero (v : HeightOneSpectrum (𝓞 F)) :
    localDifferentIdeal F v ≠ 0 := by
  rw [localDifferentIdeal, localFracIdeal, FractionalIdeal.coeIdeal_ne_zero, localIdeal]
  intro hbot
  have hinj : Function.Injective (algebraMap (𝓞 F) (v.adicCompletionIntegers F)) :=
    FaithfulSMul.algebraMap_injective (𝓞 F) (v.adicCompletionIntegers F)
  exact differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F)
    ((Ideal.map_eq_bot_iff_of_injective hinj).mp hbot)

private lemma localFracIdeal_mul (v : HeightOneSpectrum (𝓞 F)) (I J : Ideal (𝓞 F)) :
    localFracIdeal F v (I * J) = localFracIdeal F v I * localFracIdeal F v J := by
  rw [localFracIdeal, localIdeal, Ideal.map_mul, FractionalIdeal.coeIdeal_mul]
  rfl

private lemma inv_localDifferent_mul_localFrac_mul_different
    (v : HeightOneSpectrum (𝓞 F)) (𝔫 : Ideal (𝓞 F)) :
    (localDifferentIdeal F v)⁻¹ * (localFracIdeal F v 𝔫 * localDifferentIdeal F v) =
      localFracIdeal F v 𝔫 := by
  have hd : localDifferentIdeal F v ≠ 0 := localDifferentIdeal_ne_zero F v
  calc
    (localDifferentIdeal F v)⁻¹ * (localFracIdeal F v 𝔫 * localDifferentIdeal F v)
      = localFracIdeal F v 𝔫 * (localDifferentIdeal F v * (localDifferentIdeal F v)⁻¹) := by ring
    _ = localFracIdeal F v 𝔫 := by rw [mul_inv_cancel₀ hd, mul_one]

private lemma mem_localFracIdeal_one_iff (v : HeightOneSpectrum (𝓞 F))
    {x : v.adicCompletion F} :
    x ∈ (1 : FractionalIdeal (v.adicCompletionIntegers F)⁰ (v.adicCompletion F)) ↔
      x ∈ v.adicCompletionIntegers F := by
  rw [FractionalIdeal.mem_one_iff]
  exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

private lemma mul_mem_localFracIdeal_one_left (v : HeightOneSpectrum (𝓞 F))
    (I : FractionalIdeal (v.adicCompletionIntegers F)⁰ (v.adicCompletion F))
    {a x : v.adicCompletion F}
    (ha : a ∈ v.adicCompletionIntegers F) (hx : x ∈ I) : a * x ∈ I := by
  simpa [Algebra.smul_def] using I.coeToSubmodule.smul_mem ⟨a, ha⟩ hx

private lemma mul_mem_localFracIdeal_one_right (v : HeightOneSpectrum (𝓞 F))
    (I : FractionalIdeal (v.adicCompletionIntegers F)⁰ (v.adicCompletion F))
    {x a : v.adicCompletion F}
    (hx : x ∈ I) (ha : a ∈ v.adicCompletionIntegers F) : x * a ∈ I := by
  rw [mul_comm]; exact mul_mem_localFracIdeal_one_left F v I ha hx

/-- Local congruence subgroup $K_v(\mathfrak{n}) \le \mathrm{GL}_2(F_v)$ consisting of matrices
$\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ with $a, d \in \mathcal{O}_v$,
$b \in \mathfrak{D}_v^{-1}$, $c \in \mathfrak{n}_v \mathfrak{D}_v$, and
$ad - bc \in \mathcal{O}_v^\times$. -/
def localCongruenceSubgroup (𝔫 : Ideal (𝓞 F)) (v : HeightOneSpectrum (𝓞 F)) :
    Subgroup (GL (Fin 2) (v.adicCompletion F)) where
  carrier := {g : GL (Fin 2) (v.adicCompletion F) |
    g.1 0 0 ∈ v.adicCompletionIntegers F ∧
    g.1 1 1 ∈ v.adicCompletionIntegers F ∧
    g.1 0 1 ∈ (localDifferentIdeal F v)⁻¹ ∧
    g.1 1 0 ∈ localFracIdeal F v 𝔫 * localDifferentIdeal F v ∧
    ∃ u : (v.adicCompletionIntegers F)ˣ, (u : v.adicCompletion F) = g.det.1}
  one_mem' := ⟨one_mem _, one_mem _, FractionalIdeal.zero_mem _, FractionalIdeal.zero_mem _, 1,
    by simp⟩
  mul_mem' {g h} hg hh := by
    rcases hg with ⟨hg00, hg11, hg01, hg10, ug, hug⟩
    rcases hh with ⟨hh00, hh11, hh01, hh10, uh, huh⟩
    have hmul : ∀ x y : v.adicCompletion F,
        x ∈ (localDifferentIdeal F v)⁻¹ →
        y ∈ localFracIdeal F v 𝔫 * localDifferentIdeal F v →
        x * y ∈ v.adicCompletionIntegers F := by
      intro x y hx hy
      rw [← mem_localFracIdeal_one_iff]
      refine FractionalIdeal.coeIdeal_le_one (I := localIdeal F v 𝔫) ?_
      rw [← localFracIdeal, ← inv_localDifferent_mul_localFrac_mul_different F v 𝔫]
      exact FractionalIdeal.mul_mem_mul hx hy
    simp only [Set.mem_ofPred_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
    refine ⟨add_mem (mul_mem hg00 hh00) (hmul _ _ hg01 hh10),
      add_mem (by rw [mul_comm]; exact hmul _ _ hh01 hg10) (mul_mem hg11 hh11),
      Submodule.add_mem (localDifferentIdeal F v)⁻¹.1
        (mul_mem_localFracIdeal_one_left F v _ hg00 hh01)
        (mul_mem_localFracIdeal_one_right F v _ hg01 hh11),
      Submodule.add_mem (localFracIdeal F v 𝔫 * localDifferentIdeal F v).1
        (mul_mem_localFracIdeal_one_right F v _ hg10 hh00)
        (mul_mem_localFracIdeal_one_left F v _ hg11 hh10),
      ug * uh, by simp [hug, huh]⟩
  inv_mem' {g} hg := by
    rcases hg with ⟨hg00, hg11, hg01, hg10, ug, hug⟩
    let uinv : (v.adicCompletionIntegers F)ˣ := ug⁻¹
    have hdet_inv : g.det⁻¹.1 = (uinv : v.adicCompletion F) := by
      apply mul_left_cancel₀ g.det.ne_zero
      have h1 : (ug : v.adicCompletion F) * (uinv : v.adicCompletion F) = 1 := by
        change ((ug * ug⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletion F) = 1; simp
      rw [Units.mul_inv, ← hug, h1]
    have hinv_eq : (g⁻¹).1 = (uinv : v.adicCompletion F) • Matrix.adjugate g.1 := by
      rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv',
        ← Matrix.GeneralLinearGroup.val_det_apply, ← Units.val_inv_eq_inv_val, hdet_inv]
    simp only [Set.mem_ofPred_eq, hinv_eq, Matrix.smul_apply, Matrix.adjugate_fin_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul, mul_neg]
    exact ⟨mul_mem uinv.1.2 hg11, mul_mem uinv.1.2 hg00,
      Submodule.neg_mem (localDifferentIdeal F v)⁻¹.1
        (mul_mem_localFracIdeal_one_left F v _ uinv.1.2 hg01),
      Submodule.neg_mem (localFracIdeal F v 𝔫 * localDifferentIdeal F v).1
        (mul_mem_localFracIdeal_one_left F v _ uinv.1.2 hg10),
      uinv, by simp [hdet_inv]⟩

theorem mem_localCongruenceSubgroup_iff {𝔫 : Ideal (𝓞 F)} {v : HeightOneSpectrum (𝓞 F)}
    {g : GL (Fin 2) (v.adicCompletion F)} :
    g ∈ localCongruenceSubgroup F 𝔫 v ↔
      g.1 0 0 ∈ v.adicCompletionIntegers F ∧
      g.1 1 1 ∈ v.adicCompletionIntegers F ∧
      g.1 0 1 ∈ (localDifferentIdeal F v)⁻¹ ∧
      g.1 1 0 ∈ localFracIdeal F v 𝔫 * localDifferentIdeal F v ∧
      ∃ u : (v.adicCompletionIntegers F)ˣ, (u : v.adicCompletion F) = g.det.1 := by
  rw [localCongruenceSubgroup]; rfl

/-- For any $g \in K_v(\mathfrak{n})$, the top-left entry $a \in \mathcal{O}_v$ satisfies
$a \mathcal{O}_v + \mathfrak{n}_v = \mathcal{O}_v$. -/
theorem sup_span_apply_zero_zero_localIdeal_eq_top {𝔫 : Ideal (𝓞 F)}
    {v : HeightOneSpectrum (𝓞 F)}
    {g : GL (Fin 2) (v.adicCompletion F)} (hg : g ∈ localCongruenceSubgroup F 𝔫 v)
    (a : v.adicCompletionIntegers F) (ha : (a : v.adicCompletion F) = g.1 0 0) :
    Ideal.span {a} ⊔ localIdeal F v 𝔫 = ⊤ := by
  rcases (mem_localCongruenceSubgroup_iff F).mp hg with ⟨_, hg11, hg01, hg10, u, hu⟩
  have hbc : g.1 0 1 * g.1 1 0 ∈ localFracIdeal F v 𝔫 := by
    rw [← inv_localDifferent_mul_localFrac_mul_different F v 𝔫]
    exact FractionalIdeal.mul_mem_mul hg01 hg10
  rcases (FractionalIdeal.mem_coeIdeal _).mp hbc with ⟨r, hr, hr_eq⟩
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = (u : v.adicCompletion F) := by
    rw [hu, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  have hu_eq : a * ⟨g.1 1 1, hg11⟩ - r = (u : v.adicCompletionIntegers F) := by
    apply Subtype.ext
    change (a : v.adicCompletion F) * g.1 1 1 -
      algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F) r = (u : v.adicCompletion F)
    rw [ha, hr_eq]
    exact hdet
  have hu_mem : (u : v.adicCompletionIntegers F) ∈ Ideal.span {a} ⊔ localIdeal F v 𝔫 := by
    rw [← hu_eq]
    exact Ideal.sub_mem _
      (Ideal.mem_sup_left
        (Ideal.mul_mem_right ⟨g.1 1 1, hg11⟩ _ (Ideal.subset_span (Set.mem_singleton a))))
      (Ideal.mem_sup_right hr)
  exact Ideal.eq_top_of_isUnit_mem _ hu_mem u.isUnit

end LocalCongruence

/-! ### 2. Narrow Class Representatives and Global Congruence Subgroups $\Gamma_\mu(\mathfrak{n})$
-/

section GlobalCongruence

variable (F : Type*) [Field F] [NumberField F]

/-- Choice of nonzero integral ideal representatives $\mathfrak{t}_\mu \subseteq \mathcal{O}_F$
coprime to $\mathfrak{n}$ for each narrow ideal class $\mu \in \mathrm{Cl}^+(F)$, normalized
by $\mathfrak{t}_1 = \mathcal{O}_F$ and equipped with local generators
$t_{\mu, v} \in F_v^\times$ equal to $1$ at all $v \mid \mathfrak{n}$. -/
structure NarrowClassReps (𝔫 : Ideal (𝓞 F)) where
  /-- Integral ideal representative of the narrow class $\mu$. -/
  ideal : NarrowClassGroup F → Ideal (𝓞 F)
  /-- Each representative ideal is nonzero. -/
  ne_bot : ∀ μ, ideal μ ≠ ⊥
  /-- Each representative ideal is coprime to the level $\mathfrak{n}$. -/
  isCoprime : ∀ μ, IsCoprime (ideal μ) 𝔫
  /-- The narrow ideal class of $\mathfrak{t}_\mu$ is $\mu$. -/
  mk0_eq : ∀ μ, NarrowClassGroup.mk0
    ⟨ideal μ, mem_nonZeroDivisors_iff_ne_zero.mpr (ne_bot μ)⟩ = μ
  /-- The trivial narrow class is represented by the unit ideal $\mathcal{O}_F$. -/
  ideal_one : ideal 1 = ⊤
  /-- Local generator $t_{\mu, v} \in F_v^\times$ of $\mathfrak{t}_\mu \mathcal{O}_v$. -/
  localUnit : NarrowClassGroup F → ∀ v : HeightOneSpectrum (𝓞 F), (v.adicCompletion F)ˣ
  /-- Local fractional ideal generation $\mathfrak{t}_\mu \mathcal{O}_v = t_{\mu, v} \mathcal{O}_v$.
  -/
  localUnit_span : ∀ μ v,
    FractionalIdeal.spanSingleton (v.adicCompletionIntegers F)⁰
      (localUnit μ v : v.adicCompletion F) = localFracIdeal F v (ideal μ)
  /-- Normalization $t_{1, v} = 1$ at the trivial narrow class. -/
  localUnit_one : ∀ v, localUnit 1 v = 1
  /-- Coprime normalization $t_{\mu, v} = 1$ at every prime $v \mid \mathfrak{n}$. -/
  localUnit_eq_one_of_dvd : ∀ μ v, v.asIdeal ∣ 𝔫 → localUnit μ v = 1

end GlobalCongruence

section NarrowClassRepsAPI

variable {F : Type*} [Field F] [NumberField F]

/-- Fractional ideal in $F$ associated to the narrow class representative $\mathfrak{t}_\mu$. -/
def NarrowClassReps.fracIdeal {𝔫 : Ideal (𝓞 F)}
    (t : NarrowClassReps F 𝔫) (μ : NarrowClassGroup F) : FractionalIdeal (𝓞 F)⁰ F :=
  (t.ideal μ : FractionalIdeal (𝓞 F)⁰ F)

lemma NarrowClassReps.fracIdeal_def {𝔫 : Ideal (𝓞 F)}
    (t : NarrowClassReps F 𝔫) (μ : NarrowClassGroup F) :
    t.fracIdeal μ = (t.ideal μ : FractionalIdeal (𝓞 F)⁰ F) := rfl

lemma NarrowClassReps.fracIdeal_ne_zero {𝔫 : Ideal (𝓞 F)}
    (t : NarrowClassReps F 𝔫) (μ : NarrowClassGroup F) : t.fracIdeal μ ≠ 0 := by
  rw [NarrowClassReps.fracIdeal, FractionalIdeal.coeIdeal_ne_zero]
  exact t.ne_bot μ

end NarrowClassRepsAPI

section GlobalCongruence

variable (F : Type*) [Field F] [NumberField F]

private lemma map_eq_top_of_isCoprime (v : HeightOneSpectrum (𝓞 F)) (J : Ideal (𝓞 F))
    (hcop : IsCoprime J v.asIdeal) :
    J.map (algebraMap (𝓞 F) (v.adicCompletionIntegers F)) = ⊤ := by
  have hmap := Ideal.map_sup (algebraMap (𝓞 F) (v.adicCompletionIntegers F)) J v.asIdeal
  rw [hcop.sup_eq, Ideal.map_top] at hmap
  have hle : v.asIdeal.map (algebraMap (𝓞 F) (v.adicCompletionIntegers F)) ≤
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hge : 1 ≤ Valued.v (algebraMap (𝓞 F) (v.adicCompletion F) a) := by
      have h1 : (hu.unit : v.adicCompletion F) * (hu.unit⁻¹.1 : v.adicCompletion F) = 1 := by
        change ((hu.unit * hu.unit⁻¹ : (v.adicCompletionIntegers F)ˣ) :
          v.adicCompletion F) = 1
        simp
      have hv1 : Valued.v (hu.unit : v.adicCompletion F) *
          Valued.v (hu.unit⁻¹.1 : v.adicCompletion F) = 1 := by
        rw [← Valuation.map_mul, h1, Valuation.map_one]
      have hu_val : (hu.unit : v.adicCompletion F) =
          algebraMap (𝓞 F) (v.adicCompletion F) a :=
        congrArg Subtype.val hu.unit_spec
      rw [hu_val] at hv1
      exact hv1 ▸ mul_le_of_le_one_right zero_le hu.unit⁻¹.1.2
    have h1 : Valued.v (algebraMap (𝓞 F) (v.adicCompletion F) a) = 1 :=
      le_antisymm (algebraMap (𝓞 F) (v.adicCompletionIntegers F) a).2 hge
    have hlt : Valued.v (algebraMap (𝓞 F) (v.adicCompletion F) a) < 1 := by
      change Valued.v ((algebraMap (𝓞 F) F a : F) : v.adicCompletion F) < 1
      rw [HeightOneSpectrum.adicCompletion.valued_coe, v.valuation_of_algebraMap]
      have hspan : Ideal.span {a} ≤ v.asIdeal := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha)
      exact (v.intValuation_lt_one_iff_dvd a).mpr (Ideal.dvd_iff_le.mpr hspan)
    exact lt_irrefl 1 (h1 ▸ hlt)
  have hsup : (J.map (algebraMap (𝓞 F) (v.adicCompletionIntegers F))) ⊔
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) = ⊤ :=
    eq_top_iff.mpr (hmap ▸ sup_le_sup_left hle _)
  by_contra hne
  exact absurd (eq_top_iff.mpr (hsup ▸ sup_le
    (IsLocalRing.le_maximalIdeal hne) le_rfl))
    (IsLocalRing.maximalIdeal.isMaximal (v.adicCompletionIntegers F)).ne_top

private lemma localIdeal_eq_span_uniformizer_pow (v : HeightOneSpectrum (𝓞 F)) (I : Ideal (𝓞 F))
    (hI : I ≠ ⊥) (ϖ : 𝓞 F) (hϖ : v.intValuation ϖ = WithZero.exp (-1 : ℤ)) :
    localIdeal F v I =
      Ideal.span {(algebraMap (𝓞 F) (v.adicCompletionIntegers F) ϖ) ^
        Associates.count (Associates.mk v.asIdeal) (Associates.mk I).factors} := by
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl; rw [Valuation.map_zero] at hϖ; exact absurd hϖ.symm WithZero.exp_ne_zero
  have hϖ_ne : algebraMap (𝓞 F) (v.adicCompletion F) ϖ ≠ 0 :=
    (FaithfulSMul.algebraMap_injective (𝓞 F) (v.adicCompletion F)).ne hϖ0
  have hϖ_val : Valued.v (algebraMap (𝓞 F) (v.adicCompletion F) ϖ) =
      WithZero.exp (-1 : ℤ) := by
    change Valued.v ((algebraMap (𝓞 F) F ϖ : F) : v.adicCompletion F) = _
    rw [HeightOneSpectrum.adicCompletion.valued_coe, v.valuation_of_algebraMap]
    exact hϖ
  let k : ℕ := Associates.count (Associates.mk v.asIdeal) (Associates.mk I).factors
  have hdvd_k : v.asIdeal ^ k ∣ I := by
    rw [← Associates.mk_dvd_mk, Associates.mk_pow]
    exact (Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hI)
      (Associates.irreducible_mk.mpr v.irreducible)).mpr (le_refl k)
  ext x
  rw [Ideal.mem_span_singleton]
  constructor
  · intro hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, ha, rfl⟩
      have hle_I : Ideal.span {a} ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha)
      have hdvd : v.asIdeal ^ k ∣ Ideal.span {a} := dvd_trans hdvd_k (Ideal.dvd_iff_le.mpr hle_I)
      have hval : Valued.v (algebraMap (𝓞 F) (v.adicCompletion F) a) ≤
          WithZero.exp (-(k : ℤ)) := by
        change Valued.v ((algebraMap (𝓞 F) F a : F) : v.adicCompletion F) ≤ _
        rw [HeightOneSpectrum.adicCompletion.valued_coe, v.valuation_of_algebraMap]
        exact (v.intValuation_le_pow_iff_dvd a k).mpr hdvd
      have hmem : algebraMap (𝓞 F) (v.adicCompletion F) a *
          (algebraMap (𝓞 F) (v.adicCompletion F) ϖ)⁻¹ ^ k ∈ v.adicCompletionIntegers F := by
        rw [HeightOneSpectrum.mem_adicCompletionIntegers, Valuation.map_mul, map_pow, map_inv₀,
          hϖ_val, ← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_one]
        have hle := mul_le_mul_of_nonneg_right hval (zero_le : 0 ≤ WithZero.exp (k : ℤ))
        rwa [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero] at hle
      refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
      change algebraMap (𝓞 F) (v.adicCompletion F) a =
        (algebraMap (𝓞 F) (v.adicCompletion F) ϖ) ^ k *
          (algebraMap (𝓞 F) (v.adicCompletion F) a *
            (algebraMap (𝓞 F) (v.adicCompletion F) ϖ)⁻¹ ^ k)
      rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ hϖ_ne, one_pow, mul_one]
    · exact ⟨0, by simp⟩
    · rintro _ _ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩; exact ⟨c₁ + c₂, by ring⟩
    · rintro r _ _ ⟨c, rfl⟩; exact ⟨r * c, by ring⟩
  · rintro ⟨c, rfl⟩
    have hfac : (∏ᶠ w : HeightOneSpectrum (𝓞 F), w.maxPowDividing I) = I :=
      Ideal.finprod_heightOneSpectrum_factorization hI
    have hmap_fac : localIdeal F v I =
        ∏ᶠ w : HeightOneSpectrum (𝓞 F),
          (w.maxPowDividing I).map (algebraMap (𝓞 F) (v.adicCompletionIntegers F)) := by
      conv_lhs => rw [← hfac]
      rw [localIdeal]
      exact map_finprod (Ideal.mapHom (algebraMap (𝓞 F) (v.adicCompletionIntegers F)))
        (Ideal.hasFiniteMulSupport hI)
    have hfinprod_eq : (∏ᶠ w : HeightOneSpectrum (𝓞 F),
          (w.maxPowDividing I).map (algebraMap (𝓞 F) (v.adicCompletionIntegers F))) =
        (v.maxPowDividing I).map (algebraMap (𝓞 F) (v.adicCompletionIntegers F)) := by
      refine finprod_eq_single _ v fun w hw ↦ ?_
      rw [Ideal.one_eq_top]
      apply map_eq_top_of_isCoprime F v
      rw [HeightOneSpectrum.maxPowDividing]
      refine IsCoprime.pow_left ?_
      rw [Ideal.isCoprime_iff_sup_eq]
      exact w.isMaximal.coprime_of_ne v.isMaximal (HeightOneSpectrum.ext_iff.ne.mp hw)
    rw [hmap_fac, hfinprod_eq, HeightOneSpectrum.maxPowDividing, Ideal.map_pow]
    have hmem_v : algebraMap (𝓞 F) (v.adicCompletionIntegers F) ϖ ∈
        v.asIdeal.map (algebraMap (𝓞 F) (v.adicCompletionIntegers F)) :=
      Ideal.mem_map_of_mem (algebraMap (𝓞 F) (v.adicCompletionIntegers F))
        (Ideal.le_of_dvd ((v.intValuation_lt_one_iff_dvd ϖ).mp
          (by rw [hϖ]; exact WithZero.exp_lt_exp.mpr (by omega)))
          (Ideal.mem_span_singleton_self ϖ))
    exact Ideal.mul_mem_right c _ (Ideal.pow_mem_pow hmem_v k)

private lemma exists_local_generator (v : HeightOneSpectrum (𝓞 F)) (I : Ideal (𝓞 F))
    (hI : I ≠ ⊥) :
    ∃ u : (v.adicCompletion F)ˣ,
      FractionalIdeal.spanSingleton (v.adicCompletionIntegers F)⁰ (u : v.adicCompletion F) =
        localFracIdeal F v I ∧
      (IsCoprime I v.asIdeal → u = 1) := by
  classical
  by_cases hcop : IsCoprime I v.asIdeal
  · refine ⟨1, ?_, fun _ ↦ rfl⟩
    rw [Units.val_one, localFracIdeal, localIdeal, map_eq_top_of_isCoprime F v I hcop,
      FractionalIdeal.coeIdeal_top]
    ext x
    simp
  · obtain ⟨ϖ, hϖ⟩ := v.intValuation_exists_uniformizer
    have hϖ0 : ϖ ≠ 0 := by
      rintro rfl; rw [Valuation.map_zero] at hϖ; exact absurd hϖ.symm WithZero.exp_ne_zero
    have hϖ_ne : algebraMap (𝓞 F) (v.adicCompletion F) ϖ ≠ 0 :=
      (FaithfulSMul.algebraMap_injective (𝓞 F) (v.adicCompletion F)).ne hϖ0
    let k : ℕ := Associates.count (Associates.mk v.asIdeal) (Associates.mk I).factors
    let u : (v.adicCompletion F)ˣ :=
      Units.mk0 ((algebraMap (𝓞 F) (v.adicCompletion F) ϖ) ^ k) (pow_ne_zero k hϖ_ne)
    refine ⟨u, ?_, fun h ↦ absurd h hcop⟩
    rw [localFracIdeal, localIdeal_eq_span_uniformizer_pow F v I hI ϖ hϖ,
      FractionalIdeal.coeIdeal_span_singleton]
    rfl

/-- Unconditional existence of coprime integral representatives and canonical local generators
for all narrow ideal classes whenever $\mathfrak{n} \ne \bot$. -/
theorem exists_narrowClassReps {𝔫 : Ideal (𝓞 F)} (h𝔫 : 𝔫 ≠ ⊥) :
    Nonempty (NarrowClassReps F 𝔫) := by
  classical
  have h𝔫0 : 𝔫 ∈ (Ideal (𝓞 F))⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr h𝔫
  have hex : ∀ μ : NarrowClassGroup F, ∃ J : (Ideal (𝓞 F))⁰,
      NarrowClassGroup.mk0 J = μ ∧ IsCoprime (J : Ideal (𝓞 F)) 𝔫 :=
    fun μ ↦ NarrowClassGroup.exists_mk0_eq_and_isCoprime μ ⟨𝔫, h𝔫0⟩
  let idFun : NarrowClassGroup F → Ideal (𝓞 F) :=
    fun μ ↦ if μ = 1 then ⊤ else ((hex μ).choose : Ideal (𝓞 F))
  have hid_ne : ∀ μ, idFun μ ≠ ⊥ := fun μ ↦ by
    dsimp [idFun]
    split_ifs with hμ
    · exact top_ne_bot
    · exact mem_nonZeroDivisors_iff_ne_zero.mp (hex μ).choose.2
  have hid_cop : ∀ μ, IsCoprime (idFun μ) 𝔫 := fun μ ↦ by
    dsimp [idFun]
    split_ifs with hμ
    · rw [← Ideal.one_eq_top]; exact isCoprime_one_left
    · exact (hex μ).choose_spec.2
  let locEx := fun μ v ↦ exists_local_generator F v (idFun μ) (hid_ne μ)
  refine ⟨{
    ideal := idFun
    ne_bot := hid_ne
    isCoprime := hid_cop
    mk0_eq := fun μ ↦ by
      dsimp [idFun]
      by_cases hμ : μ = 1
      · subst hμ
        simp only [↓reduceIte]
        exact NarrowClassGroup.mk0_eq_one_iff.mpr ⟨1, one_ne_zero, isTotallyPositive_one, by simp⟩
      · simp only [hμ, ↓reduceIte, Subtype.coe_eta]
        exact (hex μ).choose_spec.1
    ideal_one := by simp [idFun]
    localUnit := fun μ v ↦ if μ = 1 then 1 else (locEx μ v).choose
    localUnit_span := fun μ v ↦ by
      by_cases hμ : μ = 1
      · subst hμ
        simp only [↓reduceIte, Units.val_one, idFun, localFracIdeal, localIdeal, Ideal.map_top,
          FractionalIdeal.coeIdeal_top]
        ext x
        simp
      · simp only [hμ, ↓reduceIte]
        exact (locEx μ v).choose_spec.1
    localUnit_one := fun v ↦ by simp
    localUnit_eq_one_of_dvd := fun μ v hv ↦ by
      by_cases hμ : μ = 1
      · simp [hμ]
      · simp only [hμ, ↓reduceIte]
        rcases hv with ⟨c, rfl⟩
        exact (locEx μ v).choose_spec.2 (hid_cop μ).of_mul_right_left
  }⟩

/-- Subgroup of $F^\times$ consisting of totally positive units of $\mathcal{O}_F$. -/
def totallyPositiveUnitSubgroup : Subgroup Fˣ :=
  Subgroup.map (Units.map (algebraMap (𝓞 F) F).toMonoidHom)
    NumberField.totallyPositiveIntegerUnits

private lemma globalDifferentFrac_ne_zero :
    (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by
  rw [FractionalIdeal.coeIdeal_ne_zero]
  exact differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F)

omit [NumberField F] in
private lemma mul_mem_frac_one_left (I : FractionalIdeal (𝓞 F)⁰ F) {a x : F}
    (ha : a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)) (hx : x ∈ I) : a * x ∈ I := by
  rcases (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp ha with ⟨a₀, rfl⟩
  exact I.coeToSubmodule.smul_mem a₀ hx

omit [NumberField F] in
private lemma mul_mem_frac_one_right (I : FractionalIdeal (𝓞 F)⁰ F) {x a : F}
    (hx : x ∈ I) (ha : a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)) : x * a ∈ I := by
  rw [mul_comm]; exact mul_mem_frac_one_left F I ha hx

/-- Global Hilbert congruence subgroup $\Gamma_\mu(\mathfrak{m}) \le \mathrm{GL}_2(F)$
consisting of matrices $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ with $a, d \in \mathcal{O}_F$,
$b \in \mathfrak{t}_\mu^{-1} \mathfrak{D}_F^{-1}$,
$c \in \mathfrak{m} \mathfrak{t}_\mu \mathfrak{D}_F$, and
$ad - bc \in \mathcal{O}_F^{\times,+}$. -/
def congruenceSubgroup {𝔫 : Ideal (𝓞 F)} (t : NarrowClassReps F 𝔫) (𝔪 : Ideal (𝓞 F))
    (μ : NarrowClassGroup F) : Subgroup (GL (Fin 2) F) where
  carrier := {α : GL (Fin 2) F |
    α.1 0 0 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ∧
    α.1 1 1 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ∧
    α.1 0 1 ∈ (t.fracIdeal μ)⁻¹ * (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F)⁻¹ ∧
    α.1 1 0 ∈ (𝔪 : FractionalIdeal (𝓞 F)⁰ F) * t.fracIdeal μ *
      (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F) ∧
    α.det ∈ totallyPositiveUnitSubgroup F}
  one_mem' := ⟨FractionalIdeal.one_mem_one _, FractionalIdeal.one_mem_one _,
    FractionalIdeal.zero_mem _, FractionalIdeal.zero_mem _, by rw [map_one]; exact one_mem _⟩
  mul_mem' {α β} hα hβ := by
    rcases hα with ⟨hα00, hα11, hα01, hα10, hαdet⟩
    rcases hβ with ⟨hβ00, hβ11, hβ01, hβ10, hβdet⟩
    have ht : t.fracIdeal μ ≠ 0 := t.fracIdeal_ne_zero μ
    have hd : (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
      globalDifferentFrac_ne_zero F
    have hprod_le :
        ((t.fracIdeal μ)⁻¹ * (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F)⁻¹) *
        ((𝔪 : FractionalIdeal (𝓞 F)⁰ F) * t.fracIdeal μ *
          (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F)) ≤ 1 := by
      have hcancel :
          ((t.fracIdeal μ)⁻¹ * (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F)⁻¹) *
          ((𝔪 : FractionalIdeal (𝓞 F)⁰ F) * t.fracIdeal μ *
            (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F)) =
            (𝔪 : FractionalIdeal (𝓞 F)⁰ F) := by
        calc
          ((t.fracIdeal μ)⁻¹ * (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F)⁻¹) *
              ((𝔪 : FractionalIdeal (𝓞 F)⁰ F) * t.fracIdeal μ *
                (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F))
            = (𝔪 : FractionalIdeal (𝓞 F)⁰ F) * (t.fracIdeal μ * (t.fracIdeal μ)⁻¹) *
                ((differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F) *
                  (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F)⁻¹) := by ring
          _ = (𝔪 : FractionalIdeal (𝓞 F)⁰ F) := by
                rw [mul_inv_cancel₀ ht, mul_inv_cancel₀ hd, mul_one, mul_one]
      rw [hcancel]
      exact FractionalIdeal.coeIdeal_le_one (I := 𝔪)
    simp only [Set.mem_ofPred_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
    refine ⟨Submodule.add_mem (1 : FractionalIdeal (𝓞 F)⁰ F).1
        (mul_mem_frac_one_left F _ hα00 hβ00)
        (hprod_le (FractionalIdeal.mul_mem_mul hα01 hβ10)),
      Submodule.add_mem (1 : FractionalIdeal (𝓞 F)⁰ F).1
        (by rw [mul_comm]; exact hprod_le (FractionalIdeal.mul_mem_mul hβ01 hα10))
        (mul_mem_frac_one_left F _ hα11 hβ11),
      Submodule.add_mem
        ((t.fracIdeal μ)⁻¹ * (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F)⁻¹).1
        (mul_mem_frac_one_left F _ hα00 hβ01) (mul_mem_frac_one_right F _ hα01 hβ11),
      Submodule.add_mem
        ((𝔪 : FractionalIdeal (𝓞 F)⁰ F) * t.fracIdeal μ *
          (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F)).1
        (mul_mem_frac_one_right F _ hα10 hβ00) (mul_mem_frac_one_left F _ hα11 hβ10),
      by rw [map_mul]; exact mul_mem hαdet hβdet⟩
  inv_mem' {α} hα := by
    rcases hα with ⟨hα00, hα11, hα01, hα10, hαdet⟩
    have hdet1 : α.det⁻¹.1 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rcases Subgroup.mem_map.mp hαdet with ⟨u, _, hu⟩
      rw [← hu]
      exact ⟨(u⁻¹ : (𝓞 F)ˣ), by simp⟩
    have hinv_eq : (α⁻¹).1 = α.det⁻¹.1 • Matrix.adjugate α.1 := by
      rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv',
        ← Matrix.GeneralLinearGroup.val_det_apply, ← Units.val_inv_eq_inv_val]
    simp only [Set.mem_ofPred_eq, hinv_eq, Matrix.smul_apply, Matrix.adjugate_fin_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul, mul_neg]
    exact ⟨mul_mem_frac_one_left F _ hdet1 hα11, mul_mem_frac_one_left F _ hdet1 hα00,
      Submodule.neg_mem
        ((t.fracIdeal μ)⁻¹ * (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F)⁻¹).1
        (mul_mem_frac_one_left F _ hdet1 hα01),
      Submodule.neg_mem
        ((𝔪 : FractionalIdeal (𝓞 F)⁰ F) * t.fracIdeal μ *
          (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F)).1
        (mul_mem_frac_one_left F _ hdet1 hα10),
      by rw [map_inv]; exact inv_mem hαdet⟩

@[simp, grind =]
theorem mem_congruenceSubgroup_iff {𝔫 : Ideal (𝓞 F)} {t : NarrowClassReps F 𝔫}
    {𝔪 : Ideal (𝓞 F)} {μ : NarrowClassGroup F} {α : GL (Fin 2) F} :
    α ∈ congruenceSubgroup F t 𝔪 μ ↔
      α.1 0 0 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ∧
      α.1 1 1 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ∧
      α.1 0 1 ∈ (t.fracIdeal μ)⁻¹ * (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F)⁻¹ ∧
      α.1 1 0 ∈ (𝔪 : FractionalIdeal (𝓞 F)⁰ F) * t.fracIdeal μ *
        (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F) ∧
      α.det ∈ totallyPositiveUnitSubgroup F := by
  rw [congruenceSubgroup]; rfl

/-- Any element $\alpha \in \Gamma_\mu(\mathfrak{m})$ has totally positive determinant. -/
theorem isTotallyPositive_det_of_mem_congruenceSubgroup {𝔫 : Ideal (𝓞 F)}
    {t : NarrowClassReps F 𝔫} {𝔪 : Ideal (𝓞 F)} {μ : NarrowClassGroup F}
    {α : GL (Fin 2) F} (hα : α ∈ congruenceSubgroup F t 𝔪 μ) :
    NumberField.IsTotallyPositive α.det.1 := by
  rcases Subgroup.mem_map.mp ((mem_congruenceSubgroup_iff F).mp hα).2.2.2.2 with ⟨u, hu, hu_eq⟩
  have hval : (u.1 : F) = α.det.1 := congrArg Units.val hu_eq
  rw [← hval]
  exact NumberField.mem_totallyPositiveIntegerUnits.mp hu

/-- Diagonal $2 \times 2$ invertible matrix $\mathrm{diag}(a, d) \in \mathrm{GL}_2(R)$. -/
def diagonalGL {R : Type*} [CommRing R] (a d : Rˣ) : GL (Fin 2) R :=
  Units.mk (Matrix.diagonal ![a.1, d.1]) (Matrix.diagonal ![(a⁻¹).1, (d⁻¹).1])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)

@[simp, grind =]
theorem diagonalGL_apply_00 {R : Type*} [CommRing R] (a d : Rˣ) :
    (diagonalGL a d).1 0 0 = a := by simp [diagonalGL]
@[simp, grind =]
theorem diagonalGL_apply_01 {R : Type*} [CommRing R] (a d : Rˣ) :
    (diagonalGL a d).1 0 1 = 0 := by simp [diagonalGL]
@[simp, grind =]
theorem diagonalGL_apply_10 {R : Type*} [CommRing R] (a d : Rˣ) :
    (diagonalGL a d).1 1 0 = 0 := by simp [diagonalGL]
@[simp, grind =]
theorem diagonalGL_apply_11 {R : Type*} [CommRing R] (a d : Rˣ) :
    (diagonalGL a d).1 1 1 = d := by simp [diagonalGL]

theorem diagonalGL_inv {R : Type*} [CommRing R] (a d : Rˣ) :
    (diagonalGL a d)⁻¹ = diagonalGL a⁻¹ d⁻¹ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagonalGL]

/-- Embedding of $\mathrm{GL}_2(F)$ into $\mathrm{GL}_2(F_v)$ at a non-archimedean place $v$. -/
def embedGL2Completion (v : HeightOneSpectrum (𝓞 F)) :
    GL (Fin 2) F →* GL (Fin 2) (v.adicCompletion F) :=
  Units.map (RingHom.mapMatrix (algebraMap F (v.adicCompletion F))).toMonoidHom

@[simp, grind =]
theorem embedGL2Completion_apply (v : HeightOneSpectrum (𝓞 F))
    (g : GL (Fin 2) F) (i j : Fin 2) :
    (embedGL2Completion F v g).1 i j = algebraMap F (v.adicCompletion F) (g.1 i j) := rfl

private lemma mem_frac_one_iff_forall_completion (x : F) :
    x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ↔
      ∀ v : HeightOneSpectrum (𝓞 F),
        algebraMap F (v.adicCompletion F) x ∈ v.adicCompletionIntegers F := by
  constructor
  · intro hx v
    rcases (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hx with ⟨a, rfl⟩
    rw [← IsScalarTower.algebraMap_apply (𝓞 F) F (v.adicCompletion F)]
    exact (algebraMap (𝓞 F) (v.adicCompletionIntegers F) a).2
  · intro hv
    rw [FractionalIdeal.mem_one_iff]
    refine IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one F x fun v ↦ ?_
    have hv' := hv v
    rw [HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v,
      HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      HeightOneSpectrum.adicCompletion.valued_coe] at hv'
    exact hv'

private lemma mem_localIdeal_iff_valued_le (v : HeightOneSpectrum (𝓞 F)) (I : Ideal (𝓞 F))
    (hI : I ≠ ⊥) (x : v.adicCompletionIntegers F) :
    x ∈ localIdeal F v I ↔
      Valued.v (x : v.adicCompletion F) ≤
        WithZero.exp (-(Associates.count (Associates.mk v.asIdeal)
          (Associates.mk I).factors : ℤ)) := by
  obtain ⟨ϖ, hϖ⟩ := v.intValuation_exists_uniformizer
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl; rw [Valuation.map_zero] at hϖ; exact absurd hϖ.symm WithZero.exp_ne_zero
  have hϖ_ne : algebraMap (𝓞 F) (v.adicCompletion F) ϖ ≠ 0 :=
    (FaithfulSMul.algebraMap_injective (𝓞 F) (v.adicCompletion F)).ne hϖ0
  have hϖ_val : Valued.v (algebraMap (𝓞 F) (v.adicCompletion F) ϖ) =
      WithZero.exp (-1 : ℤ) := by
    change Valued.v ((algebraMap (𝓞 F) F ϖ : F) : v.adicCompletion F) = _
    rw [HeightOneSpectrum.adicCompletion.valued_coe, v.valuation_of_algebraMap]
    exact hϖ
  let k : ℕ := Associates.count (Associates.mk v.asIdeal) (Associates.mk I).factors
  rw [localIdeal_eq_span_uniformizer_pow F v I hI ϖ hϖ, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    rw [Subring.coe_mul, Subring.coe_pow, Valuation.map_mul, map_pow]
    have hpow : Valued.v ((algebraMap (𝓞 F) (v.adicCompletionIntegers F) ϖ :
        v.adicCompletion F)) ^ k = WithZero.exp (-(k : ℤ)) := by
      change Valued.v (algebraMap (𝓞 F) (v.adicCompletion F) ϖ) ^ k = _
      rw [hϖ_val, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg, mul_one]
    have hc2 : Valued.v (c : v.adicCompletion F) ≤ 1 := c.2
    rw [hpow]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hc2 (zero_le : 0 ≤ WithZero.exp (-(k : ℤ)))
  · intro hval
    have hy_mem : (x : v.adicCompletion F) *
        (algebraMap (𝓞 F) (v.adicCompletion F) ϖ)⁻¹ ^ k ∈ v.adicCompletionIntegers F := by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers, Valuation.map_mul, map_pow, map_inv₀,
        hϖ_val, ← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_one]
      have hle := mul_le_mul_of_nonneg_right hval (zero_le : 0 ≤ WithZero.exp (k : ℤ))
      rwa [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero] at hle
    refine ⟨⟨_, hy_mem⟩, Subtype.ext ?_⟩
    change (x : v.adicCompletion F) =
      (algebraMap (𝓞 F) (v.adicCompletion F) ϖ) ^ k *
        ((x : v.adicCompletion F) * (algebraMap (𝓞 F) (v.adicCompletion F) ϖ)⁻¹ ^ k)
    rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ hϖ_ne, one_pow, mul_one]

private lemma mem_coeIdeal_iff_forall_completion (I : Ideal (𝓞 F)) (x : F) :
    x ∈ (I : FractionalIdeal (𝓞 F)⁰ F) ↔
      ∀ v : HeightOneSpectrum (𝓞 F),
        algebraMap F (v.adicCompletion F) x ∈ localFracIdeal F v I := by
  constructor
  · intro hx v
    rcases (FractionalIdeal.mem_coeIdeal _).mp hx with ⟨a, ha, rfl⟩
    rw [← IsScalarTower.algebraMap_apply (𝓞 F) F (v.adicCompletion F)]
    exact (FractionalIdeal.mem_coeIdeal _).mpr
      ⟨algebraMap (𝓞 F) (v.adicCompletionIntegers F) a, Ideal.mem_map_of_mem _ ha, rfl⟩
  · intro hv
    have hx1 : x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [mem_frac_one_iff_forall_completion]
      intro v
      exact (mem_localFracIdeal_one_iff F v).mp
        (FractionalIdeal.coeIdeal_le_one (I := localIdeal F v I) (hv v))
    rcases (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hx1 with ⟨a, rfl⟩
    rw [FractionalIdeal.mem_coeIdeal]
    refine ⟨a, ?_, rfl⟩
    by_cases hI : I = ⊥
    · subst hI
      obtain ⟨𝔪, h𝔪_max⟩ := Ideal.exists_maximal (𝓞 F)
      let v : HeightOneSpectrum (𝓞 F) := ⟨𝔪, h𝔪_max.isPrime,
        Ring.ne_bot_of_isMaximal_of_not_isField h𝔪_max (RingOfIntegers.not_isField F)⟩
      have hv0 := hv v
      rw [localFracIdeal, localIdeal, Ideal.map_bot, FractionalIdeal.coeIdeal_bot,
        FractionalIdeal.mem_zero_iff] at hv0
      have ha0 : (a : F) = 0 :=
        (algebraMap F (v.adicCompletion F)).injective (by simpa using hv0)
      have : a = 0 := FaithfulSMul.algebraMap_injective (𝓞 F) F ha0
      subst this
      exact Ideal.zero_mem _
    · rw [← Ideal.iInf_maxPowDividing_eq hI, Submodule.mem_iInf]
      intro v
      have hv' := hv v
      rw [localFracIdeal, FractionalIdeal.mem_coeIdeal] at hv'
      rcases hv' with ⟨y, hy, hy_eq⟩
      have hy_a : y = algebraMap (𝓞 F) (v.adicCompletionIntegers F) a :=
        Subtype.ext (hy_eq.trans (IsScalarTower.algebraMap_apply (𝓞 F) F (v.adicCompletion F) a))
      rw [hy_a] at hy
      have hval := (mem_localIdeal_iff_valued_le F v I hI _).mp hy
      change Valued.v ((algebraMap (𝓞 F) F a : F) : v.adicCompletion F) ≤ _ at hval
      rw [HeightOneSpectrum.adicCompletion.valued_coe, v.valuation_of_algebraMap] at hval
      rw [HeightOneSpectrum.maxPowDividing, ← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le]
      exact (v.intValuation_le_pow_iff_dvd a _).mp hval

/-- Local-global characterization of $\Gamma_\mu(\mathfrak{m})$: an element $\alpha \in
\mathrm{GL}_2(F)$ with totally positive unit determinant lies in $\Gamma_\mu(\mathfrak{m})$ if
and only if $x_{\mu,v}^{-1} \alpha_v x_{\mu,v} \in K_v(\mathfrak{m})$ at every finite place $v$,
where $x_{\mu,v} = \mathrm{diag}(1, t_{\mu,v})$ generates $\mathfrak{t}_{\mu,v}$. -/
theorem mem_congruenceSubgroup_iff_local {𝔫 : Ideal (𝓞 F)} {t : NarrowClassReps F 𝔫}
    {𝔪 : Ideal (𝓞 F)} {μ : NarrowClassGroup F} (α : GL (Fin 2) F) :
    α ∈ congruenceSubgroup F t 𝔪 μ ↔
      α.det ∈ totallyPositiveUnitSubgroup F ∧
      ∀ v : HeightOneSpectrum (𝓞 F),
        (diagonalGL (1 : (v.adicCompletion F)ˣ) (t.localUnit μ v))⁻¹ *
          embedGL2Completion F v α *
          diagonalGL (1 : (v.adicCompletion F)ˣ) (t.localUnit μ v) ∈
            localCongruenceSubgroup F 𝔪 v := by
  have hconj : ∀ (v : HeightOneSpectrum (𝓞 F)) (i j : Fin 2),
      ((diagonalGL (1 : (v.adicCompletion F)ˣ) (t.localUnit μ v))⁻¹ *
        embedGL2Completion F v α *
        diagonalGL (1 : (v.adicCompletion F)ˣ) (t.localUnit μ v)).1 i j =
      match i, j with
      | 0, 0 => algebraMap F (v.adicCompletion F) (α.1 0 0)
      | 0, 1 => algebraMap F (v.adicCompletion F) (α.1 0 1) *
          (t.localUnit μ v : v.adicCompletion F)
      | 1, 0 => ((t.localUnit μ v)⁻¹ : (v.adicCompletion F)ˣ) *
          algebraMap F (v.adicCompletion F) (α.1 1 0)
      | 1, 1 => algebraMap F (v.adicCompletion F) (α.1 1 1) := by
    intro v i j
    rw [diagonalGL_inv, inv_one]
    fin_cases i <;> fin_cases j <;>
      simp [diagonalGL, embedGL2Completion, Matrix.mul_apply, Fin.sum_univ_two, mul_right_comm]
  have hdet_conj : ∀ v : HeightOneSpectrum (𝓞 F),
      ((diagonalGL (1 : (v.adicCompletion F)ˣ) (t.localUnit μ v))⁻¹ *
        embedGL2Completion F v α *
        diagonalGL (1 : (v.adicCompletion F)ˣ) (t.localUnit μ v)).det =
      (embedGL2Completion F v α).det := fun v ↦ by simp [mul_assoc]
  have hdet_u : α.det ∈ totallyPositiveUnitSubgroup F →
      ∀ v : HeightOneSpectrum (𝓞 F),
      ∃ u : (v.adicCompletionIntegers F)ˣ,
        (u : v.adicCompletion F) = (embedGL2Completion F v α).det.1 := by
    intro hdet v
    rcases Subgroup.mem_map.mp hdet with ⟨u₀, _, hu₀⟩
    refine ⟨Units.map (algebraMap (𝓞 F) (v.adicCompletionIntegers F)).toMonoidHom u₀, ?_⟩
    have hu₀_val : algebraMap (𝓞 F) F (u₀ : 𝓞 F) = α.det.1 := congrArg Units.val hu₀
    change (algebraMap (𝓞 F) (v.adicCompletionIntegers F) u₀ : v.adicCompletion F) =
      Matrix.det ((algebraMap F (v.adicCompletion F)).mapMatrix α.1)
    rw [← RingHom.map_det, ← Matrix.GeneralLinearGroup.val_det_apply, ← hu₀_val,
      ← IsScalarTower.algebraMap_apply (𝓞 F) F (v.adicCompletion F)]
    rfl
  have h01_iff :
      α.1 0 1 ∈ (t.fracIdeal μ)⁻¹ * (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F)⁻¹ ↔
      ∀ v : HeightOneSpectrum (𝓞 F),
        algebraMap F (v.adicCompletion F) (α.1 0 1) * (t.localUnit μ v : v.adicCompletion F) ∈
          (localDifferentIdeal F v)⁻¹ := by
    let I01 : Ideal (𝓞 F) := t.ideal μ * differentIdeal ℤ (𝓞 F)
    have hI01_ne : (I01 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by
      rw [FractionalIdeal.coeIdeal_mul]
      exact mul_ne_zero (t.fracIdeal_ne_zero μ) (globalDifferentFrac_ne_zero F)
    have hprod_eq : (t.fracIdeal μ)⁻¹ * (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F)⁻¹ =
        (I01 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
      unfold NarrowClassReps.fracIdeal
      rw [← mul_inv, ← FractionalIdeal.coeIdeal_mul]
    rw [hprod_eq, FractionalIdeal.mem_inv_iff hI01_ne]
    constructor
    · intro hb v
      rw [FractionalIdeal.mem_inv_iff (localDifferentIdeal_ne_zero F v)]
      intro d hd
      have htd : (t.localUnit μ v : v.adicCompletion F) * d ∈ localFracIdeal F v I01 := by
        unfold localDifferentIdeal at hd
        rw [localFracIdeal_mul, ← t.localUnit_span μ v]
        exact FractionalIdeal.mul_mem_mul
          (FractionalIdeal.mem_spanSingleton_self _ (t.localUnit μ v : v.adicCompletion F)) hd
      rcases (FractionalIdeal.mem_coeIdeal _).mp htd with ⟨d₀, hd₀, htd_eq⟩
      rw [mul_assoc, ← htd_eq]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hd₀
      · rintro _ ⟨s, hs, rfl⟩
        have hb' := hb (s : F) ((FractionalIdeal.mem_coeIdeal _).mpr ⟨s, hs, rfl⟩)
        rw [mem_frac_one_iff_forall_completion] at hb'
        have hbv := hb' v
        rw [map_mul, ← IsScalarTower.algebraMap_apply (𝓞 F) F (v.adicCompletion F) s] at hbv
        exact (mem_localFracIdeal_one_iff F v).mpr hbv
      · simp
      · intro x y _ _ hx hy
        rw [map_add, mul_add]
        exact (1 : FractionalIdeal (v.adicCompletionIntegers F)⁰
          (v.adicCompletion F)).coeToSubmodule.add_mem hx hy
      · intro c x _ hx
        rw [Algebra.smul_def, map_mul, mul_left_comm]
        exact mul_mem_localFracIdeal_one_left F v 1 c.2 hx
    · intro hv s hs
      rcases (FractionalIdeal.mem_coeIdeal _).mp hs with ⟨s₀, hs₀, rfl⟩
      rw [mem_frac_one_iff_forall_completion]
      intro v
      have hleft : algebraMap F (v.adicCompletion F) (α.1 0 1) ∈
          FractionalIdeal.spanSingleton (v.adicCompletionIntegers F)⁰
            (((t.localUnit μ v)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
          (localDifferentIdeal F v)⁻¹ := by
        have hmul := FractionalIdeal.mul_mem_mul
          (FractionalIdeal.mem_spanSingleton_self (v.adicCompletionIntegers F)⁰
            (((t.localUnit μ v)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)) (hv v)
        have hval1 : (((t.localUnit μ v)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
            (algebraMap F (v.adicCompletion F) (α.1 0 1) *
              (t.localUnit μ v : v.adicCompletion F)) =
            algebraMap F (v.adicCompletion F) (α.1 0 1) := by
          rw [mul_left_comm, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
        rwa [hval1] at hmul
      have hright : algebraMap (𝓞 F) (v.adicCompletion F) s₀ ∈
          FractionalIdeal.spanSingleton (v.adicCompletionIntegers F)⁰
            (t.localUnit μ v : v.adicCompletion F) * localDifferentIdeal F v := by
        unfold localDifferentIdeal
        rw [t.localUnit_span μ v, ← localFracIdeal_mul]
        exact (FractionalIdeal.mem_coeIdeal _).mpr
          ⟨algebraMap (𝓞 F) (v.adicCompletionIntegers F) s₀, Ideal.mem_map_of_mem _ hs₀, rfl⟩
      have hprod_mem := FractionalIdeal.mul_mem_mul hleft hright
      have hid1 :
          (FractionalIdeal.spanSingleton (v.adicCompletionIntegers F)⁰
              (((t.localUnit μ v)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
            (localDifferentIdeal F v)⁻¹) *
          (FractionalIdeal.spanSingleton (v.adicCompletionIntegers F)⁰
              (t.localUnit μ v : v.adicCompletion F) * localDifferentIdeal F v) = 1 := by
        rw [mul_mul_mul_comm, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          map_one, inv_mul_cancel₀ (localDifferentIdeal_ne_zero F v), mul_one]
      rw [hid1, mem_localFracIdeal_one_iff] at hprod_mem
      rw [map_mul, ← IsScalarTower.algebraMap_apply (𝓞 F) F (v.adicCompletion F)]
      exact hprod_mem
  have h10_iff :
      α.1 1 0 ∈ (𝔪 : FractionalIdeal (𝓞 F)⁰ F) * t.fracIdeal μ *
        (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F) ↔
      ∀ v : HeightOneSpectrum (𝓞 F),
        ((t.localUnit μ v)⁻¹ : (v.adicCompletion F)ˣ) *
          algebraMap F (v.adicCompletion F) (α.1 1 0) ∈
          localFracIdeal F v 𝔪 * localDifferentIdeal F v := by
    let I10 : Ideal (𝓞 F) := 𝔪 * t.ideal μ * differentIdeal ℤ (𝓞 F)
    have hI10_eq : (I10 : FractionalIdeal (𝓞 F)⁰ F) =
        (𝔪 : FractionalIdeal (𝓞 F)⁰ F) * t.fracIdeal μ *
          (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F) := by
      simp only [I10, FractionalIdeal.coeIdeal_mul, NarrowClassReps.fracIdeal]
    rw [← hI10_eq, mem_coeIdeal_iff_forall_completion]
    refine forall_congr' fun v ↦ ?_
    have hloc10 : localFracIdeal F v I10 =
        FractionalIdeal.spanSingleton (v.adicCompletionIntegers F)⁰
            (t.localUnit μ v : v.adicCompletion F) *
          (localFracIdeal F v 𝔪 * localDifferentIdeal F v) := by
      simp only [I10, localFracIdeal_mul, localDifferentIdeal, ← t.localUnit_span μ v]
      ring
    rw [hloc10]
    constructor
    · intro hc
      have hmul := FractionalIdeal.mul_mem_mul
        (FractionalIdeal.mem_spanSingleton_self (v.adicCompletionIntegers F)⁰
          (((t.localUnit μ v)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)) hc
      have hspan1 :
          FractionalIdeal.spanSingleton (v.adicCompletionIntegers F)⁰
            (((t.localUnit μ v)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
          FractionalIdeal.spanSingleton (v.adicCompletionIntegers F)⁰
            (t.localUnit μ v : v.adicCompletion F) = 1 := by
        rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
      rwa [← mul_assoc, hspan1, one_mul] at hmul
    · intro hc
      have hmul := FractionalIdeal.mul_mem_mul
        (FractionalIdeal.mem_spanSingleton_self (v.adicCompletionIntegers F)⁰
          (t.localUnit μ v : v.adicCompletion F)) hc
      have hval1 : (t.localUnit μ v : v.adicCompletion F) *
          (((t.localUnit μ v)⁻¹ : (v.adicCompletion F)ˣ) *
            algebraMap F (v.adicCompletion F) (α.1 1 0)) =
          algebraMap F (v.adicCompletion F) (α.1 1 0) := by
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      rwa [hval1] at hmul
  rw [mem_congruenceSubgroup_iff, mem_frac_one_iff_forall_completion F (α.1 0 0),
    mem_frac_one_iff_forall_completion F (α.1 1 1), h01_iff, h10_iff]
  constructor
  · rintro ⟨h00, h11, h01, h10, hdet⟩
    refine ⟨hdet, fun v ↦ ?_⟩
    rw [mem_localCongruenceSubgroup_iff, hconj v 0 0, hconj v 1 1, hconj v 0 1, hconj v 1 0,
      hdet_conj v]
    exact ⟨h00 v, h11 v, h01 v, h10 v, hdet_u hdet v⟩
  · rintro ⟨hdet, hv⟩
    refine ⟨fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_, hdet⟩
    · simpa [hconj v 0 0] using ((mem_localCongruenceSubgroup_iff F).mp (hv v)).1
    · simpa [hconj v 1 1] using ((mem_localCongruenceSubgroup_iff F).mp (hv v)).2.1
    · simpa [hconj v 0 1] using ((mem_localCongruenceSubgroup_iff F).mp (hv v)).2.2.1
    · simpa [hconj v 1 0] using ((mem_localCongruenceSubgroup_iff F).mp (hv v)).2.2.2.1

end GlobalCongruence

/-! ### 3. Hilbert Weights, Slash Operator, Cusp Forms, and Newforms -/

section ModularForms

/-- Multi-index weight $k = (k_v)_{v \mid \infty} \in \mathbb{Z}^{\Sigma_\infty(F)}$ of a Hilbert
modular form. -/
abbrev HilbertWeight (F : Type*) [Field F] := InfinitePlace F → ℤ

/-- Largest archimedean weight $k_0 = \max_{v \mid \infty} k_v$. -/
def maxWeight {F : Type*} [Field F] [NumberField F] (k : HilbertWeight F) : ℤ :=
  Finset.univ.sup' Finset.univ_nonempty k

theorem maxWeight_def {F : Type*} [Field F] [NumberField F] (k : HilbertWeight F) :
    maxWeight k = Finset.univ.sup' Finset.univ_nonempty k := rfl

/-- Parallel-parity condition $k_v \equiv k_w \pmod{2}$ for all infinite places $v, w$. -/
def IsParallelParity {F : Type*} [Field F] (k : HilbertWeight F) : Prop :=
  ∀ v w : InfinitePlace F, k v ≡ k w [ZMOD 2]

/-- Real field embedding $F \hookrightarrow \mathbb{R}$ attached to an infinite place $v$ of a
totally real number field. -/
def realEmbedding (F : Type*) [Field F] [NumberField.IsTotallyReal F]
    (v : InfinitePlace F) : F →+* ℝ :=
  InfinitePlace.embedding_of_isReal (NumberField.IsTotallyReal.isReal v)

theorem realEmbedding_def (F : Type*) [Field F] [NumberField.IsTotallyReal F]
    (v : InfinitePlace F) :
    realEmbedding F v =
      InfinitePlace.embedding_of_isReal (NumberField.IsTotallyReal.isReal v) := rfl

/-- Embedding $\mathrm{GL}_2(F) \to \mathrm{GL}_2(\mathbb{R})$ induced by the real place $v$. -/
def embedGL2 (F : Type*) [Field F] [NumberField.IsTotallyReal F]
    (v : InfinitePlace F) : GL (Fin 2) F →* GL (Fin 2) ℝ :=
  Units.map (RingHom.mapMatrix (realEmbedding F v)).toMonoidHom

@[simp, grind =]
theorem embedGL2_apply (F : Type*) [Field F] [NumberField.IsTotallyReal F]
    (v : InfinitePlace F) (g : GL (Fin 2) F) (i j : Fin 2) :
    (embedGL2 F v g).1 i j = realEmbedding F v (g.1 i j) := rfl

/-- Hilbert slash operator $(f \mathbin{\|_k} \alpha)(z) = \prod_{v \mid \infty}
(\det \alpha_v)^{k_v / 2} (c_v z_v + d_v)^{-k_v} f(\alpha \cdot z)$ on
$\mathbb{H}^{\Sigma_\infty(F)}$. -/
def hilbertSlash {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (f : (InfinitePlace F → ℍ) → ℂ) (k : HilbertWeight F) (α : GL (Fin 2) F)
    (z : InfinitePlace F → ℍ) : ℂ :=
  (∏ v : InfinitePlace F,
    (((realEmbedding F v α.det.1 : ℝ) ^ ((k v : ℝ) / 2) : ℝ) : ℂ) *
      (UpperHalfPlane.denom (embedGL2 F v α) (z v)) ^ (-k v)) *
    f (fun v ↦ embedGL2 F v α • z v)

theorem hilbertSlash_def {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (f : (InfinitePlace F → ℍ) → ℂ) (k : HilbertWeight F) (α : GL (Fin 2) F)
    (z : InfinitePlace F → ℍ) :
    hilbertSlash f k α z =
      (∏ v : InfinitePlace F,
        (((realEmbedding F v α.det.1 : ℝ) ^ ((k v : ℝ) / 2) : ℝ) : ℂ) *
          (UpperHalfPlane.denom (embedGL2 F v α) (z v)) ^ (-k v)) *
        f (fun v ↦ embedGL2 F v α • z v) := rfl

/-- Cocycle multiplicativity $(f \mathbin{\|_k} \alpha) \mathbin{\|_k} \beta =
f \mathbin{\|_k} (\alpha \beta)$ for totally positive matrices $\alpha, \beta \in
\mathrm{GL}_2^+(F)$. -/
theorem hilbertSlash_mul {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (f : (InfinitePlace F → ℍ) → ℂ) (k : HilbertWeight F) (α β : GL (Fin 2) F)
    (hα : NumberField.IsTotallyPositive α.det.1) (hβ : NumberField.IsTotallyPositive β.det.1) :
    hilbertSlash (hilbertSlash f k α) k β = hilbertSlash f k (α * β) := by
  funext z
  simp only [hilbertSlash, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hα_pos : 0 < realEmbedding F v α.det.1 :=
      isTotallyPositive_iff.mp hα v (NumberField.IsTotallyReal.isReal v)
    have hβ_pos : 0 < realEmbedding F v β.det.1 :=
      isTotallyPositive_iff.mp hβ v (NumberField.IsTotallyReal.isReal v)
    have hβ_det_pos : 0 < (embedGL2 F v β).det.val := by
      simpa [embedGL2, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two] using hβ_pos
    have hσ : UpperHalfPlane.σ (embedGL2 F v β) = ContinuousAlgEquiv.refl ℝ ℂ := by
      rw [UpperHalfPlane.σ, ite_eq_left hβ_det_pos]
    have hdenom : UpperHalfPlane.denom (embedGL2 F v (α * β)) (z v) =
        UpperHalfPlane.denom (embedGL2 F v α) ↑(embedGL2 F v β • z v) *
          UpperHalfPlane.denom (embedGL2 F v β) (z v) := by
      rw [map_mul, UpperHalfPlane.denom_cocycle_σ, hσ, ContinuousAlgEquiv.refl_apply]
    have hdet_mul : realEmbedding F v (α * β).det.1 =
        realEmbedding F v α.det.1 * realEmbedding F v β.det.1 := by simp
    rw [hdet_mul, Real.mul_rpow hα_pos.le hβ_pos.le, Complex.ofReal_mul, hdenom, mul_zpow]
    ring
  · congr 1
    funext v
    rw [map_mul, mul_smul]

/-- Complex trace pairing $\mathrm{Tr}(\xi z) = \sum_{v \mid \infty} \eta_v(\xi) z_v$ for
$\xi \in F$ and $z \in \mathbb{H}^{\Sigma_\infty(F)}$. -/
def hilbertTrace {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (ξ : F) (z : InfinitePlace F → ℍ) : ℂ :=
  ∑ v : InfinitePlace F, (realEmbedding F v ξ : ℂ) * (z v : ℂ)

theorem hilbertTrace_def {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (ξ : F) (z : InfinitePlace F → ℍ) :
    hilbertTrace ξ z = ∑ v : InfinitePlace F, (realEmbedding F v ξ : ℂ) * (z v : ℂ) := rfl

/-- Archimedean additive exponential $e(\mathrm{Tr}(\xi z)) = \exp(2\pi i \mathrm{Tr}(\xi z))$. -/
def hilbertAdditiveChar {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (ξ : F) (z : InfinitePlace F → ℍ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * hilbertTrace ξ z)

theorem hilbertAdditiveChar_def {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (ξ : F) (z : InfinitePlace F → ℍ) :
    hilbertAdditiveChar ξ z = Complex.exp (2 * Real.pi * Complex.I * hilbertTrace ξ z) := rfl

/-- Space $S_k(\Gamma_\mu(\mathfrak{n}))$ of holomorphic Hilbert cusp forms of weight $k$ and
level $\Gamma_\mu(\mathfrak{n})$ over a totally real number field $F$. -/
@[ext]
structure HilbertCuspForm {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {𝔫 : Ideal (𝓞 F)} (t : NarrowClassReps F 𝔫) (𝔪 : Ideal (𝓞 F))
    (k : HilbertWeight F) (μ : NarrowClassGroup F) where
  /-- Underlying complex-valued function on $\mathbb{H}^{\Sigma_\infty(F)}$. -/
  toFun : (InfinitePlace F → ℍ) → ℂ
  /-- Holomorphicity on the open product of upper half-planes. -/
  holomorphic : DifferentiableOn ℂ
    (fun w : InfinitePlace F → ℂ ↦
      if hw : ∀ v, 0 < (w v).im then toFun (fun v ↦ ⟨w v, hw v⟩) else 0)
    {w : InfinitePlace F → ℂ | ∀ v, 0 < (w v).im}
  /-- Slash-invariance under $\Gamma_\mu(\mathfrak{m})$. -/
  slash_invariant : ∀ α ∈ congruenceSubgroup F t 𝔪 μ, hilbertSlash toFun k α = toFun
  /-- Fourier coefficients $a_\mu(\xi)$ indexed by $\xi \in F$. -/
  fourierCoeff : F → ℂ
  /-- Support of the Fourier coefficients on totally positive elements of $\mathfrak{t}_\mu$. -/
  fourierCoeff_support : ∀ ξ : F, fourierCoeff ξ ≠ 0 →
    ξ ∈ t.fracIdeal μ ∧ NumberField.IsTotallyPositive ξ
  /-- Convergent Fourier expansion $f(z) = \sum_{\xi} a_\mu(\xi) e(\mathrm{Tr}(\xi z))$. -/
  hasSum_fourier : ∀ z : InfinitePlace F → ℍ,
    HasSum (fun ξ : F ↦ fourierCoeff ξ * hilbertAdditiveChar ξ z) (toFun z)
  /-- Fourier coefficients $a_\mu(\xi; \gamma)$ of $f \mathbin{\|_k} \gamma$ at each cusp
  $\gamma \in \mathrm{GL}_2^+(F)$. -/
  cuspFourierCoeff : ∀ γ : GL (Fin 2) F, NumberField.IsTotallyPositive γ.det.1 → F → ℂ
  /-- Compatibility of the cusp Fourier expansion at the identity matrix $\gamma = 1$ with
  `fourierCoeff`. -/
  cuspFourierCoeff_one : ∀ (h1 : NumberField.IsTotallyPositive (1 : GL (Fin 2) F).det.1),
    cuspFourierCoeff 1 h1 = fourierCoeff
  /-- Fractional-ideal lattice support and total positivity of cusp Fourier coefficients
  (vanishing of the constant term at every cusp $\gamma \in \mathrm{GL}_2^+(F)$). -/
  cuspFourierCoeff_support : ∀ (γ : GL (Fin 2) F)
    (hγ : NumberField.IsTotallyPositive γ.det.1),
    ∃ M : FractionalIdeal (𝓞 F)⁰ F,
      M ≠ 0 ∧
      ∀ ξ : F, cuspFourierCoeff γ hγ ξ ≠ 0 →
        ξ ∈ M⁻¹ * (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F)⁻¹ ∧
        NumberField.IsTotallyPositive ξ
  /-- Convergent Fourier expansion $(f \mathbin{\|_k} \gamma)(z) =
  \sum_{\xi} a_\mu(\xi; \gamma) e(\mathrm{Tr}(\xi z))$ at every cusp
  $\gamma \in \mathrm{GL}_2^+(F)$. -/
  hasSum_cuspFourier : ∀ (γ : GL (Fin 2) F)
    (hγ : NumberField.IsTotallyPositive γ.det.1) (z : InfinitePlace F → ℍ),
    HasSum (fun ξ : F ↦ cuspFourierCoeff γ hγ ξ * hilbertAdditiveChar ξ z)
      (hilbertSlash toFun k γ z)

instance {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {𝔫 : Ideal (𝓞 F)} {t : NarrowClassReps F 𝔫} {𝔪 : Ideal (𝓞 F)}
    {k : HilbertWeight F} {μ : NarrowClassGroup F} :
    CoeFun (HilbertCuspForm t 𝔪 k μ) (fun _ ↦ (InfinitePlace F → ℍ) → ℂ) where
  coe := HilbertCuspForm.toFun

/-- The zero Hilbert cusp form in $S_k(\Gamma_\mu(\mathfrak{m}))$. -/
def HilbertCuspForm.zero {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {𝔫 : Ideal (𝓞 F)} (t : NarrowClassReps F 𝔫) (𝔪 : Ideal (𝓞 F))
    (k : HilbertWeight F) (μ : NarrowClassGroup F) : HilbertCuspForm t 𝔪 k μ where
  toFun := fun _ ↦ 0
  holomorphic := by
    convert differentiableOn_const (0 : ℂ) using 1
    funext w; split_ifs <;> rfl
  slash_invariant := fun _ _ ↦ by funext z; simp [hilbertSlash]
  fourierCoeff := fun _ ↦ 0
  fourierCoeff_support := fun _ h ↦ absurd rfl h
  hasSum_fourier := fun _ ↦ by simp
  cuspFourierCoeff := fun _ _ _ ↦ 0
  cuspFourierCoeff_one := fun _ ↦ rfl
  cuspFourierCoeff_support := fun _ _ ↦ ⟨1, one_ne_zero, fun _ h ↦ absurd rfl h⟩
  hasSum_cuspFourier := fun _ _ _ ↦ by simp [hilbertSlash]

/-- Shimura's normalized Fourier coefficient
$c_\mu(\xi; f) = N(\mathfrak{t}_\mu)^{-k_0/2} a(\xi; f) \xi^{(k_0\mathbf{1}-k)/2}$ for $\xi \in F_+$
and $0$ otherwise. -/
def normFourierCoeff {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {𝔫 : Ideal (𝓞 F)} (t : NarrowClassReps F 𝔫) (k : HilbertWeight F)
    (μ : NarrowClassGroup F) (a : F → ℂ) (ξ : F) : ℂ := by
  classical
  exact if NumberField.IsTotallyPositive ξ then
    (((Ideal.absNorm (t.ideal μ) : ℝ) ^ (-(maxWeight k : ℝ) / 2) : ℝ) : ℂ) *
      a ξ *
      (∏ v : InfinitePlace F,
        (((realEmbedding F v ξ : ℝ) ^ (((maxWeight k - k v : ℤ) : ℝ) / 2) : ℝ) : ℂ))
  else 0

theorem normFourierCoeff_pos {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {𝔫 : Ideal (𝓞 F)} (t : NarrowClassReps F 𝔫) (k : HilbertWeight F)
    (μ : NarrowClassGroup F) (a : F → ℂ) {ξ : F}
    (hξ : NumberField.IsTotallyPositive ξ) :
    normFourierCoeff t k μ a ξ =
      (((Ideal.absNorm (t.ideal μ) : ℝ) ^ (-(maxWeight k : ℝ) / 2) : ℝ) : ℂ) *
        a ξ *
        (∏ v : InfinitePlace F,
          (((realEmbedding F v ξ : ℝ) ^ (((maxWeight k - k v : ℤ) : ℝ) / 2) : ℝ) : ℂ)) := by
  classical
  rw [normFourierCoeff, ite_eq_left_iff.mpr (fun h ↦ absurd hξ h)]

theorem normFourierCoeff_of_not_isTotallyPositive {F : Type*} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {𝔫 : Ideal (𝓞 F)} (t : NarrowClassReps F 𝔫)
    (k : HilbertWeight F) (μ : NarrowClassGroup F) (a : F → ℂ) {ξ : F}
    (hξ : ¬ NumberField.IsTotallyPositive ξ) :
    normFourierCoeff t k μ a ξ = 0 := by
  classical
  rw [normFourierCoeff, ite_eq_right_iff]
  exact fun h ↦ absurd h hξ

@[simp]
theorem normFourierCoeff_one_one {F : Type*} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {𝔫 : Ideal (𝓞 F)} (t : NarrowClassReps F 𝔫)
    (k : HilbertWeight F) (a : F → ℂ) :
    normFourierCoeff t k 1 a 1 = a 1 := by
  classical
  rw [normFourierCoeff, ite_eq_left_iff.mpr (fun h ↦ absurd isTotallyPositive_one h), t.ideal_one]
  simp

/-- Fourier coefficients $a_\mu(\xi; \sigma)$ of $f_\mu \mathbin{\|_k} \sigma$ at a cusp matrix
$\sigma \in \mathrm{GL}_2^+(F)$. -/
def cuspFourierCoeff {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {𝔫 : Ideal (𝓞 F)} {t : NarrowClassReps F 𝔫} {𝔪 : Ideal (𝓞 F)}
    {k : HilbertWeight F} {μ : NarrowClassGroup F}
    (g : HilbertCuspForm t 𝔪 k μ) (σ : GL (Fin 2) F)
    (hσ : NumberField.IsTotallyPositive σ.det.1) : F → ℂ :=
  g.cuspFourierCoeff σ hσ

theorem cuspFourierCoeff_def {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {𝔫 : Ideal (𝓞 F)} {t : NarrowClassReps F 𝔫} {𝔪 : Ideal (𝓞 F)}
    {k : HilbertWeight F} {μ : NarrowClassGroup F}
    (g : HilbertCuspForm t 𝔪 k μ) (σ : GL (Fin 2) F)
    (hσ : NumberField.IsTotallyPositive σ.det.1) :
    cuspFourierCoeff g σ hσ = g.cuspFourierCoeff σ hσ := rfl

theorem cuspFourierCoeff_support {F : Type*} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {𝔫 : Ideal (𝓞 F)} {t : NarrowClassReps F 𝔫}
    {𝔪 : Ideal (𝓞 F)} {k : HilbertWeight F} {μ : NarrowClassGroup F}
    (g : HilbertCuspForm t 𝔪 k μ) (σ : GL (Fin 2) F)
    (hσ : NumberField.IsTotallyPositive σ.det.1) {ξ : F}
    (hξ : cuspFourierCoeff g σ hσ ξ ≠ 0) :
    NumberField.IsTotallyPositive ξ :=
  ((g.cuspFourierCoeff_support σ hσ).choose_spec.2 ξ hξ).2

/-- Archimedean Borel matrix $g_z = \bigl(\begin{smallmatrix} y_v^{1/2} & x_v y_v^{-1/2} \\ 0 &
y_v^{-1/2} \end{smallmatrix}\bigr) \in \mathrm{GL}_2^+(F_\infty)$ sending $\mathbf{i}$ to $z$. -/
noncomputable def archBorelMatrix {F : Type*} [Field F] (z : InfinitePlace F → ℍ) :
    InfinitePlace F → GL (Fin 2) ℝ := fun v ↦
  let x : ℝ := (z v).re
  let sy : ℝ := Real.sqrt (z v).im
  have hsy : sy ≠ 0 := (Real.sqrt_pos.mpr (z v).im_pos).ne'
  Units.mk (Matrix.of ![![sy, x / sy], ![0, 1 / sy]]) (Matrix.of ![![1 / sy, -x / sy], ![0, sy]])
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hsy] <;> field_simp [hsy]; ring)
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hsy] <;> field_simp [hsy]; ring)

theorem archBorelMatrix_def {F : Type*} [Field F] (z : InfinitePlace F → ℍ)
    (v : InfinitePlace F) :
    (archBorelMatrix z v).1 =
      Matrix.of ![![Real.sqrt (z v).im, (z v).re / Real.sqrt (z v).im],
        ![0, 1 / Real.sqrt (z v).im]] := rfl

section CyclotomicCharacter

variable (F : Type*) [Field F] [NumberField F]

/-- The prime ideal of $\mathcal{O}_{\mathbb{Q}}$ lying below a non-archimedean place $v$ of $F$. -/
def basePrimeSpectrum (v : HeightOneSpectrum (𝓞 F)) : HeightOneSpectrum (𝓞 ℚ) where
  asIdeal := v.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 F))
  isPrime := Ideal.IsPrime.comap _
  ne_bot := by
    intro hbot
    have hmem : ((Ideal.absNorm v.asIdeal : ℤ) : 𝓞 ℚ) ∈
        v.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 F)) := by
      rw [Ideal.mem_comap, map_intCast, Int.cast_natCast]; exact Ideal.absNorm_mem v.asIdeal
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 : ((Ideal.absNorm v.asIdeal : ℤ) : ℚ) = 0 := by
      simpa using congrArg (algebraMap (𝓞 ℚ) ℚ) hmem
    exact Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_of_nonZeroDivisors
      ⟨v.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr v.ne_bot⟩) (Int.cast_eq_zero.mp h0)

@[simp]
lemma basePrimeSpectrum_asIdeal (v : HeightOneSpectrum (𝓞 F)) :
    (basePrimeSpectrum F v).asIdeal = v.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 F)) := rfl

instance basePrimeSpectrum_liesOver (v : HeightOneSpectrum (𝓞 F)) :
    v.asIdeal.LiesOver (basePrimeSpectrum F v).asIdeal := ⟨rfl⟩

/-- The rational prime $p \in \mathbb{N}$ below a non-archimedean place $v$ of $F$. -/
def residuePrime (v : HeightOneSpectrum (𝓞 F)) : Nat.Primes :=
  Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) (basePrimeSpectrum F v)

instance residuePrime_fact (v : HeightOneSpectrum (𝓞 F)) : Fact (residuePrime F v).1.Prime :=
  ⟨(residuePrime F v).2⟩

/-- Canonical embedding $\mathbb{Z}_p \to \mathcal{O}_v$ from the $p$-adic integers to the
completed integers of $F$ at $v \mid p$. -/
def padicIntToCompletionIntegers (v : HeightOneSpectrum (𝓞 F)) :
    ℤ_[(residuePrime F v).1] →+* v.adicCompletionIntegers F :=
  let v₀ := basePrimeSpectrum F v
  let f₀ : ℤ_[(residuePrime F v).1] →+* v₀.adicCompletionIntegers ℚ :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv
      (R := 𝓞 ℚ) v₀).symm.toRingEquiv.toRingHom
  let φ₀ := v₀.completionAlgHom v
  let g₀ : v₀.adicCompletionIntegers ℚ →+* v.adicCompletion F :=
    { toFun := fun x ↦ φ₀ x.1, map_one' := by simp, map_mul' := fun _ _ ↦ by simp,
      map_zero' := by simp, map_add' := fun _ _ ↦ by simp }
  RingHom.codRestrict (g₀.comp f₀) (v.adicCompletionIntegers F) fun x ↦ by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v]
    have hx1 : (f₀ x : v₀.adicCompletion ℚ) ≤ᵥ (1 : v₀.adicCompletion ℚ) := by
      change Valued.v (f₀ x : v₀.adicCompletion ℚ) ≤ Valued.v (1 : v₀.adicCompletion ℚ)
      rw [Valuation.map_one]; exact (f₀ x).2
    have hv := (@HeightOneSpectrum.completionAlgHom_vle_iff_vle
      ℚ _ _ F _ _ _ v₀ v _ (f₀ x : v₀.adicCompletion ℚ) 1).mpr hx1
    change Valued.v ((g₀.comp f₀) x) ≤ Valued.v (v₀.completionAlgHom v 1) at hv
    rwa [map_one, Valuation.map_one] at hv

/-- Local $v$-component $\alpha_{\tau, v} \in \mathcal{O}_v^\times$ of the cyclotomic character of
$\tau \in \mathrm{Aut}(\mathbb{C}/\mathbb{Q})$. -/
def localCyclotomicUnit (v : HeightOneSpectrum (𝓞 F)) (τ : ℂ ≃ₐ[ℚ] ℂ) :
    (v.adicCompletionIntegers F)ˣ :=
  Units.map (padicIntToCompletionIntegers F v).toMonoidHom
    (cyclotomicCharacter ℂ (residuePrime F v).1 τ.toRingEquiv)

@[simp]
lemma localCyclotomicUnit_apply (v : HeightOneSpectrum (𝓞 F)) (τ : ℂ ≃ₐ[ℚ] ℂ) :
    (localCyclotomicUnit F v τ : v.adicCompletionIntegers F) =
      padicIntToCompletionIntegers F v (cyclotomicCharacter ℂ (residuePrime F v).1 τ.toRingEquiv) :=
  rfl

end CyclotomicCharacter

/-- Normalized cuspidal Hilbert newform $\mathbf{f} = (f_\mu)_{\mu \in \mathrm{Cl}^+(F)}$ of
weight $k$ and level $\mathfrak{n}$ with $a_1(1; \mathbf{f}) = 1$, Shimura Hecke eigenform and
newform properties, global Whittaker functional unfolding, Euler product decomposition into
normalized local Whittaker newforms $W_v^\circ$, and Galois equivariance. -/
structure HilbertNewform {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {𝔫 : Ideal (𝓞 F)} (t : NarrowClassReps F 𝔫) (k : HilbertWeight F) where
  /-- Component cusp form $f_\mu \in S_k(\Gamma_\mu(\mathfrak{n}))$ for each narrow class $\mu$. -/
  components : ∀ μ : NarrowClassGroup F, HilbertCuspForm t 𝔫 k μ
  /-- Normalization $a_1(1; \mathbf{f}) = 1$. -/
  fourierCoeff_one_one : (components 1).fourierCoeff 1 = 1
  /-- Hecke eigenvalue $\lambda(\mathfrak{m})$ attached to integral ideals $\mathfrak{m}$. -/
  heckeEigenvalue : Ideal (𝓞 F) → ℂ
  /-- Primitive Hecke eigenform and newform property at level $\mathfrak{n}$
  (Shimura, *Duke Math. J.* 45 (1978), Section 2). -/
  isNewform :
    let heckeAt {𝔪 : Ideal (𝓞 F)} (g : ∀ μ : NarrowClassGroup F, HilbertCuspForm t 𝔪 k μ) : Prop :=
      ∀ (𝔭 : HeightOneSpectrum (𝓞 F)), ¬ 𝔭.asIdeal ∣ 𝔫 →
        ∀ (μ : NarrowClassGroup F) (ξ π₁ π₂ : F),
          NumberField.IsTotallyPositive π₁ → NumberField.IsTotallyPositive π₂ →
          ξ ∈ t.fracIdeal μ →
          let pClass : NarrowClassGroup F :=
            NarrowClassGroup.mk0 ⟨𝔭.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr 𝔭.ne_bot⟩
          FractionalIdeal.spanSingleton (𝓞 F)⁰ π₁ =
            (𝔭.asIdeal : FractionalIdeal (𝓞 F)⁰ F) * (t.fracIdeal μ)⁻¹ *
              t.fracIdeal (μ * pClass⁻¹) →
          FractionalIdeal.spanSingleton (𝓞 F)⁰ π₂ =
            (𝔭.asIdeal : FractionalIdeal (𝓞 F)⁰ F) * t.fracIdeal μ *
              (t.fracIdeal (μ * pClass))⁻¹ →
          normFourierCoeff t k μ (g μ).fourierCoeff ξ * heckeEigenvalue 𝔭.asIdeal =
            normFourierCoeff t k (μ * pClass⁻¹) (g (μ * pClass⁻¹)).fourierCoeff (π₁ * ξ) +
              ((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (maxWeight k - 1)) *
                normFourierCoeff t k (μ * pClass) (g (μ * pClass)).fourierCoeff (ξ / π₂)
    heckeEigenvalue ⊤ = 1 ∧
    (∀ (𝔪 : Ideal (𝓞 F)), 𝔪 ≠ ⊥ → ∀ (μ : NarrowClassGroup F) (ξ : F),
      NumberField.IsTotallyPositive ξ →
      FractionalIdeal.spanSingleton (𝓞 F)⁰ ξ =
        (𝔪 : FractionalIdeal (𝓞 F)⁰ F) * t.fracIdeal μ →
      normFourierCoeff t k μ (components μ).fourierCoeff ξ = heckeEigenvalue 𝔪) ∧
    heckeAt components ∧
    (∀ (𝔪 : Ideal (𝓞 F)), 𝔪 ∣ 𝔫 → 𝔪 ≠ 𝔫 →
      ∀ (g : ∀ μ : NarrowClassGroup F, HilbertCuspForm t 𝔪 k μ),
        heckeAt g → ∀ μ, (g μ).toFun = 0)
  /-- Global Whittaker functional $W_{\mathbf{f}}(g_\infty, g_{\mathrm{fin}})$ attached to the
  adelic newform $\phi_{\mathbf{f}}$. -/
  globalWhittaker :
    (InfinitePlace F → GL (Fin 2) ℝ) →
    (∀ v : HeightOneSpectrum (𝓞 F), GL (Fin 2) (v.adicCompletion F)) → ℂ
  /-- Global Whittaker unfolding over $\mathbb{A}_F/F = F_\infty/M \times \prod_{v<\infty} M_v$
  for any fractional ideal $M \neq 0$ whose local unipotent subgroup is absorbed into
  $K_v(\mathfrak{n}_v)$ after conjugation by $\sigma_v^{-1} x_{\mu, v}$. -/
  globalWhittaker_unfolding :
    ∀ (μ : NarrowClassGroup F) (σ : GL (Fin 2) F)
      (_hσ_mem : σ ∈ congruenceSubgroup F t ⊤ μ)
      (hσ : NumberField.IsTotallyPositive σ.det.1)
      (M : FractionalIdeal (𝓞 F)⁰ F),
      M ≠ 0 →
      (∀ (v : HeightOneSpectrum (𝓞 F)) (m : v.adicCompletion F),
        m ∈ Submodule.span (v.adicCompletionIntegers F)
          ((algebraMap F (v.adicCompletion F)) '' (M : Set F)) →
        let xμv : GL (Fin 2) (v.adicCompletion F) := diagonalGL 1 (t.localUnit μ v)
        let σv : GL (Fin 2) (v.adicCompletion F) := embedGL2Completion F v σ
        let nm : GL (Fin 2) (v.adicCompletion F) :=
          Units.mk (Matrix.of ![![1, m], ![0, 1]]) (Matrix.of ![![1, -m], ![0, 1]])
            (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
            (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
        (xμv⁻¹ * σv) * nm * (σv⁻¹ * xμv) ∈ localCongruenceSubgroup F 𝔫 v) →
      ∀ {ξ : F} (hξ0 : ξ ≠ 0) (z : InfinitePlace F → ℍ),
        globalWhittaker
          (fun v ↦ diagonalGL (Units.mk0 (realEmbedding F v ξ)
            ((map_ne_zero_iff _ (realEmbedding F v).injective).mpr hξ0)) 1 *
            archBorelMatrix z v)
          (fun v ↦
            diagonalGL (Units.mk0 (algebraMap F (v.adicCompletion F) ξ)
              ((algebraMap F (v.adicCompletion F)).injective.ne hξ0)) 1 *
              (embedGL2Completion F v σ)⁻¹ * diagonalGL 1 (t.localUnit μ v)) =
          (∏ v : InfinitePlace F, (((z v).im : ℝ) ^ ((k v : ℝ) / 2) : ℝ) : ℂ) *
            cuspFourierCoeff (components μ) σ hσ ξ *
            hilbertAdditiveChar ξ z *
            by classical exact
              if ξ ∈ M⁻¹ * (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F)⁻¹ then 1 else 0
  /-- Local normalized Whittaker newform $W_v^\circ : \mathrm{GL}_2(F_v) \to \mathbb{C}$ at each
  finite place $v$. -/
  localWhittaker : ∀ v : HeightOneSpectrum (𝓞 F), GL (Fin 2) (v.adicCompletion F) → ℂ
  /-- Right $K_v(\mathfrak{n}_v)$-invariance of the local Whittaker newform $W_v^\circ$. -/
  localWhittaker_right_invariant :
    ∀ (v : HeightOneSpectrum (𝓞 F)) (g u : GL (Fin 2) (v.adicCompletion F)),
      u ∈ localCongruenceSubgroup F 𝔫 v → localWhittaker v (g * u) = localWhittaker v g
  /-- Normalization $W_v^\circ(1) = 1$ at every finite place $v$. -/
  localWhittaker_one : ∀ v : HeightOneSpectrum (𝓞 F), localWhittaker v 1 = 1
  /-- Unramified spherical support: for fixed $\mu, \sigma, \xi \ne 0$, $W_v^\circ(a(\xi)
  \sigma_v^{-1} x_{\mu, v}) = 1$ for almost all finite places $v$. -/
  eventually_localWhittaker_eq_one :
    ∀ (μ : NarrowClassGroup F) (σ : GL (Fin 2) F) {ξ : F} (hξ : ξ ≠ 0),
      ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
        localWhittaker v
          (diagonalGL (Units.mk0 (algebraMap F (v.adicCompletion F) ξ)
            ((algebraMap F (v.adicCompletion F)).injective.ne hξ)) 1 *
            (embedGL2Completion F v σ)⁻¹ * diagonalGL 1 (t.localUnit μ v)) = 1
  /-- Restricted Euler product decomposition of the global Whittaker functional into
  archimedean and finite-place Whittaker newforms up to a global constant $C \in \mathbb{C}$. -/
  globalWhittaker_euler_prod :
    ∃ C : ℂ, ∀ {ξ : F} (hξ : NumberField.IsTotallyPositive ξ) (z : InfinitePlace F → ℍ)
      (gfin : ∀ v : HeightOneSpectrum (𝓞 F), GL (Fin 2) (v.adicCompletion F)),
      have hξ0 : ξ ≠ 0 := by
        obtain ⟨v₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
        intro h0
        have hpos := isTotallyPositive_iff.mp hξ v₀ (NumberField.IsTotallyReal.isReal v₀)
        rw [h0, map_zero] at hpos
        exact lt_irrefl 0 hpos
      globalWhittaker
        (fun v ↦ diagonalGL (Units.mk0 (realEmbedding F v ξ)
          ((map_ne_zero_iff _ (realEmbedding F v).injective).mpr hξ0)) 1 *
          archBorelMatrix z v)
        (fun v ↦ diagonalGL (Units.mk0 (algebraMap F (v.adicCompletion F) ξ)
          ((algebraMap F (v.adicCompletion F)).injective.ne hξ0)) 1 * gfin v) =
      C *
        (∏ v : InfinitePlace F,
          Complex.exp (2 * Real.pi * Complex.I * (realEmbedding F v ξ : ℂ) * (z v : ℂ)) *
            (((realEmbedding F v ξ * (z v).im : ℝ) ^ ((k v : ℝ) / 2) : ℝ) : ℂ)) *
        ∏ᶠ v : HeightOneSpectrum (𝓞 F),
          localWhittaker v
            (diagonalGL (Units.mk0 (algebraMap F (v.adicCompletion F) ξ)
              ((algebraMap F (v.adicCompletion F)).injective.ne hξ0)) 1 * gfin v)
  /-- Galois equivariance of twisted local Whittaker newforms under automorphisms
  $\tau \in \mathrm{Aut}(\mathbb{C}/\mathbb{Q})$ fixing all coefficients $c_\nu(\eta; f_\nu)$. -/
  galois_whittaker_equivariant :
    ∀ (τ : ℂ ≃ₐ[ℚ] ℂ),
      (∀ (ν : NarrowClassGroup F) (η : F),
        τ (normFourierCoeff t k ν (components ν).fourierCoeff η) =
          normFourierCoeff t k ν (components ν).fourierCoeff η) →
      ∀ (v : HeightOneSpectrum (𝓞 F)) (g : GL (Fin 2) (v.adicCompletion F)),
      let ατF : (v.adicCompletion F)ˣ :=
        Units.map (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)).toMonoidHom
          (localCyclotomicUnit F v τ)
      τ (localWhittaker v g) *
        τ (((‖g.det.1‖ : ℝ) ^ ((maxWeight k : ℝ) / 2) : ℝ) : ℂ) =
        localWhittaker v (diagonalGL ατF 1 * g) *
          (((‖g.det.1‖ : ℝ) ^ ((maxWeight k : ℝ) / 2) : ℝ) : ℂ)

/-- Hecke / Fourier coefficient field $\mathbb{Q}(\mathbf{f}) \subseteq \mathbb{C}$ generated by
all normalized Fourier coefficients $c_\mu(\xi; f_\mu)$. -/
def hilbertCoeffField {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {𝔫 : Ideal (𝓞 F)} {t : NarrowClassReps F 𝔫} {k : HilbertWeight F}
    (f : HilbertNewform t k) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {z : ℂ | ∃ (μ : NarrowClassGroup F) (ξ : F),
    z = normFourierCoeff t k μ (f.components μ).fourierCoeff ξ}

/-- Cusp coefficient field $\mathbb{Q}(\mathbf{f}, \mu, \sigma) \subseteq \mathbb{C}$ generated
by all normalized Fourier coefficients $c_\mu(\xi; f_\mu \mathbin{\|_k} \sigma)$. -/
def hilbertCuspCoeffField {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {𝔫 : Ideal (𝓞 F)} {t : NarrowClassReps F 𝔫} {k : HilbertWeight F}
    (f : HilbertNewform t k) (μ : NarrowClassGroup F) (σ : GL (Fin 2) F)
    (hσ : NumberField.IsTotallyPositive σ.det.1) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {z : ℂ | ∃ ξ : F,
    z = normFourierCoeff t k μ (cuspFourierCoeff (f.components μ) σ hσ) ξ}

theorem hilbertCuspCoeffField_def {F : Type*} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {𝔫 : Ideal (𝓞 F)} {t : NarrowClassReps F 𝔫}
    {k : HilbertWeight F} (f : HilbertNewform t k) (μ : NarrowClassGroup F)
    (σ : GL (Fin 2) F) (hσ : NumberField.IsTotallyPositive σ.det.1) :
    hilbertCuspCoeffField f μ σ hσ = IntermediateField.adjoin ℚ
      {z : ℂ | ∃ ξ : F, z = normFourierCoeff t k μ (cuspFourierCoeff (f.components μ) σ hσ) ξ} :=
  rfl

end ModularForms

end HilbertModular
