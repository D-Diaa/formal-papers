module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_1.LocalTamagawa
public import PaperLib.NumberTheory.LocalField.FourierPlancherel
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.RingTheory.DedekindDomain.Different
public import TauCeti.NumberTheory.NumberField.Global.Places.Completion
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Completion
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove

import Mathlib.Analysis.Complex.Basic
import TauCeti.Algebra.Group.AddChar
import TauCeti.NumberTheory.LocalField.Different.Trace
import TauCeti.NumberTheory.LocalField.Norm.Basic
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.InfinitePlace.Trace
import TauCeti.NumberTheory.NumberField.LocalGlobal.Different.Exponent
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic

/-!
# Standard Local Additive Characters of a Number Field

Constructs the canonical unitary additive characters $\psi_v : F_v \to \mathbb{C}^\times$ at every
place $v$ of a number field $F$, determines their exact non-Archimedean conductors via the
different ideal, and proves global triviality of the product character on $F$.

## Main declarations

* `ratLocalStdAddChar`, `ratLocalStdAddChar_eq_one_iff`,
  `fourierChar_neg_mul_finprod_ratLocalStdAddChar`: character on $\mathbb{Q}_p$ and global law.
* `localInfiniteStdAddChar`, `localInfiniteStdAddChar_apply`,
  `localInfiniteStdAddChar_eq_of_ringEquiv_complex`,
  `prod_localInfiniteStdAddChar_algebraMap`: Archimedean character on $F_w$.
* `localFiniteStdAddChar`, `localFiniteStdAddChar_apply`,
  `localFiniteStdAddChar_eq_one_of_mem_valuationBall`,
  `exists_mem_valuationBall_localFiniteStdAddChar_ne_one`,
  `forall_mem_integers_localFiniteStdAddChar_mul_eq_one_iff`,
  `prod_localFiniteStdAddChar_over_ratPlace`,
  `prod_localInfiniteStdAddChar_mul_finprod_localFiniteStdAddChar`: non-Archimedean character on
  $F_v$, exact different-ideal conductor, and global triviality on $F$.
* `localStdAddChar`, `isSmoothUnitaryAddChar_localStdAddChar`: unified placewise character.

## References

* J. T. Tate, *Fourier analysis in number fields, and Hecke's zeta-functions*, in Cassels–Fröhlich.
* D. Ramakrishnan and R. J. Valenza, *Fourier Analysis on Number Fields*, Chapters 5 and 7.
-/

public section

open Filter IsDedekindDomain NumberField Set TauCeti TauCeti.GlobalNumberFields Topology
  ValuativeRel
open scoped AdicCompletionExtension BigOperators NumberField NumberField.AdelicTamagawa Pointwise
  WithZero

namespace NumberField.AdelicTamagawa

section Helpers
private lemma continuous_of_isOpen_eq_one {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] (ψ : AddChar G ℂ) {U : Set G} (hU : IsOpen U) (h0 : (0 : G) ∈ U)
    (hψ : ∀ x ∈ U, ψ x = 1) : Continuous ψ := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have heq : ψ =ᶠ[𝓝 x] fun _ ↦ ψ x := by
    filter_upwards [(hU.vadd x).mem_nhds ⟨0, h0, by simp⟩] with y hy
    rcases hy with ⟨u, hu, rfl⟩; dsimp only; rw [vadd_eq_add, ψ.map_add_eq_mul, hψ u hu, mul_one]
  exact continuousAt_const.congr heq.symm

private noncomputable def fourierCharComplex : AddChar ℝ ℂ where
  toFun r := (Real.fourierChar r : ℂ)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [Real.fourierChar.map_add_eq_mul, Circle.coe_mul]

private lemma fourierChar_coe_eq_one_iff (r : ℝ) :
    (Real.fourierChar r : ℂ) = 1 ↔ ∃ n : ℤ, (n : ℝ) = r := by
  rw [Real.fourierChar_apply, Complex.exp_eq_one_iff]
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, ?_⟩, fun ⟨n, hn⟩ ↦ ⟨n, by subst hn; push_cast; ring⟩⟩
  have hmul : (r : ℂ) * (2 * Real.pi * Complex.I) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast at hn; linear_combination hn
  exact_mod_cast (mul_right_cancel₀ h2pi hmul).symm

private lemma fourierChar_intCast_coe (n : ℤ) : (Real.fourierChar (n : ℝ) : ℂ) = 1 :=
  (fourierChar_coe_eq_one_iff (n : ℝ)).mpr ⟨n, rfl⟩

private lemma fourierChar_half_ne_one : (Real.fourierChar (2⁻¹ : ℝ) : ℂ) ≠ 1 := by
  rw [Real.fourierChar_apply, show (↑(2 * Real.pi * (2⁻¹ : ℝ)) * Complex.I : ℂ) =
    Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]; norm_num
end Helpers

/-! ### Standard Non-Archimedean Additive Character on $\mathbb{Q}_p$ -/

section RationalLocalCharacter
private lemma algebraMap_rat_eq_adic (p : HeightOneSpectrum (𝓞 ℚ)) (q : ℚ) :
    algebraMap ℚ (p.adicCompletion ℚ) q = @algebraMap ℚ (p.adicCompletion ℚ) _ _
      (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ p) q :=
  congrArg (fun f : ℚ →+* p.adicCompletion ℚ ↦ f q) (Subsingleton.elim _ _)

private lemma valued_algebraMap_rat (p : HeightOneSpectrum (𝓞 ℚ)) (q : ℚ) :
    Valued.v (algebraMap ℚ (p.adicCompletion ℚ) q) = p.valuation ℚ q := by
  rw [algebraMap_rat_eq_adic]; exact p.valuedAdicCompletion_eq_valuation' q

private lemma rat_exists_approx (p : HeightOneSpectrum (𝓞 ℚ)) (x : p.adicCompletion ℚ) :
    ∃ q : ℚ, x - algebraMap ℚ (p.adicCompletion ℚ) q ∈ p.adicCompletionIntegers ℚ ∧
      ∀ p' ≠ p, algebraMap ℚ (p'.adicCompletion ℚ) q ∈ p'.adicCompletionIntegers ℚ := by
  classical
  let a : FiniteAdeleRing (𝓞 ℚ) ℚ :=
    ⟨fun p' ↦ if h : p' = p then h ▸ x else 0, Filter.eventually_cofinite.mpr <|
      (Set.finite_singleton p).subset fun p' hp' ↦ by
        by_contra hne; have hne' : p' ≠ p := hne; exact hp' (by simp [hne'])⟩
  obtain ⟨q, hq⟩ := FiniteAdeleRing.exists_forall_sub_algebraMap_mem_adicCompletionIntegers a
  refine ⟨q, ?_, fun p' hp' ↦ ?_⟩
  · have hp := hq p; rw [← algebraMap_rat_eq_adic] at hp
    change (if h : p = p then h ▸ x else 0) - _ ∈ _ at hp; simpa using hp
  · have hp := hq p'; rw [← algebraMap_rat_eq_adic] at hp
    change (if h : p' = p then h ▸ x else 0) - _ ∈ _ at hp
    rw [dite_eq_right fun h ↦ absurd h hp', zero_sub] at hp; simpa using neg_mem hp

private lemma rat_exists_intCast_of_forall_mem_integers {q : ℚ}
    (hq : ∀ p : HeightOneSpectrum (𝓞 ℚ),
      algebraMap ℚ (p.adicCompletion ℚ) q ∈ p.adicCompletionIntegers ℚ) :
    ∃ n : ℤ, (n : ℚ) = q := by
  obtain ⟨z, hz⟩ := (forall_normalizedAbsValue_inl_le_one_iff q).mp fun p ↦ by
    rw [normalizedAbsValue_inl_le_one_iff]
    have hp := hq p; rwa [HeightOneSpectrum.mem_adicCompletionIntegers, valued_algebraMap_rat] at hp
  refine ⟨Rat.ringOfIntegersEquiv z, ?_⟩
  rw [← Rat.ringOfIntegersEquiv_symm_apply_coe, Rat.ringOfIntegersEquiv.symm_apply_apply]; exact hz

private lemma rat_algebraMap_intCast_mem_integers (p : HeightOneSpectrum (𝓞 ℚ)) (n : ℤ) :
    algebraMap ℚ (p.adicCompletion ℚ) (n : ℚ) ∈ p.adicCompletionIntegers ℚ := by
  rw [← Rat.ringOfIntegersEquiv_symm_apply_coe n, algebraMap_rat_eq_adic]
  exact p.coe_mem_adicCompletionIntegers (K := ℚ) (Rat.ringOfIntegersEquiv.symm n)

private lemma rat_fourierChar_eq_of_approx (p : HeightOneSpectrum (𝓞 ℚ)) {x : p.adicCompletion ℚ}
    {q₁ q₂ : ℚ}
    (h1p : x - algebraMap ℚ (p.adicCompletion ℚ) q₁ ∈ p.adicCompletionIntegers ℚ)
    (h1ne : ∀ p' ≠ p, algebraMap ℚ (p'.adicCompletion ℚ) q₁ ∈ p'.adicCompletionIntegers ℚ)
    (h2p : x - algebraMap ℚ (p.adicCompletion ℚ) q₂ ∈ p.adicCompletionIntegers ℚ)
    (h2ne : ∀ p' ≠ p, algebraMap ℚ (p'.adicCompletion ℚ) q₂ ∈ p'.adicCompletionIntegers ℚ) :
    (Real.fourierChar (q₁ : ℝ) : ℂ) = (Real.fourierChar (q₂ : ℝ) : ℂ) := by
  obtain ⟨n, hn⟩ := rat_exists_intCast_of_forall_mem_integers (q := q₁ - q₂) fun p' ↦ by
    by_cases h : p' = p
    · subst h; convert sub_mem h2p h1p using 1; rw [map_sub]; abel
    · rw [map_sub]; exact sub_mem (h1ne p' h) (h2ne p' h)
  rw [show (q₁ : ℝ) = (q₂ : ℝ) + (n : ℝ) by exact_mod_cast (show q₁ = q₂ + (n : ℚ) by linarith),
    Real.fourierChar.map_add_eq_mul, Circle.coe_mul, fourierChar_intCast_coe, mul_one]

section RatPlace
variable (p : HeightOneSpectrum (𝓞 ℚ))

/-- The standard non-Archimedean additive character $\psi_p : \mathbb{Q}_p \to \mathbb{C}^\times$,
sending $x \in \mathbb{Q}_p$ to $e^{2\pi i q}$ for any $q \in \mathbb{Q}$ with
$x - q \in \mathbb{Z}_p$ and $q \in \mathbb{Z}_{p'}$ for all $p' \ne p$. -/
noncomputable def ratLocalStdAddChar : AddChar (p.adicCompletion ℚ) ℂ where
  toFun x := (Real.fourierChar ((rat_exists_approx p x).choose : ℝ) : ℂ)
  map_zero_eq_one' := by
    have h0 := (rat_exists_approx p 0).choose_spec
    simpa using rat_fourierChar_eq_of_approx p h0.1 h0.2 (q₂ := 0) (by simp) fun _ _ ↦ by simp
  map_add_eq_mul' x y := by
    have hx := (rat_exists_approx p x).choose_spec; have hy := (rat_exists_approx p y).choose_spec
    have hxy := (rat_exists_approx p (x + y)).choose_spec
    rw [rat_fourierChar_eq_of_approx p hxy.1 hxy.2
      (q₂ := (rat_exists_approx p x).choose + (rat_exists_approx p y).choose)
      (by convert add_mem hx.1 hy.1 using 1; rw [map_add]; abel)
      (fun p' h ↦ by rw [map_add]; exact add_mem (hx.2 p' h) (hy.2 p' h)),
      Rat.cast_add, Real.fourierChar.map_add_eq_mul, Circle.coe_mul]

/-- Characterization of `ratLocalStdAddChar p x` via any rational approximation $q \in \mathbb{Q}$
agreeing with $x$ modulo $\mathbb{Z}_p$ and integral at all primes $p' \ne p$. -/
theorem ratLocalStdAddChar_eq_fourierChar {x : p.adicCompletion ℚ} {q : ℚ}
    (hp : x - algebraMap ℚ (p.adicCompletion ℚ) q ∈ p.adicCompletionIntegers ℚ)
    (hne : ∀ p' ≠ p, algebraMap ℚ (p'.adicCompletion ℚ) q ∈ p'.adicCompletionIntegers ℚ) :
    ratLocalStdAddChar p x = (Real.fourierChar (q : ℝ) : ℂ) :=
  rat_fourierChar_eq_of_approx p (rat_exists_approx p x).choose_spec.1
    (rat_exists_approx p x).choose_spec.2 hp hne

/-- $\psi_p$ is trivial at $x \in \mathbb{Q}_p$ iff $x \in \mathbb{Z}_p$. -/
theorem ratLocalStdAddChar_eq_one_iff (x : p.adicCompletion ℚ) :
    ratLocalStdAddChar p x = 1 ↔ x ∈ p.adicCompletionIntegers ℚ := by
  refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
  · have hspec := (rat_exists_approx p x).choose_spec
    rw [ratLocalStdAddChar_eq_fourierChar p hspec.1 hspec.2, fourierChar_coe_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have hq : (rat_exists_approx p x).choose = (n : ℚ) := by exact_mod_cast hn.symm
    have hmem := add_mem hspec.1 (hq ▸ rat_algebraMap_intCast_mem_integers p n)
    rwa [sub_add_cancel] at hmem
  · simpa using ratLocalStdAddChar_eq_fourierChar p (x := x) (q := 0) (by simpa using hx)
      fun _ _ ↦ by simp

/-- $\psi_p$ equals $1$ on $\mathbb{Z}_p$. -/
theorem ratLocalStdAddChar_eq_one_of_mem_integers {x : p.adicCompletion ℚ}
    (hx : x ∈ p.adicCompletionIntegers ℚ) : ratLocalStdAddChar p x = 1 :=
  (ratLocalStdAddChar_eq_one_iff p x).mpr hx

@[simp] theorem norm_ratLocalStdAddChar (x : p.adicCompletion ℚ) :
    ‖ratLocalStdAddChar p x‖ = 1 := Circle.norm_coe _

/-- The standard rational additive character $\psi_p$ is continuous (locally constant). -/
@[continuity, fun_prop] theorem continuous_ratLocalStdAddChar : Continuous (ratLocalStdAddChar p) :=
  continuous_of_isOpen_eq_one (ratLocalStdAddChar p)
    (Valued.isOpen_valuationSubring (p.adicCompletion ℚ)) (zero_mem _)
    fun _ hx ↦ ratLocalStdAddChar_eq_one_of_mem_integers p hx

/-- The standard rational character $\psi_p$ is a smooth nontrivial unitary additive character. -/
theorem isSmoothUnitaryAddChar_ratLocalStdAddChar :
    IsSmoothUnitaryAddChar (ratLocalStdAddChar p) := by
  refine ⟨continuous_ratLocalStdAddChar p, norm_ratLocalStdAddChar p, ?_⟩
  obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot p.ne_bot
  refine ⟨algebraMap ℚ (p.adicCompletion ℚ) (algebraMap (𝓞 ℚ) ℚ a)⁻¹, ?_⟩
  rw [ne_eq, ratLocalStdAddChar_eq_one_iff, HeightOneSpectrum.mem_adicCompletionIntegers,
    valued_algebraMap_rat, map_inv₀, HeightOneSpectrum.valuation_of_algebraMap]
  exact not_le.mpr ((one_lt_inv₀ (zero_lt_iff.mpr (p.intValuation_ne_zero a ha_ne))).mpr
    ((p.intValuation_lt_one_iff_mem a).mpr ha_mem))
end RatPlace

/-- For every $q \in \mathbb{Q}$, $\psi_p(q) = 1$ for all but finitely many finite places $p$. -/
theorem eventually_ratLocalStdAddChar_algebraMap_eq_one (q : ℚ) :
    ∀ᶠ p : HeightOneSpectrum (𝓞 ℚ) in Filter.cofinite,
      ratLocalStdAddChar p (algebraMap ℚ (p.adicCompletion ℚ) q) = 1 := by
  filter_upwards [FiniteAdeleRing.cofinite_mem_adicCompletionIntegers
    (algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) q)] with p hp
  rw [FiniteAdeleRing.algebraMap_apply] at hp
  change @algebraMap ℚ (p.adicCompletion ℚ) _ _
    (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ p) q ∈ p.adicCompletionIntegers ℚ at hp
  rw [← algebraMap_rat_eq_adic] at hp; exact ratLocalStdAddChar_eq_one_of_mem_integers p hp

/-- **Global triviality on $\mathbb{Q}$**: $e^{-2\pi i q} \prod_p \psi_p(q) = 1$. -/
theorem fourierChar_neg_mul_finprod_ratLocalStdAddChar (q : ℚ) :
    (Real.fourierChar (-(q : ℝ)) : ℂ) *
      ∏ᶠ p : HeightOneSpectrum (𝓞 ℚ),
        ratLocalStdAddChar p (algebraMap ℚ (p.adicCompletion ℚ) q) = 1 := by
  classical
  have hfin : (Function.mulSupport fun p : HeightOneSpectrum (𝓞 ℚ) ↦
      ratLocalStdAddChar p (algebraMap ℚ (p.adicCompletion ℚ) q)).Finite :=
    eventually_ratLocalStdAddChar_algebraMap_eq_one q
  let S := hfin.toFinset
  let qp := fun p : HeightOneSpectrum (𝓞 ℚ) ↦
    (rat_exists_approx p (algebraMap ℚ (p.adicCompletion ℚ) q)).choose
  have hqp := fun p ↦ (rat_exists_approx p (algebraMap ℚ (p.adicCompletion ℚ) q)).choose_spec
  obtain ⟨n, hn⟩ := rat_exists_intCast_of_forall_mem_integers (q := q - ∑ p ∈ S, qp p) fun p₀ ↦ by
    by_cases hp₀ : p₀ ∈ S
    · rw [show q - ∑ p ∈ S, qp p = (q - qp p₀) - ∑ p ∈ S.erase p₀, qp p by
        rw [← Finset.add_sum_erase S qp hp₀]; ring, map_sub, map_sub, map_sum]
      exact sub_mem (hqp p₀).1 (sum_mem fun p hp ↦ (hqp p).2 p₀ (Finset.ne_of_mem_erase hp).symm)
    · have hqint := (ratLocalStdAddChar_eq_one_iff p₀ (algebraMap ℚ _ q)).mp (by
        by_contra hne; exact hp₀ (hfin.mem_toFinset.mpr hne))
      rw [map_sub, map_sum]
      exact sub_mem hqint (sum_mem fun p hp ↦ (hqp p).2 p₀ fun heq ↦ hp₀ (heq ▸ hp))
  rw [finprod_eq_prod_of_mulSupport_subset _ fun p hp ↦ hfin.mem_toFinset.mpr hp,
    (Finset.prod_congr rfl fun p _ ↦
      ratLocalStdAddChar_eq_fourierChar p (hqp p).1 (hqp p).2).trans
        (AddChar.map_sum_eq_prod fourierCharComplex _ _).symm,
    show fourierCharComplex (∑ p ∈ S, (qp p : ℝ)) =
      (Real.fourierChar (∑ p ∈ S, (qp p : ℝ)) : ℂ) from rfl,
    ← Circle.coe_mul, ← Real.fourierChar.map_add_eq_mul,
    show -(q : ℝ) + ∑ p ∈ S, (qp p : ℝ) = ((-n : ℤ) : ℝ) by
      simpa [Rat.cast_sum] using congrArg ((↑) : ℚ → ℝ) (show -q + ∑ p ∈ S, qp p = (-n : ℚ) by
        linarith [hn]), fourierChar_intCast_coe]
end RationalLocalCharacter

/-! ### Standard Archimedean Additive Character on $F_w$ -/

section InfiniteLocalCharacter
open InfinitePlace.Completion
variable {F : Type*} [Field F]

/-- The standard Archimedean additive character $\psi_w : F_w \to \mathbb{C}^\times$ at an
infinite place $w$: $x \mapsto e^{-2\pi i \, \mathrm{mult}(w) \, \mathrm{Re}(\iota_w(x))}$. -/
@[expose] noncomputable def localInfiniteStdAddChar (w : InfinitePlace F) :
    AddChar w.Completion ℂ where
  toFun x := (Real.fourierChar (-(w.mult : ℝ) * (extensionEmbedding w x).re) : ℂ)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    rw [map_add, Complex.add_re, mul_add, Real.fourierChar.map_add_eq_mul, Circle.coe_mul]

/-- Pointwise evaluation formula for `localInfiniteStdAddChar w`. -/
theorem localInfiniteStdAddChar_apply (w : InfinitePlace F) (x : w.Completion) :
    localInfiniteStdAddChar w x =
      (Real.fourierChar (-(w.mult : ℝ) * (extensionEmbedding w x).re) : ℂ) := rfl

/-- At a real place $w$, `localInfiniteStdAddChar w x` equals $e^{-2\pi i \iota_w(x)}$. -/
theorem localInfiniteStdAddChar_apply_of_isReal {w : InfinitePlace F} (hw : w.IsReal)
    (x : w.Completion) :
    localInfiniteStdAddChar w x = (Real.fourierChar (-(extensionEmbeddingOfIsReal hw x)) : ℂ) := by
  rw [localInfiniteStdAddChar_apply, hw.mult_eq_one, ← extensionEmbeddingOfIsReal_apply hw x,
    Complex.ofReal_re]; simp

/-- At a complex place $w$, `localInfiniteStdAddChar w x = e^{-4\pi i\,\mathrm{Re}(\iota_w(x))}`. -/
theorem localInfiniteStdAddChar_apply_of_isComplex {w : InfinitePlace F} (hw : w.IsComplex)
    (x : w.Completion) :
    localInfiniteStdAddChar w x =
      (Real.fourierChar (-2 * (extensionEmbedding w x).re) : ℂ) := by
  rw [localInfiniteStdAddChar_apply, hw.mult_eq_two]; norm_num

/-- Independence of the complex identification: for any continuous ring isomorphism
$e : F_w \simeq \mathbb{C}$, `localInfiniteStdAddChar w x = e^{-4\pi i \, \mathrm{Re}(e(x))}`. -/
theorem localInfiniteStdAddChar_eq_of_ringEquiv_complex {w : InfinitePlace F}
    (e : w.Completion ≃+* ℂ) (he : Continuous e) (x : w.Completion) :
    localInfiniteStdAddChar w x = (Real.fourierChar (-2 * (e x).re) : ℂ) := by
  have hw : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp fun hr ↦ by
    let r : ℝ := extensionEmbeddingOfIsReal hr (e.symm Complex.I)
    have hr2 : r ^ 2 = -1 := by
      rw [← map_pow, show (e.symm Complex.I) ^ 2 = -1 by
        rw [← map_pow, Complex.I_sq, map_neg, map_one], map_neg, map_one]
    linarith [sq_nonneg r]
  let e₀ := ringEquivComplexOfIsComplex hw
  have he₀_symm : Continuous e₀.symm :=
    (isometryEquivComplexOfIsComplex hw).symm.continuous.congr fun z ↦ e₀.injective <| by
      rw [RingEquiv.apply_symm_apply]; exact (isometryEquivComplexOfIsComplex hw).apply_symm_apply z
  let f : ℂ →+* ℂ := e.toRingHom.comp e₀.symm.toRingHom
  have hre : (e x).re = (extensionEmbedding w x).re := by
    rw [show e x = f (e₀ x) by simp [f]]
    rcases Complex.ringHom_eq_id_or_conj_of_continuous (f := f) (he.comp he₀_symm) with h | h <;>
      simp [h, e₀, ringEquivComplexOfIsComplex_apply]
  rw [localInfiniteStdAddChar_apply_of_isComplex hw x, hre]

/-- The standard Archimedean additive character $\psi_w$ is continuous. -/
@[continuity, fun_prop] theorem continuous_localInfiniteStdAddChar (w : InfinitePlace F) :
    Continuous (localInfiniteStdAddChar w) :=
  continuous_subtype_val.comp <| Real.continuous_fourierChar.comp <| continuous_const.mul <|
    Complex.continuous_re.comp (isometry_extensionEmbedding w).continuous

@[simp] theorem norm_localInfiniteStdAddChar (w : InfinitePlace F) (x : w.Completion) :
    ‖localInfiniteStdAddChar w x‖ = 1 := Circle.norm_coe _

/-- The standard Archimedean character $\psi_w$ is a smooth nontrivial unitary character. -/
theorem isSmoothUnitaryAddChar_localInfiniteStdAddChar (w : InfinitePlace F) :
    IsSmoothUnitaryAddChar (localInfiniteStdAddChar w) := by
  refine ⟨continuous_localInfiniteStdAddChar w, norm_localInfiniteStdAddChar w,
    -(((2 * w.mult : ℕ) : w.Completion)⁻¹), ?_⟩
  rw [localInfiniteStdAddChar_apply]
  have hmult : (w.mult : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr InfinitePlace.mult_ne_zero
  rw [show extensionEmbedding w (-(((2 * w.mult : ℕ) : w.Completion)⁻¹)) =
      -(((2 * (w.mult : ℝ) : ℝ)⁻¹ : ℝ) : ℂ) by simp [map_ofNat], Complex.neg_re, Complex.ofReal_re,
    show -(w.mult : ℝ) * -((2 * (w.mult : ℝ))⁻¹) = (2⁻¹ : ℝ) by field_simp [hmult]]
  exact fourierChar_half_ne_one

/-- Product formula at infinity:
$\prod_{w \mid \infty} \psi_w(x) = e^{-2\pi i \, \mathrm{Tr}_{F/\mathbb{Q}}(x)}$. -/
theorem prod_localInfiniteStdAddChar_algebraMap [NumberField F] (x : F) :
    ∏ w : InfinitePlace F, localInfiniteStdAddChar w (algebraMap F w.Completion x) =
      (Real.fourierChar (-(Algebra.trace ℚ F x : ℝ)) : ℂ) := by
  have hemb (w : InfinitePlace F) : extensionEmbedding w (algebraMap F w.Completion x) =
      w.embedding x := by
    rw [AbsoluteValue.Completion.algebraMap_def, WithAbs.algebraMap_right_apply,
      Algebra.algebraMap_self_apply, extensionEmbedding_coe]; simp
  rw [(Finset.prod_congr rfl fun w _ ↦ by rw [localInfiniteStdAddChar_apply, hemb w]; rfl).trans
    (AddChar.map_sum_eq_prod fourierCharComplex _ _).symm]
  refine congrArg (fun r : ℝ ↦ (Real.fourierChar r : ℂ)) ?_
  simp_rw [neg_mul, Finset.sum_neg_distrib]
  rw [TauCeti.NumberField.InfinitePlace.sum_mult_mul_re_embedding_eq_trace x]
end InfiniteLocalCharacter

/-! ### Standard Non-Archimedean Additive Character on $F_v$ and Exact Conductor -/

section FiniteLocalCharacter
variable {F : Type*} [Field F] [NumberField F]

section FinitePlace
variable (v : HeightOneSpectrum (𝓞 F))

/-- The standard non-Archimedean character $\psi_v : F_v \to \mathbb{C}^\times$ via local trace. -/
@[expose] noncomputable def localFiniteStdAddChar : AddChar (v.adicCompletion F) ℂ :=
  (ratLocalStdAddChar (v.under (𝓞 ℚ))).compAddMonoidHom
    (Algebra.trace ((v.under (𝓞 ℚ)).adicCompletion ℚ) (v.adicCompletion F)).toAddMonoidHom

/-- Pointwise evaluation formula for `localFiniteStdAddChar v`. -/
theorem localFiniteStdAddChar_apply (x : v.adicCompletion F) :
    localFiniteStdAddChar v x = ratLocalStdAddChar (v.under (𝓞 ℚ))
      (Algebra.trace ((v.under (𝓞 ℚ)).adicCompletion ℚ) (v.adicCompletion F) x) := rfl

@[simp] theorem norm_localFiniteStdAddChar (x : v.adicCompletion F) :
    ‖localFiniteStdAddChar v x‖ = 1 := norm_ratLocalStdAddChar (v.under (𝓞 ℚ)) _

/-- $\psi_v(x) = 1$ iff $\mathrm{Tr}_{F_v/\mathbb{Q}_p}(x) \in \mathbb{Z}_p$. -/
theorem localFiniteStdAddChar_eq_one_iff_trace_mem (x : v.adicCompletion F) :
    localFiniteStdAddChar v x = 1 ↔
      Algebra.trace ((v.under (𝓞 ℚ)).adicCompletion ℚ) (v.adicCompletion F) x ∈
        (v.under (𝓞 ℚ)).adicCompletionIntegers ℚ :=
  ratLocalStdAddChar_eq_one_iff (v.under (𝓞 ℚ)) _

private lemma differentExponent_completion_eq :
    differentExponent ((v.under (𝓞 ℚ)).adicCompletion ℚ) (v.adicCompletion F) =
      multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) := by
  let p := v.under (𝓞 ℚ)
  rw [HeightOneSpectrum.differentExponent_adicCompletion_eq_multiplicity_differentIdeal p v,
    HeightOneSpectrum.multiplicity_differentIdeal_adicCompletionIntegers (K := ℚ) (L := F) p v,
    differentIdeal_ringOfIntegers_rat_eq_int]

private lemma normalizedValuationWithZero_eq_exp {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {x : K} (hx : x ≠ 0) :
    normalizedValuationWithZero K x =
      WithZero.exp (normalizedValuation K (Units.mk0 x hx)).toAdd := by
  simpa [WithZero.exp_eq_coe_ofAdd] using normalizedValuationWithZero_coe (Units.mk0 x hx)

private lemma mem_valuationBall_mul_units_iff {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (u : Kˣ) (n : ℤ) (x : K) :
    (u : K) * x ∈ valuationBall K ((normalizedValuation K u).toAdd + n) ↔
      x ∈ valuationBall K n := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · simp only [mem_valuationBall_iff, mul_ne_zero u.ne_zero hx, hx, false_or]
    rw [map_mul, normalizedValuationWithZero_eq_exp u.ne_zero,
      normalizedValuationWithZero_eq_exp hx, ← WithZero.exp_add, WithZero.exp_le_exp,
      WithZero.exp_le_exp]; simp

private lemma valuationBall_pow_algebraMap_mul_iff {π : ((v.under (𝓞 ℚ)).adicCompletion ℚ)ˣ}
    (hπ : IsUniformizer ((v.under (𝓞 ℚ)).adicCompletion ℚ) π) (k : ℕ) (n : ℤ)
    (x : v.adicCompletion F) :
    algebraMap ((v.under (𝓞 ℚ)).adicCompletion ℚ) (v.adicCompletion F) ((π ^ k : _) : _) * x ∈
        valuationBall (v.adicCompletion F)
          ((ramificationIndex ((v.under (𝓞 ℚ)).adicCompletion ℚ) (v.adicCompletion F) * k : ℕ)
            + n) ↔ x ∈ valuationBall (v.adicCompletion F) n := by
  let K := (v.under (𝓞 ℚ)).adicCompletion ℚ; let L := v.adicCompletion F
  let u : Lˣ := Units.map (algebraMap K L : K →* L) (π ^ k)
  have hu_v : (normalizedValuation L u).toAdd = ((ramificationIndex K L * k : ℕ) : ℤ) := by
    calc (normalizedValuation L u).toAdd
        = ramificationIndex K L * (normalizedValuation K (π ^ k)).toAdd :=
          toAdd_normalizedValuation_algebraMap (K := K) (L := L) (π ^ k)
      _ = ((ramificationIndex K L * k : ℕ) : ℤ) := by
          rw [map_pow, toAdd_pow, (isUniformizer_def π).mp hπ, toAdd_ofAdd, nsmul_eq_mul, mul_one]
          push_cast; ring
  rw [← show (u : L) = algebraMap K L ((π ^ k : Kˣ) : K) from rfl, ← hu_v]
  exact mem_valuationBall_mul_units_iff u n x

/-- $\psi_v$ equals $1$ on the inverse different ball $B_{F_v}(-v(\mathfrak{d}_{F/\mathbb{Q}}))$. -/
theorem localFiniteStdAddChar_eq_one_of_mem_valuationBall (x : v.adicCompletion F)
    (hx : x ∈ valuationBall (v.adicCompletion F)
      (-(multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) : ℤ))) :
    localFiniteStdAddChar v x = 1 := by
  let p := v.under (𝓞 ℚ); let K := p.adicCompletion ℚ; let L := v.adicCompletion F
  have _ : Algebra.IsSeparable K L :=
    p.isSeparable_adicCompletion_of_isSeparable (K := ℚ) (L := F) v
  let d := differentExponent K L; let e := ramificationIndex K L; let k := d + 1
  have hd : d = multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) := differentExponent_completion_eq v
  have hdk1 : d + 1 ≤ e * k := by
    simpa [k] using Nat.mul_le_mul_right (d + 1) (ramificationIndex_pos (K := K) (L := L))
  let m : ℕ := e * k - d; have hmd : m + d = e * k := Nat.sub_add_cancel (by omega)
  obtain ⟨π, hπ⟩ := exists_isUniformizer (K := K)
  have hscaled : algebraMap K L ((π ^ k : Kˣ) : K) * x ∈ valuationBall L (m : ℤ) := by
    rw [show (m : ℤ) = (e * k : ℕ) + (-(d : ℤ)) by omega]
    exact (valuationBall_pow_algebraMap_mul_iff v hπ k (-(d : ℤ)) x).mpr (hd ▸ hx)
  obtain ⟨z, hz, hz_eq⟩ := (image_maximalIdeal_pow_eq_valuationBall (K := L) m).symm ▸ hscaled
  have htr_ball : ((π ^ k : Kˣ) : K) * Algebra.trace K L x ∈ valuationBall K (k : ℤ) := by
    rw [← image_maximalIdeal_pow_eq_valuationBall (K := K) k]
    refine ⟨Algebra.intTrace 𝒪[K] 𝒪[L] z, intTrace_mem_maximalIdeal_pow_of_mem hz hmd.ge, ?_⟩
    rw [Algebra.intTrace_eq_trace, coe_trace_integerRing, hz_eq, ← Algebra.smul_def,
      LinearMap.map_smul, smul_eq_mul]
  have hπk_v : (normalizedValuation K (π ^ k)).toAdd = (k : ℤ) := by
    rw [map_pow, toAdd_pow, (isUniformizer_def π).mp hπ, toAdd_ofAdd, nsmul_eq_mul, mul_one]
  have htr0 := (mem_valuationBall_mul_units_iff (π ^ k) 0 (Algebra.trace K L x)).mp
    (by rwa [hπk_v, add_zero])
  rw [localFiniteStdAddChar_eq_one_iff_trace_mem]
  rwa [valuationBall_zero, p.integer_eq_adicCompletionIntegers] at htr0

/-- Exact conductor: $\psi_v$ is nontrivial on $B_{F_v}(-v(\mathfrak{d}_{F/\mathbb{Q}}) - 1)$. -/
theorem exists_mem_valuationBall_localFiniteStdAddChar_ne_one :
    ∃ x₀ ∈ valuationBall (v.adicCompletion F)
      (-(multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) : ℤ) - 1),
      localFiniteStdAddChar v x₀ ≠ 1 := by
  let p := v.under (𝓞 ℚ); let K := p.adicCompletion ℚ; let L := v.adicCompletion F
  have _ : Algebra.IsSeparable K L :=
    p.isSeparable_adicCompletion_of_isSeparable (K := ℚ) (L := F) v
  let d := differentExponent K L; let e := ramificationIndex K L; let k := d + 1
  have hd : d = multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) := differentExponent_completion_eq v
  have he : 0 < e := ramificationIndex_pos (K := K) (L := L)
  have hdk1 : d + 1 ≤ e * k := by simpa [k] using Nat.mul_le_mul_right (d + 1) he
  let m : ℕ := e * k - d - 1
  have hdiv : (m + d) / e = d := by
    have hek : e * k = e * d + e := by dsimp only [k]; rw [mul_add, mul_one]
    rw [show m + d = e * d + (e - 1) by omega, Nat.mul_add_div he,
      Nat.div_eq_of_lt (by omega), add_zero]
  obtain ⟨π, hπ⟩ := exists_isUniformizer (K := K)
  obtain ⟨π₀, hπ₀_irr, hπ₀_coe⟩ := (isUniformizer_iff_exists_irreducible K π).mp hπ
  have hπ_v : (normalizedValuation K π).toAdd = 1 := by
    rw [(isUniformizer_def π).mp hπ, toAdd_ofAdd]
  have hmap := map_intTrace_maximalIdeal_pow K L m; rw [hdiv] at hmap
  obtain ⟨z, hz_mem, hz_tr⟩ := Submodule.mem_map.mp (hmap.symm ▸
    Ideal.pow_mem_pow (hπ₀_irr.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π₀) d)
  let x₀ : L := algebraMap K L (((π ^ k)⁻¹ : Kˣ) : K) * (z : L)
  refine ⟨x₀, ?_, ?_⟩
  · rw [← hd, ← valuationBall_pow_algebraMap_mul_iff v hπ k (-(d : ℤ) - 1) x₀,
      show algebraMap K L ((π ^ k : Kˣ) : K) * x₀ = (z : L) by simp only [x₀, ← mul_assoc,
        ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, one_mul],
      ← show (m : ℤ) = (e * k : ℕ) + (-(d : ℤ) - 1) by omega,
      ← image_maximalIdeal_pow_eq_valuationBall (K := L) m]
    exact ⟨z, (Submodule.restrictScalars_mem ..).mp hz_mem, rfl⟩
  · rw [ne_eq, localFiniteStdAddChar_eq_one_iff_trace_mem]
    have htr : Algebra.trace K L x₀ = ((π⁻¹ : Kˣ) : K) := by
      have h1 : Algebra.trace K L x₀ = (((π ^ k)⁻¹ : Kˣ) : K) * Algebra.trace K L (z : L) := by
        simp only [x₀, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
      rw [h1, ← coe_trace_integerRing, ← Algebra.intTrace_eq_trace, hz_tr,
        show ((π₀ ^ d : 𝒪[K]) : K) = ((π ^ d : Kˣ) : K) by simp [hπ₀_coe], ← Units.val_mul]
      congr 1; dsimp only [k]; rw [pow_succ, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    rw [htr, ← ValuationSubring.mem_toSubring, ← p.integer_eq_adicCompletionIntegers,
      mem_integer_iff_toAdd_normalizedValuation_nonneg, map_inv, toAdd_inv, hπ_v]; omega

/-- The standard non-Archimedean additive character $\psi_v$ is continuous (locally constant). -/
@[continuity, fun_prop] theorem continuous_localFiniteStdAddChar :
    Continuous (localFiniteStdAddChar v) := by
  let L := v.adicCompletion F; let n : ℤ := -(multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) : ℤ)
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := L) (.ofAdd 1)
  exact continuous_of_isOpen_eq_one (localFiniteStdAddChar v)
    ((valuationBall_eq_smul_integer hϖ n).symm ▸
      Valuation.isOpen_integer.smul₀ ((ϖ ^ n : Lˣ).ne_zero))
    (zero_mem_valuationBall n) (localFiniteStdAddChar_eq_one_of_mem_valuationBall v)

/-- The standard non-Archimedean character $\psi_v$ is a smooth nontrivial unitary character. -/
theorem isSmoothUnitaryAddChar_localFiniteStdAddChar :
    IsSmoothUnitaryAddChar (localFiniteStdAddChar v) :=
  let ⟨x₀, _, hx₀⟩ := exists_mem_valuationBall_localFiniteStdAddChar_ne_one v
  ⟨continuous_localFiniteStdAddChar v, norm_localFiniteStdAddChar v, x₀, hx₀⟩

/-- Exact Pontryagin dual of $\mathcal{O}_{F_v}$ under $\psi_v$: $\psi_v(x y) = 1$ for all
$x \in \mathcal{O}_{F_v}$ iff $y \in B_{F_v}(-v(\mathfrak{d}_{F/\mathbb{Q}}))$. -/
theorem forall_mem_integers_localFiniteStdAddChar_mul_eq_one_iff (y : v.adicCompletion F) :
    (∀ x ∈ (v.adicCompletionIntegers F : Set (v.adicCompletion F)),
        localFiniteStdAddChar v (x * y) = 1) ↔
      y ∈ valuationBall (v.adicCompletion F)
        (-(multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) : ℤ)) := by
  let L := v.adicCompletion F; let d : ℕ := multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F))
  refine ⟨fun h ↦ ?_, fun hy x hx ↦ ?_⟩
  · by_contra hnot
    have hy0 : y ≠ 0 := fun h0 ↦ hnot (h0 ▸ zero_mem_valuationBall (-(d : ℤ)))
    have hyv : (normalizedValuation L (Units.mk0 y hy0)).toAdd ≤ -(d : ℤ) - 1 := by
      have hlt : normalizedValuationWithZero L y < WithZero.exp (-(d : ℤ)) :=
        not_le.mp (not_or.mp (mem_valuationBall_iff.not.mp hnot)).2
      rw [normalizedValuationWithZero_eq_exp hy0, WithZero.exp_lt_exp] at hlt
      change (normalizedValuation L (Units.mk0 y hy0)).toAdd < -(d : ℤ) at hlt; omega
    obtain ⟨x₀, hx₀_ball, hx₀_ne⟩ := exists_mem_valuationBall_localFiniteStdAddChar_ne_one v
    have hx₀_ne0 : x₀ ≠ 0 := fun h0 ↦ hx₀_ne (h0 ▸ AddChar.map_zero_eq_one _)
    have hx₀v : -(d : ℤ) - 1 ≤ (normalizedValuation L (Units.mk0 x₀ hx₀_ne0)).toAdd := by
      rwa [mem_valuationBall_iff, or_iff_right hx₀_ne0,
        normalizedValuationWithZero_eq_exp hx₀_ne0, WithZero.exp_le_exp] at hx₀_ball
    let u : Lˣ := Units.mk0 x₀ hx₀_ne0 * (Units.mk0 y hy0)⁻¹
    have hu_mem : (u : L) ∈ v.adicCompletionIntegers F := by
      rw [← ValuationSubring.mem_toSubring, ← v.integer_eq_adicCompletionIntegers,
        mem_integer_iff_toAdd_normalizedValuation_nonneg]
      simp only [u, map_mul, map_inv, toAdd_mul, toAdd_inv]; omega
    exact hx₀_ne ((show (u : L) * y = x₀ by simp [u, hy0]) ▸ h (u : L) hu_mem)
  · have hx0 : x ∈ valuationBall L 0 := by
      rwa [valuationBall_zero, v.integer_eq_adicCompletionIntegers]
    exact localFiniteStdAddChar_eq_one_of_mem_valuationBall v (x * y)
      (by simpa only [zero_add] using mul_mem_valuationBall hx0 hy)

/-- The character $\psi_v$ equals $1$ on every local integer $x \in \mathcal{O}_{F_v}$. -/
theorem localFiniteStdAddChar_eq_one_of_mem_integers {x : v.adicCompletion F}
    (hx : x ∈ v.adicCompletionIntegers F) : localFiniteStdAddChar v x = 1 := by
  have hx0 : x ∈ valuationBall (v.adicCompletion F) 0 := by
    rwa [valuationBall_zero, v.integer_eq_adicCompletionIntegers]
  exact localFiniteStdAddChar_eq_one_of_mem_valuationBall v x (hx0.elim (fun h ↦ h ▸
    zero_mem_valuationBall _) fun h ↦ Or.inr ((WithZero.exp_le_exp.mpr (by omega)).trans h))

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra in
private lemma multiplicity_differentIdeal_eq_zero_of_isUnramifiedAt
    (hv : Algebra.IsUnramifiedAt ℤ v.asIdeal) :
    multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) = 0 := by
  have _ : Algebra.IsSeparable (FractionRing ℤ) (FractionRing (𝓞 F)) := by
    refine Algebra.IsSeparable.of_equiv_equiv (FractionRing.algEquiv ℤ ℚ).symm.toRingEquiv
      (FractionRing.algEquiv (𝓞 F) F).symm.toRingEquiv ?_
    apply IsLocalization.ringHom_ext (nonZeroDivisors ℤ); ext a
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv,
      AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
    rw [IsScalarTower.algebraMap_apply ℤ (𝓞 F) F, AlgEquiv.commutes,
      ← IsScalarTower.algebraMap_apply]
  exact multiplicity_eq_zero_of_not_dvd (not_dvd_differentIdeal_iff.mpr hv)

/-- At an unramified prime $v$, $\psi_v$ equals $1$ on $\mathcal{O}_{F_v}$. -/
theorem localFiniteStdAddChar_eq_one_of_mem_integers_of_unramified
    (hv : Algebra.IsUnramifiedAt ℤ v.asIdeal) {x : v.adicCompletion F}
    (hx : x ∈ v.adicCompletionIntegers F) : localFiniteStdAddChar v x = 1 := by
  apply localFiniteStdAddChar_eq_one_of_mem_valuationBall v x
  rw [multiplicity_differentIdeal_eq_zero_of_isUnramifiedAt v hv]
  simpa [valuationBall_zero, v.integer_eq_adicCompletionIntegers] using hx

/-- At an unramified prime $v$, $\mathcal{O}_{F_v}$ is self-dual under $\psi_v$. -/
theorem forall_mem_integers_localFiniteStdAddChar_mul_eq_one_iff_of_unramified
    (hv : Algebra.IsUnramifiedAt ℤ v.asIdeal) (y : v.adicCompletion F) :
    (∀ x ∈ (v.adicCompletionIntegers F : Set (v.adicCompletion F)),
        localFiniteStdAddChar v (x * y) = 1) ↔
      y ∈ v.adicCompletionIntegers F := by
  rw [forall_mem_integers_localFiniteStdAddChar_mul_eq_one_iff v y,
    multiplicity_differentIdeal_eq_zero_of_isUnramifiedAt v hv]
  simp [valuationBall_zero, v.integer_eq_adicCompletionIntegers]
end FinitePlace

/-! ### Global Triviality on $F$ -/

/-- For every $x \in F$, $\psi_v(x) = 1$ for all but finitely many finite places $v$ of $F$. -/
theorem eventually_localFiniteStdAddChar_algebraMap_eq_one (x : F) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      localFiniteStdAddChar v (algebraMap F (v.adicCompletion F) x) = 1 := by
  filter_upwards [FiniteAdeleRing.cofinite_mem_adicCompletionIntegers
    (algebraMap F (FiniteAdeleRing (𝓞 F) F) x)] with v hv
  rw [FiniteAdeleRing.algebraMap_apply] at hv
  exact localFiniteStdAddChar_eq_one_of_mem_integers v hv

private lemma localFiniteStdAddChar_eq_of_liesOver (p : HeightOneSpectrum (𝓞 ℚ))
    (v : HeightOneSpectrum (𝓞 F)) [v.asIdeal.LiesOver p.asIdeal] (y : v.adicCompletion F) :
    localFiniteStdAddChar v y =
      ratLocalStdAddChar p (Algebra.trace (p.adicCompletion ℚ) (v.adicCompletion F) y) := by
  have hp : v.under (𝓞 ℚ) = p := HeightOneSpectrum.ext (Ideal.LiesOver.over (p := p.asIdeal)).symm
  subst hp; rfl

attribute [local instance] Fintype.ofFinite in
/-- Product of $\psi_v(x)$ over $v \mid p$: equals $\psi_p(\mathrm{Tr}_{F/\mathbb{Q}}(x))$. -/
theorem prod_localFiniteStdAddChar_over_ratPlace (p : HeightOneSpectrum (𝓞 ℚ)) (x : F) :
    ∏ v : {v : HeightOneSpectrum (𝓞 F) // v.asIdeal.LiesOver p.asIdeal},
        localFiniteStdAddChar v.1 (algebraMap F (v.1.adicCompletion F) x) =
      ratLocalStdAddChar p (algebraMap ℚ (p.adicCompletion ℚ) (Algebra.trace ℚ F x)) := by
  rw [algebraMap_rat_eq_adic, p.algebraMap_trace_eq_sum_trace_adicCompletion (B := 𝓞 F) x,
    AddChar.map_sum_eq_prod]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have _ : v.1.asIdeal.LiesOver p.asIdeal := v.2
  exact localFiniteStdAddChar_eq_of_liesOver p v.1 (algebraMap F (v.1.adicCompletion F) x)

/-- **Global triviality on $F$**:
$(\prod_{w \mid \infty} \psi_w(x)) \cdot (\prod_{v < \infty} \psi_v(x)) = 1$. -/
theorem prod_localInfiniteStdAddChar_mul_finprod_localFiniteStdAddChar (x : F) :
    (∏ w : InfinitePlace F, localInfiniteStdAddChar w (algebraMap F w.Completion x)) *
      (∏ᶠ v : HeightOneSpectrum (𝓞 F),
        localFiniteStdAddChar v (algebraMap F (v.adicCompletion F) x)) = 1 := by
  rw [prod_localInfiniteStdAddChar_algebraMap x,
    ← finprod_fiberwise (HeightOneSpectrum.under (𝓞 ℚ)) _
      (eventually_localFiniteStdAddChar_algebraMap_eq_one x)]
  have hfib : (∏ᶠ p : HeightOneSpectrum (𝓞 ℚ),
      ∏ᶠ v : {v : HeightOneSpectrum (𝓞 F) // v.under (𝓞 ℚ) = p},
        localFiniteStdAddChar v.1 (algebraMap F (v.1.adicCompletion F) x)) =
      ∏ᶠ p : HeightOneSpectrum (𝓞 ℚ),
        ratLocalStdAddChar p (algebraMap ℚ (p.adicCompletion ℚ) (Algebra.trace ℚ F x)) := by
    refine finprod_congr fun p ↦ ?_
    let e : {v : HeightOneSpectrum (𝓞 F) // v.under (𝓞 ℚ) = p} ≃
        {v : HeightOneSpectrum (𝓞 F) // v.asIdeal.LiesOver p.asIdeal} :=
      Equiv.subtypeEquivRight fun v ↦
        ⟨fun hv ↦ hv ▸ inferInstance, fun hv ↦ HeightOneSpectrum.ext hv.over.symm⟩
    let _ : Fintype {v : HeightOneSpectrum (𝓞 F) // v.asIdeal.LiesOver p.asIdeal} :=
      Fintype.ofFinite _
    have hcomp := finprod_comp_equiv e (f := fun v : {v : HeightOneSpectrum (𝓞 F) //
        v.asIdeal.LiesOver p.asIdeal} ↦
      localFiniteStdAddChar v.1 (algebraMap F (v.1.adicCompletion F) x))
    change (∏ᶠ v : {v : HeightOneSpectrum (𝓞 F) // v.under (𝓞 ℚ) = p},
      localFiniteStdAddChar v.1 (algebraMap F (v.1.adicCompletion F) x)) = _ at hcomp
    rw [hcomp, finprod_eq_prod_of_fintype]; exact prod_localFiniteStdAddChar_over_ratPlace p x
  rw [hfib]; exact fourierChar_neg_mul_finprod_ratLocalStdAddChar (Algebra.trace ℚ F x)
end FiniteLocalCharacter

/-! ### Unified Placewise Standard Additive Character -/

section UnifiedLocalCharacter
variable {F : Type*} [Field F] [NumberField F]
/-- The standard additive character $\psi_v : F_v \to \mathbb{C}^\times$ over all places $v$. -/
@[expose] noncomputable def localStdAddChar : (v : Place F) → AddChar v.Completion ℂ
  | .inl v => localFiniteStdAddChar v
  | .inr w => localInfiniteStdAddChar w

@[simp] theorem localStdAddChar_inl (v : HeightOneSpectrum (𝓞 F)) :
    localStdAddChar (Sum.inl v : Place F) = localFiniteStdAddChar v := rfl

@[simp] theorem localStdAddChar_inr (w : InfinitePlace F) :
    localStdAddChar (Sum.inr w : Place F) = localInfiniteStdAddChar w := rfl

/-- At every place $v$ of $F$, `localStdAddChar v` is a smooth nontrivial unitary character. -/
theorem isSmoothUnitaryAddChar_localStdAddChar :
    ∀ v : Place F, IsSmoothUnitaryAddChar (localStdAddChar v)
  | .inl v => isSmoothUnitaryAddChar_localFiniteStdAddChar v
  | .inr w => isSmoothUnitaryAddChar_localInfiniteStdAddChar w
end UnifiedLocalCharacter
end NumberField.AdelicTamagawa
