module

public import PaperLib.NumberTheory.Automorphic.IsobaricStrongMultiplicityOne.CuspidalSupportUniqueness
public import PaperLib.NumberTheory.Automorphic.IsobaricStrongMultiplicityOne.IsobaricEulerPole
public import PaperLib.NumberTheory.Automorphic.IsobaricStrongMultiplicityOne.WhittakerMultiplicityOne
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import TauCeti.Analysis.SpecialFunctions.Log.OneDivSub
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Jacquet–Shalika Strong Multiplicity One, Canonical $\mathrm{GL}_1(\mathbb{A}_\mathbb{Q})$ Family,
and Witnesses

Master entry module assembling the Jacquet–Shalika strong multiplicity one and isobaric
classification theory across finite-set and density-zero exceptions, together with its canonical
instantiation on Dirichlet characters ($\mathrm{GL}_1(\mathbb{A}_\mathbb{Q})$) and concrete
non-vacuity witnesses:

- **Master strong multiplicity one theorems**: global agreement of Satake multisets at *all*
  places (including excluded ramified places) for single unitary cuspidal classes, unitary isobaric
  sums, and shifted isobaric sums; full abstract and adelic $\mathrm{GL}_{m+1}(\mathbb{A}_F)$
  strong multiplicity one under density-zero analytic perturbations.
- **Canonical $\mathrm{GL}_1(\mathbb{A}_\mathbb{Q})$ Rankin–Selberg isobaric family**:
  verification of `PaperLib.AutomorphicForm.IsRankinSelbergIsobaricFamily` for
  `DirichletCharacter ℂ N`
  using Mathlib's Dirichlet Euler product, analytic continuation, simple pole of the trivial
  character at $s = 1$ with positive real residue, and nonvanishing on $\mathrm{Re}(s) \ge 1$.
- **Concrete non-vacuity and sharpness witnesses**:
  2-character isobaric mixture $\Pi = \mathbf{1}^{\boxplus 2} \boxplus \chi_3$ modulo $3$,
  self-duality dichotomy for quadratic $\chi_3$ (mod $3$) vs. quartic $\chi_5$ (mod $5$),
  explicit infinite density-zero prime set separating the diverging naive Jacquet–Shalika trace
  majorant from the vanishing unitary Cauchy–Schwarz bound, shifted isobaric uniqueness, and
  non-vacuous adelic strong multiplicity one on $\mathrm{GL}_1(\mathbb{A}_\mathbb{Q})$.

All results are proved unconditionally under standard Lean axioms.

## Literature references

- J. A. Shalika, *The multiplicity one theorem for $\mathrm{GL}_n$*, Ann. of Math. (2) 100
  (1974), 171–193.
- H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic
  representations I & II*, Amer. J. Math. 103 (1981), 499–558 and 777–815.
- C. J. Moreno, *Analytic proof of the strong multiplicity one theorem*,
  Amer. J. Math. 107 (1985), 163–206.
- D. Ramakrishnan, *Refining the strong multiplicity one theorem for $\mathrm{GL}(n)$*,
  Ann. of Math. (2) 152 (2000), 45–111.
-/

public section

namespace PaperLib.AutomorphicForm

open _root_.AutomorphicForm

open Filter Topology NumberField IsDedekindDomain MeasureTheory
open scoped BigOperators

section MasterStrongMultiplicityOne

variable {F : Type*} [Field F] [NumberField F] {ι : Type*}
  {ramified : ι → Finset (HeightOneSpectrum (𝓞 F))}
  {satake : ι → HeightOneSpectrum (𝓞 F) → Multiset ℂ}
  {partialL : Finset (HeightOneSpectrum (𝓞 F)) → ι → ι → ℂ → ℂ}

/-- **Master Weak Strong Multiplicity One (all places)**: if two unitary cuspidal classes in a
Rankin–Selberg isobaric family have identical Satake multisets outside a finite set $S$, then they
are globally equal and their Satake multisets agree at *every* place (including all $v \in S$). -/
theorem satake_eq_at_all_places_of_satake_eq_outside_finset
    (hF : IsRankinSelbergIsobaricFamily ramified satake partialL)
    {S : Finset (HeightOneSpectrum (𝓞 F))} {a b : ι}
    (hsat : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → satake a v = satake b v) :
    a = b ∧ ∀ v : HeightOneSpectrum (𝓞 F), satake a v = satake b v := by
  have hab : a = b := cusp_eq_of_satake_eq_outside_finset hF hsat
  exact ⟨hab, fun v ↦ by rw [hab]⟩

/-- **Master Unitary Isobaric Classification (all places)**: if two unitary isobaric sums have
identical Satake multisets outside a finite set $S$, then $P = Q$ globally and their Satake
multisets agree at *every* place (including all $v \in S$). -/
theorem isobaricSatakeMultiset_eq_at_all_places_of_eq_outside_finset
    (hF : IsRankinSelbergIsobaricFamily ramified satake partialL)
    {S : Finset (HeightOneSpectrum (𝓞 F))} {P Q : IsobaricSum ι}
    (hsat : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      isobaricSatakeMultiset satake P v = isobaricSatakeMultiset satake Q v) :
    P = Q ∧
      ∀ v : HeightOneSpectrum (𝓞 F),
        isobaricSatakeMultiset satake P v = isobaricSatakeMultiset satake Q v := by
  have hPQ : P = Q := isobaricSum_eq_of_satake_eq_outside_finset hF hsat
  exact ⟨hPQ, fun v ↦ by rw [hPQ]⟩

/-- **Master Shifted Isobaric Classification (all places)**: if two shifted isobaric sums have
identical shifted Satake multisets outside a finite set $S$, then $P = Q$ globally and their
shifted Satake multisets agree at *every* place (including all $v \in S$). -/
theorem shiftedSatakeMultiset_eq_at_all_places_of_eq_outside_finset
    (hF : IsRankinSelbergIsobaricFamily ramified satake partialL)
    {S : Finset (HeightOneSpectrum (𝓞 F))} {P Q : ShiftedIsobaricSum ι}
    (hsat : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      shiftedSatakeMultiset satake P v = shiftedSatakeMultiset satake Q v) :
    P = Q ∧
      ∀ v : HeightOneSpectrum (𝓞 F),
        shiftedSatakeMultiset satake P v = shiftedSatakeMultiset satake Q v := by
  have hPQ : P = Q := shiftedIsobaricSum_eq_of_satake_eq_outside_finset hF hsat
  exact ⟨hPQ, fun v ↦ by rw [hPQ]⟩

/-- **Full Strong Multiplicity One under Density-Zero Perturbation**: combining density-zero
cuspidal uniqueness (`PaperLib.AutomorphicForm.cusp_eq_of_density_zero_perturbation`) with
Shalika global Whittaker multiplicity one
(`PaperLib.AutomorphicForm.subspace_eq_of_equiv_of_intertwining_finrank_le_one`)
yields literal equality $V_1 = V_2$ of invariant cuspidal subspaces. -/
theorem strong_multiplicity_one_gln_of_density_zero_perturbation
    {G A M : Type*} [Monoid G] [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    (hF : IsRankinSelbergIsobaricFamily ramified satake partialL)
    {E : Set (HeightOneSpectrum (𝓞 F))} (hE : E.HasDirichletDensity 0)
    {β : Type*} [SeminormedAddCommGroup β] (f : ι → E → β) {a₁ a₂ : ι}
    (hpert : ∀ c : ι, ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
      ramified a₁ ⊆ S ∧ ramified a₂ ⊆ S ∧ ramified c ⊆ S ∧
      ∃ K C : ℝ, 0 ≤ C ∧
        (∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
          |Real.log ‖partialL S a₁ c (σ : ℂ)‖ - Real.log ‖partialL S a₂ c (σ : ℂ)‖| ≤
            K + ∑' v : E, ‖f c v‖ * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ)) ∧
        (∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
          Summable (fun v : E ↦ ‖f c v‖ ^ 2 * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ)) ∧
          ∑' v : E, ‖f c v‖ ^ 2 * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ) ≤
            C * Real.log (1 / (σ - 1))))
    {ρ_A : Representation ℂ G A} {ρ_M : Representation ℂ G M}
    {V₁ V₂ : Submodule ℂ A}
    (hV₁ : ∀ g, V₁ ≤ V₁.comap (ρ_A g))
    (heq_class : a₁ = a₂ →
      ∃ e : V₁ ≃ₗ[ℂ] V₂,
        ∀ g (v : V₁), (e ⟨ρ_A g v.1, hV₁ g v.2⟩ : A) = ρ_A g (e v : A))
    (W : Representation.IntertwiningMap ρ_A ρ_M)
    (hWinj : ∀ φ ∈ V₁ ⊔ V₂, W φ = 0 → φ = 0)
    [Module.Finite ℂ (Representation.IntertwiningMap (ρ_A.subrepresentation V₁ hV₁) ρ_M)]
    (hdim : Module.finrank ℂ
      (Representation.IntertwiningMap (ρ_A.subrepresentation V₁ hV₁) ρ_M) ≤ 1) :
    V₁ = V₂ := by
  obtain ⟨e, he⟩ := heq_class (cusp_eq_of_density_zero_perturbation hF hE f hpert)
  exact subspace_eq_of_equiv_of_intertwining_finrank_le_one hV₁ e he W hWinj hdim

/-- **Adelic Strong Multiplicity One on $\mathrm{GL}_{m+1}(\mathbb{A}_F)$ under Density-Zero
Perturbation**: combining density-zero cuspidal uniqueness with Piatetski-Shapiro–Shalika Fourier
expansions and Shalika global Whittaker multiplicity one yields $V_1 = V_2$. -/
theorem strong_multiplicity_one_adelic_of_density_zero_perturbation
    {m : ℕ} (hF : IsRankinSelbergIsobaricFamily ramified satake partialL)
    {E : Set (HeightOneSpectrum (𝓞 F))} (hE : E.HasDirichletDensity 0)
    {β : Type*} [SeminormedAddCommGroup β] (f : ι → E → β) {a₁ a₂ : ι}
    (hpert : ∀ c : ι, ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
      ramified a₁ ⊆ S ∧ ramified a₂ ⊆ S ∧ ramified c ⊆ S ∧
      ∃ K C : ℝ, 0 ≤ C ∧
        (∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
          |Real.log ‖partialL S a₁ c (σ : ℂ)‖ - Real.log ‖partialL S a₂ c (σ : ℂ)‖| ≤
            K + ∑' v : E, ‖f c v‖ * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ)) ∧
        (∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
          Summable (fun v : E ↦ ‖f c v‖ ^ 2 * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ)) ∧
          ∑' v : E, ‖f c v‖ ^ 2 * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ) ≤
            C * Real.log (1 / (σ - 1))))
    {ψ : AddChar (AdeleRing (𝓞 F) F) Circle}
    (hψ : ∀ x : F, ψ (algebraMap F (AdeleRing (𝓞 F) F) x) = 1)
    [MeasurableSpace (RightCosetQuotient (rationalMaxUnipotentSubgroup (𝓞 F) F (m + 1)))]
    {μU : Measure (RightCosetQuotient (rationalMaxUnipotentSubgroup (𝓞 F) F (m + 1)))}
    (hmeas : ∀ u, Measurable (rightMulCoset (rationalMaxUnipotentSubgroup (𝓞 F) F (m + 1)) u))
    (hμU : IsRightInvariantCosetMeasure (rationalMaxUnipotentSubgroup (𝓞 F) F (m + 1)) μU)
    {V₁ V₂ : Submodule ℂ (GL (Fin (m + 1)) (AdeleRing (𝓞 F) F) → ℂ)}
    (hV₁ : ∀ h, V₁ ≤ V₁.comap (adelicRightRep (𝓞 F) F (m + 1) h))
    (hV₂ : ∀ h, V₂ ≤ V₂.comap (adelicRightRep (𝓞 F) F (m + 1) h))
    (hinv₁ : ∀ φ ∈ V₁, ∀ γ : GL (Fin (m + 1)) F, ∀ g,
      φ (rationalGLHom (𝓞 F) F (m + 1) γ * g) = φ g)
    (hinv₂ : ∀ φ ∈ V₂, ∀ γ : GL (Fin (m + 1)) F, ∀ g,
      φ (rationalGLHom (𝓞 F) F (m + 1) γ * g) = φ g)
    (hint₁ : ∀ φ ∈ V₁, ∀ g, Integrable (whittakerIntegrand (𝓞 F) F (m + 1) ψ hψ φ g) μU)
    (hint₂ : ∀ φ ∈ V₂, ∀ g, Integrable (whittakerIntegrand (𝓞 F) F (m + 1) ψ hψ φ g) μU)
    (hsh₁ : ∀ φ ∈ V₁, HasShalikaFourierExpansion (𝓞 F) F m ψ hψ μU φ)
    (hsh₂ : ∀ φ ∈ V₂, HasShalikaFourierExpansion (𝓞 F) F m ψ hψ μU φ)
    (heq_class : a₁ = a₂ →
      ∃ e : V₁ ≃ₗ[ℂ] V₂,
        ∀ h (v : V₁),
          (e ⟨adelicRightRep (𝓞 F) F (m + 1) h v.1, hV₁ h v.2⟩ :
              GL (Fin (m + 1)) (AdeleRing (𝓞 F) F) → ℂ) =
            adelicRightRep (𝓞 F) F (m + 1) h
              (e v : GL (Fin (m + 1)) (AdeleRing (𝓞 F) F) → ℂ))
    [Module.Finite ℂ
      (Representation.IntertwiningMap
        ((adelicRightRep (𝓞 F) F (m + 1)).subrepresentation V₁ hV₁)
        (adelicWhittakerRep (𝓞 F) F (m + 1) ψ))]
    (hdim : Module.finrank ℂ
      (Representation.IntertwiningMap
        ((adelicRightRep (𝓞 F) F (m + 1)).subrepresentation V₁ hV₁)
        (adelicWhittakerRep (𝓞 F) F (m + 1) ψ)) ≤ 1) :
    V₁ = V₂ := by
  obtain ⟨e, he⟩ := heq_class (cusp_eq_of_density_zero_perturbation hF hE f hpert)
  exact cuspidalSubspace_eq_of_equiv_of_whittaker_dim_le_one hψ hmeas hμU hV₁ hV₂
    hinv₁ hinv₂ hint₁ hint₂ hsh₁ hsh₂ e he hdim

end MasterStrongMultiplicityOne

section DirichletIsobaricFamily

/-- The ideal absolute norm of a height-one prime ideal of $\mathcal{O}_{\mathbb{Q}}$ equals the
corresponding rational prime number under `Rat.HeightOneSpectrum.primesEquiv`. -/
theorem absNorm_eq_primesEquiv (v : HeightOneSpectrum (𝓞 ℚ)) :
    Ideal.absNorm v.asIdeal = (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  have hmap : Ideal.absNorm (v.asIdeal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))) =
      Ideal.absNorm v.asIdeal :=
    Ideal.absNorm_map_of_ringEquiv (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) v.asIdeal
  rw [← hmap, ← Rat.HeightOneSpectrum.span_natGenerator v, Int.absNorm_span_singleton]
  rfl

/-- Finite set of height-one prime ideals of $\mathcal{O}_{\mathbb{Q}}$ dividing a level $N$. -/
noncomputable def dirichletRamifiedPrimes (N : ℕ) : Finset (HeightOneSpectrum (𝓞 ℚ)) :=
  N.primeFactors.attach.map
    ⟨fun p ↦ (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm
        (⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩ : Nat.Primes),
     fun _ _ h ↦ by
       have h' := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.injective h
       exact Subtype.ext (congrArg (fun x : Nat.Primes ↦ (x : ℕ)) h')⟩

/-- Defining formula for `PaperLib.AutomorphicForm.dirichletRamifiedPrimes`. -/
lemma dirichletRamifiedPrimes_def (N : ℕ) :
    dirichletRamifiedPrimes N =
      N.primeFactors.attach.map
        ⟨fun p ↦ (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm
            (⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩ : Nat.Primes),
         fun _ _ h ↦ by
           have h' := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.injective h
           exact Subtype.ext (congrArg (fun x : Nat.Primes ↦ (x : ℕ)) h')⟩ := by rfl

/-- Membership characterization for `PaperLib.AutomorphicForm.dirichletRamifiedPrimes`. -/
@[simp, grind =]
lemma mem_dirichletRamifiedPrimes_iff {N : ℕ} {v : HeightOneSpectrum (𝓞 ℚ)} :
    v ∈ dirichletRamifiedPrimes N ↔
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ∣ N ∧ N ≠ 0 := by
  rw [dirichletRamifiedPrimes_def, Finset.mem_map]
  constructor
  · rintro ⟨⟨p, hp⟩, _, rfl⟩
    have hp' := Nat.mem_primeFactors.mp hp
    let q : Nat.Primes := ⟨p, Nat.prime_of_mem_primeFactors hp⟩
    have hval : (Rat.HeightOneSpectrum.primesEquiv
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm q) : ℕ) = p :=
      congrArg (fun x : Nat.Primes ↦ (x : ℕ)) (Equiv.apply_symm_apply _ q)
    exact ⟨hval.symm ▸ hp'.2.1, hp'.2.2⟩
  · rintro ⟨hdvd, hN⟩
    have hp_mem : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨(Rat.HeightOneSpectrum.primesEquiv v).2, hdvd, hN⟩
    refine ⟨⟨(Rat.HeightOneSpectrum.primesEquiv v : ℕ), hp_mem⟩, Finset.mem_attach _ _, ?_⟩
    exact (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm_apply_apply v

/-- Level $1$ has no ramified primes. -/
@[simp, grind =]
lemma dirichletRamifiedPrimes_one : dirichletRamifiedPrimes 1 = ∅ := by
  ext v
  simp only [mem_dirichletRamifiedPrimes_iff, Finset.notMem_empty, iff_false, not_and]
  intro hdvd _
  exact (Rat.HeightOneSpectrum.primesEquiv v).2.not_dvd_one hdvd

/-- Singleton Satake multiset $\{\chi(p_v)\}$ attached to a Dirichlet character $\chi$ modulo $N$
at a height-one prime ideal $v$ of $\mathcal{O}_{\mathbb{Q}}$. -/
noncomputable def dirichletSatake {N : ℕ} (χ : DirichletCharacter ℂ N)
    (v : HeightOneSpectrum (𝓞 ℚ)) : Multiset ℂ :=
  {χ (Rat.HeightOneSpectrum.primesEquiv v : ℕ)}

/-- Defining formula for `PaperLib.AutomorphicForm.dirichletSatake`. -/
lemma dirichletSatake_def {N : ℕ} (χ : DirichletCharacter ℂ N) (v : HeightOneSpectrum (𝓞 ℚ)) :
    dirichletSatake χ v = {χ (Rat.HeightOneSpectrum.primesEquiv v : ℕ)} := by rfl

/-- Cardinality of `PaperLib.AutomorphicForm.dirichletSatake` is $1$ (corresponding to
$\mathrm{GL}_1$). -/
@[simp, grind =]
lemma card_dirichletSatake {N : ℕ} (χ : DirichletCharacter ℂ N) (v : HeightOneSpectrum (𝓞 ℚ)) :
    (dirichletSatake χ v).card = 1 := by
  simp [dirichletSatake]

/-- Membership characterization for `PaperLib.AutomorphicForm.dirichletSatake`. -/
@[simp, grind =]
lemma mem_dirichletSatake_iff {N : ℕ} (χ : DirichletCharacter ℂ N)
    (v : HeightOneSpectrum (𝓞 ℚ)) {α : ℂ} :
    α ∈ dirichletSatake χ v ↔ α = χ (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  simp [dirichletSatake]

/-- Partial Rankin–Selberg $L$-function $L^S(s, \chi_1 \times \chi_2^\vee)$ for Dirichlet
characters modulo $N$ away from a finite set $S$ of prime ideals of $\mathcal{O}_{\mathbb{Q}}$. -/
noncomputable def dirichletPartialL {N : ℕ} [NeZero N] (S : Finset (HeightOneSpectrum (𝓞 ℚ)))
    (χ₁ χ₂ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  DirichletCharacter.LFunction (χ₁ * χ₂⁻¹) s *
    ∏ v ∈ S,
      (1 - (χ₁ * χ₂⁻¹) (Rat.HeightOneSpectrum.primesEquiv v : ℕ) *
        (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))

/-- Defining formula for `PaperLib.AutomorphicForm.dirichletPartialL`. -/
lemma dirichletPartialL_def {N : ℕ} [NeZero N] (S : Finset (HeightOneSpectrum (𝓞 ℚ)))
    (χ₁ χ₂ : DirichletCharacter ℂ N) (s : ℂ) :
    dirichletPartialL S χ₁ χ₂ s =
      DirichletCharacter.LFunction (χ₁ * χ₂⁻¹) s *
        ∏ v ∈ S,
          (1 - (χ₁ * χ₂⁻¹) (Rat.HeightOneSpectrum.primesEquiv v : ℕ) *
            (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by rfl

/-- Empty exclusion recovers the full Dirichlet $L$-function $L(s, \chi_1 \chi_2^{-1})$. -/
@[simp, grind =]
lemma dirichletPartialL_empty {N : ℕ} [NeZero N] (χ₁ χ₂ : DirichletCharacter ℂ N) (s : ℂ) :
    dirichletPartialL ∅ χ₁ χ₂ s = DirichletCharacter.LFunction (χ₁ * χ₂⁻¹) s := by
  simp [dirichletPartialL]

/-- Every Satake parameter of a Dirichlet character satisfies the strict Jacquet–Shalika local
bound $|\alpha| < (\mathrm{N}v)^{1/2}$. -/
theorem dirichletSatake_norm_lt_rpow_half {N : ℕ} (χ : DirichletCharacter ℂ N)
    (v : HeightOneSpectrum (𝓞 ℚ)) {α : ℂ} (hα : α ∈ dirichletSatake χ v) :
    ‖α‖ < (Ideal.absNorm v.asIdeal : ℝ) ^ (1 / 2 : ℝ) := by
  rw [mem_dirichletSatake_iff] at hα
  subst hα
  have hle : ‖χ (Rat.HeightOneSpectrum.primesEquiv v : ℕ)‖ ≤ 1 :=
    DirichletCharacter.norm_le_one χ _
  have hgt : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [absNorm_eq_primesEquiv]
    exact_mod_cast (Rat.HeightOneSpectrum.primesEquiv v).2.one_lt
  have hrpow : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) ^ (1 / 2 : ℝ) := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt hgt (by norm_num : (0 : ℝ) < 1 / 2)
  exact lt_of_le_of_lt hle hrpow

private lemma dirichlet_inv_apply_eq_conj {N : ℕ} (χ : DirichletCharacter ℂ N) (a : ZMod N) :
    χ⁻¹ a = starRingEnd ℂ (χ a) := by
  rw [MulChar.inv_apply_eq_inv']
  by_cases hu : IsUnit a
  · obtain ⟨u, rfl⟩ := hu
    have hnorm : ‖χ u‖ = 1 := DirichletCharacter.unit_norm_eq_one χ u
    have hmul : χ u * starRingEnd ℂ (χ u) = 1 := by
      rw [Complex.mul_conj', hnorm]; simp
    exact inv_eq_of_mul_eq_one_right hmul
  · rw [MulChar.map_nonunit χ hu, inv_zero, map_zero]

private lemma dirichlet_local_factor_ne_zero {N : ℕ} (χ : DirichletCharacter ℂ N)
    (v : HeightOneSpectrum (𝓞 ℚ)) {w : ℂ} (hw : 0 < w.re) :
    1 - χ (Rat.HeightOneSpectrum.primesEquiv v : ℕ) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-w) ≠ 0 := by
  have hq_gt : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [absNorm_eq_primesEquiv]
    exact_mod_cast (Rat.HeightOneSpectrum.primesEquiv v).2.one_lt
  have hq_pos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by linarith
  have hnorm_cpow : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-w)‖ =
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-w.re) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq_pos, Complex.neg_re]
  have hlt1 : (Ideal.absNorm v.asIdeal : ℝ) ^ (-w.re) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt hq_gt (neg_lt_zero.mpr hw)
  have hnorm_lt :
      ‖χ (Rat.HeightOneSpectrum.primesEquiv v : ℕ) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-w)‖ < 1 := by
    rw [norm_mul, hnorm_cpow]
    calc ‖χ (Rat.HeightOneSpectrum.primesEquiv v : ℕ)‖ * (Ideal.absNorm v.asIdeal : ℝ) ^ (-w.re)
        ≤ 1 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-w.re) :=
          mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _)
            (Real.rpow_nonneg hq_pos.le _)
      _ < 1 := by simpa using hlt1
  intro h0
  have heq : χ (Rat.HeightOneSpectrum.primesEquiv v : ℕ) *
      (Ideal.absNorm v.asIdeal : ℂ) ^ (-w) = 1 := (sub_eq_zero.mp h0).symm
  rw [heq, norm_one] at hnorm_lt
  exact lt_irrefl 1 hnorm_lt

private lemma hasProd_ite_finset {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℂ) :
    HasProd (fun a ↦ if a ∈ S then f a else 1) (∏ a ∈ S, f a) := by
  rw [HasProd]
  refine tendsto_atTop_of_eventually_const (i₀ := S) fun T hST ↦ ?_
  calc ∏ a ∈ T, (if a ∈ S then f a else 1)
      = ∏ a ∈ T ∩ S, f a := Finset.prod_ite_mem T S f
    _ = ∏ a ∈ S, f a := by rw [Finset.inter_eq_right.mpr hST]

private lemma continuousAt_dirichlet_finset_factor {N : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (χ : DirichletCharacter ℂ N) (w : ℂ) :
    ContinuousAt
      (fun s : ℂ ↦ ∏ v ∈ S,
        (1 - χ (Rat.HeightOneSpectrum.primesEquiv v : ℕ) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))
      w := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert v t hv ih =>
    have hq_pos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
      rw [absNorm_eq_primesEquiv]
      exact_mod_cast (Rat.HeightOneSpectrum.primesEquiv v).2.pos
    have hre : (0 : ℝ) < ((Ideal.absNorm v.asIdeal : ℂ)).re := by simpa using hq_pos
    have hv_cont : ContinuousAt
        (fun s : ℂ ↦ 1 - χ (Rat.HeightOneSpectrum.primesEquiv v : ℕ) *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) w :=
      continuousAt_const.sub
        (continuousAt_const.mul (continuousAt_const.cpow continuousAt_neg (Or.inl hre)))
    have hfn :
        (fun s : ℂ ↦ ∏ u ∈ insert v t,
          (1 - χ (Rat.HeightOneSpectrum.primesEquiv u : ℕ) *
            (Ideal.absNorm u.asIdeal : ℂ) ^ (-s))) =
          fun s : ℂ ↦
            (1 - χ (Rat.HeightOneSpectrum.primesEquiv v : ℕ) *
              (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) *
            ∏ u ∈ t,
              (1 - χ (Rat.HeightOneSpectrum.primesEquiv u : ℕ) *
                (Ideal.absNorm u.asIdeal : ℂ) ^ (-s)) :=
      funext fun s ↦ Finset.prod_insert hv
    rw [hfn]
    exact hv_cont.mul ih

/-- **Canonical $\mathrm{GL}_1(\mathbb{A}_\mathbb{Q})$ Rankin–Selberg Isobaric Family**:
Dirichlet characters of any positive level $N$ form a Rankin–Selberg isobaric family over
$\mathbb{Q}$, proved unconditionally under standard Lean axioms from Mathlib's Euler product,
analytic continuation, trivial-character residue at $s = 1$, and nonvanishing on
$\mathrm{Re}(s) \ge 1$. -/
theorem isRankinSelbergIsobaricFamily_dirichlet (N : ℕ) [NeZero N] :
    IsRankinSelbergIsobaricFamily
      (fun _ : DirichletCharacter ℂ N ↦ dirichletRamifiedPrimes N)
      (dirichletSatake (N := N))
      (dirichletPartialL (N := N)) := by
  classical
  rw [isRankinSelbergIsobaricFamily_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro S χ₁ χ₂ s _ _ hs
    rw [dirichletPartialL_def]
    let χ : DirichletCharacter ℂ N := χ₁ * χ₂⁻¹
    have hL_eq : DirichletCharacter.LFunction χ s = LSeries (χ ·) s :=
      DirichletCharacter.LFunction_eq_LSeries χ hs
    have hfull_primes :
        HasProd (fun p : Nat.Primes ↦ (1 - χ p * (p : ℂ) ^ (-s))⁻¹)
          (DirichletCharacter.LFunction χ s) := by
      rw [hL_eq]
      exact DirichletCharacter.LSeries_eulerProduct_hasProd χ hs
    have hfull :
        HasProd
          (fun v : HeightOneSpectrum (𝓞 ℚ) ↦
            (1 - χ (Rat.HeightOneSpectrum.primesEquiv v : ℕ) *
              (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹)
          (DirichletCharacter.LFunction χ s) := by
      have hcomp := (Equiv.hasProd_iff (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ))).mpr
        hfull_primes
      exact hcomp.congr_fun fun v ↦ by simp [absNorm_eq_primesEquiv]
    have hfin :
        HasProd
          (fun v : HeightOneSpectrum (𝓞 ℚ) ↦
            if v ∈ S then
              1 - χ (Rat.HeightOneSpectrum.primesEquiv v : ℕ) *
                (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)
            else 1)
          (∏ v ∈ S,
            (1 - χ (Rat.HeightOneSpectrum.primesEquiv v : ℕ) *
              (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) :=
      hasProd_ite_finset S _
    refine (hfull.mul hfin).congr_fun fun v ↦ ?_
    by_cases hv : v ∈ S
    · simp only [hv, ↓reduceIte]
      exact (inv_mul_cancel₀ (dirichlet_local_factor_ne_zero χ v (by linarith))).symm
    · simp only [hv, ↓reduceIte, mul_one, dirichletSatake_def, Multiset.map_singleton,
        invRankinSelbergLocalFactor_singleton]
      congr 2
      simp only [χ, MulChar.mul_apply, dirichlet_inv_apply_eq_conj]
  · intro S χ _
    have htriv : χ * χ⁻¹ = 1 := mul_inv_cancel χ
    have hres := DirichletCharacter.LFunctionTrivChar_residue_one (N := N)
    let c₁ : ℝ := ∏ p ∈ N.primeFactors, (1 - (p : ℝ)⁻¹)
    have hc₁_pos : 0 < c₁ := by
      refine Finset.prod_pos fun p hp ↦ ?_
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
      have hinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
      linarith
    have hc₁_cast : (c₁ : ℂ) = ∏ p ∈ N.primeFactors, (1 - (p : ℂ)⁻¹) := by
      simp [c₁]
    let fS : HeightOneSpectrum (𝓞 ℚ) → ℝ := fun v ↦
      if IsUnit ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ZMod N) then
        1 - (Ideal.absNorm v.asIdeal : ℝ)⁻¹
      else 1
    let c₂ : ℝ := ∏ v ∈ S, fS v
    have hc₂_pos : 0 < c₂ := by
      refine Finset.prod_pos fun v _ ↦ ?_
      dsimp only [fS]
      split_ifs
      · have hq1 : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
          rw [absNorm_eq_primesEquiv]
          exact_mod_cast (Rat.HeightOneSpectrum.primesEquiv v).2.one_lt
        have hinv : (Ideal.absNorm v.asIdeal : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
        linarith
      · norm_num
    have hc₂_cast :
        (c₂ : ℂ) =
          ∏ v ∈ S,
            (1 - (1 : DirichletCharacter ℂ N) (Rat.HeightOneSpectrum.primesEquiv v : ℕ) *
              (Ideal.absNorm v.asIdeal : ℂ) ^ (-1 : ℂ)) := by
      simp only [c₂, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      dsimp only [fS]
      rw [Complex.cpow_neg_one]
      by_cases hu : IsUnit ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ZMod N)
      · simp [hu, MulChar.one_apply hu]
      · simp [hu, MulChar.map_nonunit (1 : DirichletCharacter ℂ N) hu]
    refine ⟨c₁ * c₂, mul_pos hc₁_pos hc₂_pos, ?_⟩
    have hcontS :
        Tendsto
          (fun s : ℂ ↦ ∏ v ∈ S,
            (1 - (1 : DirichletCharacter ℂ N) (Rat.HeightOneSpectrum.primesEquiv v : ℕ) *
              (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))
          (𝓝[≠] (1 : ℂ)) (𝓝 (c₂ : ℂ)) := by
      rw [hc₂_cast]
      exact (continuousAt_dirichlet_finset_factor S 1 1).tendsto.mono_left nhdsWithin_le_nhds
    have hres' :
        Tendsto (fun s : ℂ ↦ (s - 1) * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) s)
          (𝓝[≠] (1 : ℂ)) (𝓝 (c₁ : ℂ)) := by
      rw [hc₁_cast]
      exact hres
    have hmul := hres'.mul hcontS
    rw [← Complex.ofReal_mul] at hmul
    refine hmul.congr fun s ↦ ?_
    simp only [dirichletPartialL_def, htriv, mul_assoc]
  · intro S χ₁ χ₂ w _ _ hw hor
    have hor' : χ₁ * χ₂⁻¹ ≠ 1 ∨ w ≠ 1 := by
      rcases hor with hne | hw1
      · exact Or.inl fun h1 ↦ hne (mul_inv_eq_one.mp h1)
      · exact Or.inr hw1
    have hL_cont : ContinuousAt (DirichletCharacter.LFunction (χ₁ * χ₂⁻¹)) w :=
      (DirichletCharacter.differentiableAt_LFunction (χ₁ * χ₂⁻¹) w hor'.symm).continuousAt
    have hS_cont := continuousAt_dirichlet_finset_factor S (χ₁ * χ₂⁻¹) w
    have hL_ne : DirichletCharacter.LFunction (χ₁ * χ₂⁻¹) w ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ₁ * χ₂⁻¹) hor' hw
    have hS_ne :
        (∏ v ∈ S,
          (1 - (χ₁ * χ₂⁻¹) (Rat.HeightOneSpectrum.primesEquiv v : ℕ) *
            (Ideal.absNorm v.asIdeal : ℂ) ^ (-w))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun v _ ↦
        dirichlet_local_factor_ne_zero (χ₁ * χ₂⁻¹) v (by linarith)
    exact ⟨hL_cont.mul hS_cont, mul_ne_zero hL_ne hS_ne⟩

end DirichletIsobaricFamily

section ConcreteWitnesses

/-! ### Explicit Characters Modulo 3 and Modulo 5 -/

private def zmodThreeVal (x : ZMod 3) : ℂ :=
  if x = 1 then 1 else if x = 2 then -1 else 0

private lemma zmodThreeVal_mul (a b : ZMod 3) :
    zmodThreeVal (a * b) = zmodThreeVal a * zmodThreeVal b := by
  have hcases : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  have h02 : (0 : ZMod 3) ≠ 2 := by decide
  have h22 : (2 : ZMod 3) * 2 = 1 := by decide
  rcases hcases a with rfl | rfl | rfl <;> rcases hcases b with rfl | rfl | rfl <;>
    simp [zmodThreeVal, h21, h01, h02, h22]

/-- The unique nontrivial quadratic Dirichlet character modulo $3$, sending $1 \mapsto 1$,
$2 \mapsto -1$, and $0 \mapsto 0$. -/
def dirichletCharModThree : DirichletCharacter ℂ 3 where
  toFun := zmodThreeVal
  map_one' := by simp [zmodThreeVal]
  map_mul' := zmodThreeVal_mul
  map_nonunit' a ha := by
    have hcases : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
    rcases hcases with rfl | rfl | rfl
    · simp [zmodThreeVal, show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide]
    · exact absurd isUnit_one ha
    · exact absurd (⟨{ val := 2, inv := 2, val_inv := by decide, inv_val := by decide }, rfl⟩ :
        IsUnit (2 : ZMod 3)) ha

/-- Pointwise evaluation formula for `PaperLib.AutomorphicForm.dirichletCharModThree`. -/
lemma dirichletCharModThree_def (x : ZMod 3) :
    dirichletCharModThree x = if x = 1 then 1 else if x = 2 then -1 else 0 := by rfl

/-- Evaluation of `PaperLib.AutomorphicForm.dirichletCharModThree` at $2 \pmod 3$. -/
@[simp, grind =]
lemma dirichletCharModThree_apply_two : dirichletCharModThree (2 : ZMod 3) = -1 := by
  simp [dirichletCharModThree_def, show (2 : ZMod 3) ≠ 1 by decide]

/-- `PaperLib.AutomorphicForm.dirichletCharModThree` is nontrivial. -/
theorem dirichletCharModThree_ne_one : dirichletCharModThree ≠ 1 := by
  intro h
  have h2 : dirichletCharModThree (2 : ZMod 3) = (1 : DirichletCharacter ℂ 3) (2 : ZMod 3) :=
    congrArg (fun χ : DirichletCharacter ℂ 3 ↦ χ (2 : ZMod 3)) h
  have hu : IsUnit (2 : ZMod 3) :=
    ⟨{ val := 2, inv := 2, val_inv := by decide, inv_val := by decide }, rfl⟩
  rw [dirichletCharModThree_apply_two, MulChar.one_apply hu] at h2
  norm_num at h2

/-- `PaperLib.AutomorphicForm.dirichletCharModThree` squares to the trivial character. -/
theorem dirichletCharModThree_mul_self :
    dirichletCharModThree * dirichletCharModThree = 1 := by
  apply MulChar.ext'
  intro x
  rw [MulChar.mul_apply]
  have hcases : x = 0 ∨ x = 1 ∨ x = 2 := by revert x; decide
  rcases hcases with rfl | rfl | rfl
  · rw [MulChar.map_nonunit _ not_isUnit_zero, MulChar.map_nonunit _ not_isUnit_zero, mul_zero]
  · simp [MulChar.map_one]
  · have hu : IsUnit (2 : ZMod 3) :=
      ⟨{ val := 2, inv := 2, val_inv := by decide, inv_val := by decide }, rfl⟩
    rw [MulChar.one_apply hu]; norm_num [dirichletCharModThree_apply_two]

/-- `PaperLib.AutomorphicForm.dirichletCharModThree` is quadratic (self-dual):
$\chi_3^{-1} = \chi_3$. -/
theorem dirichletCharModThree_inv : dirichletCharModThree⁻¹ = dirichletCharModThree :=
  inv_eq_of_mul_eq_one_right dirichletCharModThree_mul_self

private def zmodFiveVal (x : ZMod 5) : ℂ :=
  if x = 1 then 1
  else if x = 2 then Complex.I
  else if x = 4 then -1
  else if x = 3 then -Complex.I
  else 0

private lemma zmodFiveVal_mul (a b : ZMod 5) :
    zmodFiveVal (a * b) = zmodFiveVal a * zmodFiveVal b := by
  have hcases : ∀ x : ZMod 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
  have hmul :
      (2 : ZMod 5) * 2 = 4 ∧ (2 : ZMod 5) * 3 = 1 ∧ (2 : ZMod 5) * 4 = 3 ∧
      (3 : ZMod 5) * 2 = 1 ∧ (3 : ZMod 5) * 3 = 4 ∧ (3 : ZMod 5) * 4 = 2 ∧
      (4 : ZMod 5) * 2 = 3 ∧ (4 : ZMod 5) * 3 = 2 ∧ (4 : ZMod 5) * 4 = 1 := by decide
  have h0 : zmodFiveVal 0 = 0 := by simp [zmodFiveVal, show (0 : ZMod 5) ≠ 1 by decide,
    show (0 : ZMod 5) ≠ 2 by decide, show (0 : ZMod 5) ≠ 3 by decide,
    show (0 : ZMod 5) ≠ 4 by decide]
  have h1 : zmodFiveVal 1 = 1 := by simp [zmodFiveVal]
  have h2 : zmodFiveVal 2 = Complex.I := by
    simp [zmodFiveVal, show (2 : ZMod 5) ≠ 1 by decide]
  have h3 : zmodFiveVal 3 = -Complex.I := by
    simp [zmodFiveVal, show (3 : ZMod 5) ≠ 1 by decide,
      show (3 : ZMod 5) ≠ 2 by decide, show (3 : ZMod 5) ≠ 4 by decide]
  have h4 : zmodFiveVal 4 = -1 := by
    simp [zmodFiveVal, show (4 : ZMod 5) ≠ 1 by decide, show (4 : ZMod 5) ≠ 2 by decide]
  rcases hcases a with rfl | rfl | rfl | rfl | rfl <;>
    rcases hcases b with rfl | rfl | rfl | rfl | rfl <;>
    simp [hmul, h0, h1, h2, h3, h4]

/-- A quartic Dirichlet character modulo $5$ sending $1 \mapsto 1$, $2 \mapsto i$, $4 \mapsto -1$,
$3 \mapsto -i$, and $0 \mapsto 0$, providing a concrete non-self-dual $\mathrm{GL}_1$ cuspidal
representation. -/
def dirichletCharModFive : DirichletCharacter ℂ 5 where
  toFun := zmodFiveVal
  map_one' := by simp [zmodFiveVal]
  map_mul' := zmodFiveVal_mul
  map_nonunit' a ha := by
    have hcases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by revert a; decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · simp [zmodFiveVal, show (0 : ZMod 5) ≠ 1 by decide, show (0 : ZMod 5) ≠ 2 by decide,
        show (0 : ZMod 5) ≠ 3 by decide, show (0 : ZMod 5) ≠ 4 by decide]
    · exact absurd isUnit_one ha
    · exact absurd (⟨{ val := 2, inv := 3, val_inv := by decide, inv_val := by decide }, rfl⟩ :
        IsUnit (2 : ZMod 5)) ha
    · exact absurd (⟨{ val := 3, inv := 2, val_inv := by decide, inv_val := by decide }, rfl⟩ :
        IsUnit (3 : ZMod 5)) ha
    · exact absurd (⟨{ val := 4, inv := 4, val_inv := by decide, inv_val := by decide }, rfl⟩ :
        IsUnit (4 : ZMod 5)) ha

/-- Pointwise evaluation formula for `PaperLib.AutomorphicForm.dirichletCharModFive`. -/
lemma dirichletCharModFive_def (x : ZMod 5) :
    dirichletCharModFive x =
      if x = 1 then 1
      else if x = 2 then Complex.I
      else if x = 4 then -1
      else if x = 3 then -Complex.I
      else 0 := by rfl

/-- Evaluation of `PaperLib.AutomorphicForm.dirichletCharModFive` at $2 \pmod 5$. -/
@[simp, grind =]
lemma dirichletCharModFive_apply_two : dirichletCharModFive (2 : ZMod 5) = Complex.I := by
  simp [dirichletCharModFive_def, show (2 : ZMod 5) ≠ 1 by decide]

/-- `PaperLib.AutomorphicForm.dirichletCharModFive` is not self-dual: $\chi_5 \ne \chi_5^{-1}$. -/
theorem dirichletCharModFive_ne_inv : dirichletCharModFive ≠ dirichletCharModFive⁻¹ := by
  intro h
  have h2 : dirichletCharModFive (2 : ZMod 5) = dirichletCharModFive⁻¹ (2 : ZMod 5) :=
    congrArg (fun χ : DirichletCharacter ℂ 5 ↦ χ (2 : ZMod 5)) h
  rw [MulChar.inv_apply_eq_inv', dirichletCharModFive_apply_two, Complex.inv_I] at h2
  have him := congrArg Complex.im h2
  norm_num at him

/-- The square of `PaperLib.AutomorphicForm.dirichletCharModFive` is nontrivial. -/
theorem dirichletCharModFive_sq_ne_one :
    dirichletCharModFive * dirichletCharModFive ≠ 1 := by
  intro h
  exact dirichletCharModFive_ne_inv (inv_eq_of_mul_eq_one_right h).symm

/-! ### Witness 1: Concrete 2-Character Isobaric Mixture $\Pi =
  \mathbf{1}^{\boxplus 2} \boxplus \chi_3$ -/

/-- **Concrete 2-Character Isobaric Mixture Witness**: on `DirichletCharacter ℂ 3`, the mixture
$P = \mathbf{1}^{\boxplus 2} \boxplus \chi_3$ has exact Gram inner products $2, 1, 5$, exact
complex pole orders $2, 1, 5$ at $s = 1$, asymptotic log-pole self-pairing limit $5$, and cannot
match the Satake multisets of any single Dirichlet character outside any finite set $S$ containing
the prime $3$. -/
private theorem isobaricMixture_two_one_witness
    (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (hS : dirichletRamifiedPrimes 3 ⊆ S) :
    let P : IsobaricSum (DirichletCharacter ℂ 3) :=
      Finsupp.single (1 : DirichletCharacter ℂ 3) 2 + Finsupp.single dirichletCharModThree 1
    isobaricInner P (Finsupp.single (1 : DirichletCharacter ℂ 3) 1) = 2 ∧
    isobaricInner P (Finsupp.single dirichletCharModThree 1) = 1 ∧
    isobaricInner P P = 5 ∧
    HasComplexPoleOrderAtOne
      (isobaricPartialL dirichletPartialL S P (Finsupp.single (1 : DirichletCharacter ℂ 3) 1)) 2 ∧
    HasComplexPoleOrderAtOne
      (isobaricPartialL dirichletPartialL S P (Finsupp.single dirichletCharModThree 1)) 1 ∧
    HasComplexPoleOrderAtOne (isobaricPartialL dirichletPartialL S P P) 5 ∧
    Tendsto
      (logPoleRatio (isobaricPartialL dirichletPartialL S P P) (partialDedekindZeta ℚ S))
      (𝓝[>] (1 : ℝ)) (𝓝 (5 : ℝ)) ∧
    ∀ χ : DirichletCharacter ℂ 3,
      ¬ (∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ S →
        isobaricSatakeMultiset dirichletSatake P v = dirichletSatake χ v) := by
  classical
  intro P
  have hF := isRankinSelbergIsobaricFamily_dirichlet 3
  have hne : dirichletCharModThree ≠ 1 := dirichletCharModThree_ne_one
  have hram_all : ∀ Q : IsobaricSum (DirichletCharacter ℂ 3),
      isobaricRamifiedPrimes
        (fun _ : DirichletCharacter ℂ 3 ↦ dirichletRamifiedPrimes 3) Q ⊆ S := by
    intro Q v hv
    rw [isobaricRamifiedPrimes_def, Finset.mem_biUnion] at hv
    rcases hv with ⟨_, _, hvm⟩
    exact hS hvm
  have h1 : isobaricInner P (Finsupp.single (1 : DirichletCharacter ℂ 3) 1) = 2 := by
    simp [P, Finsupp.single_eq_of_ne hne.symm]
  have h2 : isobaricInner P (Finsupp.single dirichletCharModThree 1) = 1 := by
    simp [P, Finsupp.single_eq_of_ne hne]
  have h5 : isobaricInner P P = 5 := by
    simp [P, Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hne.symm]
  have hp2 : HasComplexPoleOrderAtOne
      (isobaricPartialL dirichletPartialL S P
        (Finsupp.single (1 : DirichletCharacter ℂ 3) 1)) 2 := by
    simpa [h1] using hasComplexPoleOrderAtOne_isobaricPartialL hF (hram_all P)
      (hram_all (Finsupp.single 1 1))
  have hp1 : HasComplexPoleOrderAtOne
      (isobaricPartialL dirichletPartialL S P (Finsupp.single dirichletCharModThree 1)) 1 := by
    simpa [h2] using hasComplexPoleOrderAtOne_isobaricPartialL hF (hram_all P)
      (hram_all (Finsupp.single dirichletCharModThree 1))
  have hp5 : HasComplexPoleOrderAtOne (isobaricPartialL dirichletPartialL S P P) 5 := by
    simpa [h5] using hasComplexPoleOrderAtOne_isobaricPartialL hF (hram_all P) (hram_all P)
  have hlog : Tendsto
      (logPoleRatio (isobaricPartialL dirichletPartialL S P P) (partialDedekindZeta ℚ S))
      (𝓝[>] (1 : ℝ)) (𝓝 (5 : ℝ)) := by
    simpa [h5] using tendsto_logPoleRatio_isobaricPartialL hF (hram_all P) (hram_all P)
  have hsum_ge : 2 ≤ P.sum fun _ m ↦ m := by
    have hsum_eq : (P.sum fun _ m ↦ m) = 3 := by
      have hadd : (P.sum fun _ m ↦ m) =
          ((Finsupp.single (1 : DirichletCharacter ℂ 3) 2).sum fun _ m ↦ m) +
            ((Finsupp.single dirichletCharModThree 1).sum fun _ m ↦ m) :=
        Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      rw [hadd]
      simp
    omega
  refine ⟨h1, h2, h5, hp2, hp1, hp5, hlog, fun χ ↦
    not_satake_eq_single_of_two_le_sum hF hsum_ge χ⟩

/-! ### Witness 2: Self-Duality Dichotomy (Mod 3 Quadratic vs. Mod 5 Quartic) -/

/-- **Concrete Self-Dual Witness (Mod 3)**: for the quadratic character $\chi_3 \pmod 3$, the
factorization $L^S(\sigma, \chi_3 \times (\chi_3^{-1})^\vee) = L^S(\sigma, \mathbf{1} \times
\mathbf{1}^\vee) \cdot 1$ has $(p_{\mathrm{sym}}, p_{\wedge}) = (1, 0)$, verifying
$\chi_3 = \chi_3^{-1}$ via `PaperLib.AutomorphicForm.selfDual_iff_sym2_xor_wedge2_simple_pole`. -/
theorem selfDual_witness_dirichlet_three
    (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (hS : dirichletRamifiedPrimes 3 ⊆ S) :
    (∀ σ : ℝ, 1 < σ →
      dirichletPartialL S dirichletCharModThree dirichletCharModThree⁻¹ (σ : ℂ) =
        dirichletPartialL S (1 : DirichletCharacter ℂ 3) 1 (σ : ℂ) * (1 : ℂ)) ∧
    HasRealPoleOrderAtOne (dirichletPartialL S (1 : DirichletCharacter ℂ 3) 1) (1 : ℤ) ∧
    HasRealPoleOrderAtOne (fun _ : ℂ ↦ (1 : ℂ)) (0 : ℤ) ∧
    dirichletCharModThree = dirichletCharModThree⁻¹ := by
  classical
  have hF := isRankinSelbergIsobaricFamily_dirichlet 3
  have hsym : HasRealPoleOrderAtOne (dirichletPartialL S (1 : DirichletCharacter ℂ 3) 1)
      ((1 : ℕ) : ℤ) := by
    simpa using (hasComplexPoleOrderAtOne_partialL hF (a := (1 : DirichletCharacter ℂ 3))
      (b := 1) hS hS).toReal
  have hwedge : HasRealPoleOrderAtOne (fun _ : ℂ ↦ (1 : ℂ)) ((0 : ℕ) : ℤ) :=
    hasRealPoleOrderAtOne_one
  have hfac : ∀ σ : ℝ, 1 < σ →
      dirichletPartialL S dirichletCharModThree dirichletCharModThree⁻¹ (σ : ℂ) =
        dirichletPartialL S (1 : DirichletCharacter ℂ 3) 1 (σ : ℂ) * (1 : ℂ) := by
    intro σ _
    simp only [dirichletPartialL_def, inv_inv, dirichletCharModThree_mul_self, inv_one, mul_one]
  have hiff := selfDual_iff_sym2_xor_wedge2_simple_pole (dual := Inv.inv) hF hS hS
    hsym hwedge hfac
  exact ⟨hfac, hsym, hwedge, hiff.mpr (Or.inl ⟨rfl, rfl⟩)⟩

/-- **Concrete Non-Self-Dual Witness (Mod 5)**: for the quartic character $\chi_5 \pmod 5$, the
factorization $L^S(\sigma, \chi_5 \times (\chi_5^{-1})^\vee) = L^S(\sigma, \chi_5^2 \times
\mathbf{1}^\vee) \cdot 1$ has $(p_{\mathrm{sym}}, p_{\wedge}) = (0, 0)$, verifying
$\chi_5 \ne \chi_5^{-1}$ via
`PaperLib.AutomorphicForm.not_selfDual_iff_sym2_and_wedge2_pole_zero`. -/
theorem not_selfDual_witness_dirichlet_five
    (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (hS : dirichletRamifiedPrimes 5 ⊆ S) :
    (∀ σ : ℝ, 1 < σ →
      dirichletPartialL S dirichletCharModFive dirichletCharModFive⁻¹ (σ : ℂ) =
        dirichletPartialL S (dirichletCharModFive * dirichletCharModFive) 1 (σ : ℂ) * (1 : ℂ)) ∧
    HasRealPoleOrderAtOne
      (dirichletPartialL S (dirichletCharModFive * dirichletCharModFive) 1) (0 : ℤ) ∧
    HasRealPoleOrderAtOne (fun _ : ℂ ↦ (1 : ℂ)) (0 : ℤ) ∧
    dirichletCharModFive ≠ dirichletCharModFive⁻¹ := by
  classical
  have hF := isRankinSelbergIsobaricFamily_dirichlet 5
  have hsym : HasRealPoleOrderAtOne
      (dirichletPartialL S (dirichletCharModFive * dirichletCharModFive) 1) ((0 : ℕ) : ℤ) := by
    simpa [dirichletCharModFive_sq_ne_one] using
      (hasComplexPoleOrderAtOne_partialL hF
        (a := dirichletCharModFive * dirichletCharModFive) (b := 1) hS hS).toReal
  have hwedge : HasRealPoleOrderAtOne (fun _ : ℂ ↦ (1 : ℂ)) ((0 : ℕ) : ℤ) :=
    hasRealPoleOrderAtOne_one
  have hfac : ∀ σ : ℝ, 1 < σ →
      dirichletPartialL S dirichletCharModFive dirichletCharModFive⁻¹ (σ : ℂ) =
        dirichletPartialL S (dirichletCharModFive * dirichletCharModFive) 1 (σ : ℂ) * (1 : ℂ) := by
    intro σ _
    simp [dirichletPartialL_def]
  have hiff := not_selfDual_iff_sym2_and_wedge2_pole_zero (dual := Inv.inv) hF hS hS
    hsym hwedge hfac
  exact ⟨hfac, hsym, hwedge, hiff.mpr ⟨rfl, rfl⟩⟩

/-! ### Witness 3: Explicit Infinite Density-Zero Prime Set & Naive vs. Cauchy–Schwarz Tolerance -/

/-- Recursively constructed strictly increasing sequence of rational primes satisfying
$p_k \ge 2^{k + 1}$. -/
noncomputable def sparsePrimeSeq : ℕ → ℕ
  | 0 => Nat.find (Nat.exists_infinite_primes 2)
  | k + 1 =>
    Nat.find (Nat.exists_infinite_primes (max (sparsePrimeSeq k + 1) (2 ^ (k + 2))))

/-- Base case formula for `PaperLib.AutomorphicForm.sparsePrimeSeq`. -/
lemma sparsePrimeSeq_zero :
    sparsePrimeSeq 0 = Nat.find (Nat.exists_infinite_primes 2) := by rfl

/-- Step formula for `PaperLib.AutomorphicForm.sparsePrimeSeq`. -/
lemma sparsePrimeSeq_succ (k : ℕ) :
    sparsePrimeSeq (k + 1) =
      Nat.find (Nat.exists_infinite_primes (max (sparsePrimeSeq k + 1) (2 ^ (k + 2)))) := by rfl

/-- Each term of `PaperLib.AutomorphicForm.sparsePrimeSeq` is prime and satisfies
$2^{k + 1} \le p_k$. -/
theorem sparsePrimeSeq_spec :
    ∀ k : ℕ, 2 ^ (k + 1) ≤ sparsePrimeSeq k ∧ (sparsePrimeSeq k).Prime
  | 0 => Nat.find_spec (Nat.exists_infinite_primes 2)
  | k + 1 => by
    have hs := Nat.find_spec
      (Nat.exists_infinite_primes (max (sparsePrimeSeq k + 1) (2 ^ (k + 2))))
    exact ⟨le_trans (le_max_right _ _) hs.1, hs.2⟩

/-- `PaperLib.AutomorphicForm.sparsePrimeSeq` is strictly increasing. -/
theorem sparsePrimeSeq_strictMono : StrictMono sparsePrimeSeq :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have hs := Nat.find_spec
      (Nat.exists_infinite_primes (max (sparsePrimeSeq k + 1) (2 ^ (k + 2))))
    have hge : sparsePrimeSeq k + 1 ≤ sparsePrimeSeq (k + 1) :=
      le_trans (le_max_left _ _) hs.1
    omega

/-- An explicit infinite, exponentially sparse set of height-one prime ideals of
$\mathcal{O}_{\mathbb{Q}}$ with $p_k \ge 2^{k+1}$ and $p_k < p_{k+1}$. -/
noncomputable def sparseRationalPrimes : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  Set.range fun k : ℕ ↦
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm
      ⟨sparsePrimeSeq k, (sparsePrimeSeq_spec k).2⟩

/-- Defining formula for `PaperLib.AutomorphicForm.sparseRationalPrimes`. -/
lemma sparseRationalPrimes_def :
    sparseRationalPrimes =
      Set.range fun k : ℕ ↦
        (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm
          ⟨sparsePrimeSeq k, (sparsePrimeSeq_spec k).2⟩ := by rfl

private lemma sparseRationalPrimes_map_injective :
    Function.Injective fun k : ℕ ↦
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm
        ⟨sparsePrimeSeq k, (sparsePrimeSeq_spec k).2⟩ := by
  intro i j h
  have h1 := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.injective h
  have h2 : sparsePrimeSeq i = sparsePrimeSeq j := congrArg Subtype.val h1
  exact sparsePrimeSeq_strictMono.injective h2

/-- `PaperLib.AutomorphicForm.sparseRationalPrimes` is an infinite set of rational prime ideals. -/
theorem sparseRationalPrimes_infinite : sparseRationalPrimes.Infinite :=
  Set.infinite_range_of_injective sparseRationalPrimes_map_injective

private lemma summable_sparseRationalPrimes_rpow {α : ℝ} (hα : α < 0) :
    Summable fun v : sparseRationalPrimes ↦ (Ideal.absNorm v.1.asIdeal : ℝ) ^ α := by
  let f : ℕ → HeightOneSpectrum (𝓞 ℚ) := fun k ↦
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm
      ⟨sparsePrimeSeq k, (sparsePrimeSeq_spec k).2⟩
  let e : ℕ ≃ sparseRationalPrimes := Equiv.ofBijective
    (fun k ↦ ⟨f k, ⟨k, rfl⟩⟩)
    ⟨fun i j h ↦ sparseRationalPrimes_map_injective (congrArg Subtype.val h),
     fun ⟨_, k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩⟩
  rw [← e.summable_iff]
  have hgeom : Summable fun k : ℕ ↦ ((2 : ℝ) ^ α) * ((2 : ℝ) ^ α) ^ k :=
    (summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) α)
      (by simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hα)).mul_left _
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hgeom
  · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  · have habs : Ideal.absNorm (e k).1.asIdeal = sparsePrimeSeq k := by
      rw [absNorm_eq_primesEquiv]
      have heq : Rat.HeightOneSpectrum.primesEquiv
          ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm
            (⟨sparsePrimeSeq k, (sparsePrimeSeq_spec k).2⟩ : Nat.Primes)) =
          (⟨sparsePrimeSeq k, (sparsePrimeSeq_spec k).2⟩ : Nat.Primes) :=
        Equiv.apply_symm_apply _ _
      exact congrArg Subtype.val heq
    rw [Function.comp_apply, habs]
    have hpow_pos : (0 : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by positivity
    have hle_base : ((2 ^ (k + 1) : ℕ) : ℝ) ≤ (sparsePrimeSeq k : ℝ) := by
      exact_mod_cast (sparsePrimeSeq_spec k).1
    calc (sparsePrimeSeq k : ℝ) ^ α
        ≤ ((2 ^ (k + 1) : ℕ) : ℝ) ^ α := Real.rpow_le_rpow_of_nonpos hpow_pos hle_base hα.le
      _ = ((2 : ℝ) ^ (k + 1 : ℕ)) ^ α := by push_cast; rfl
      _ = ((2 : ℝ) ^ α) ^ (k + 1 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      _ = (2 : ℝ) ^ α * ((2 : ℝ) ^ α) ^ k := by rw [pow_succ']

/-- `PaperLib.AutomorphicForm.sparseRationalPrimes` has Dirichlet density $0$. -/
theorem hasDirichletDensity_zero_sparseRationalPrimes :
    sparseRationalPrimes.HasDirichletDensity 0 :=
  NumberField.Set.hasDirichletDensity_zero_of_summable
    (summable_sparseRationalPrimes_rpow (by norm_num : (-1 : ℝ) < 0))

/-- **Concrete Density-Zero Tolerance Witness**: on the explicit infinite density-zero set
`PaperLib.AutomorphicForm.sparseRationalPrimes`, (i) the naive Jacquet–Shalika pointwise majorant
$\sum_{\mathfrak{p} \in E} (\mathrm{N}\mathfrak{p})^{1 - \sigma}$ has unbounded finite partial
sums and is unbounded above as $\sigma \to 1^+$, (ii) the unitary Cauchy–Schwarz majorant is
$o(\log(1 / (\sigma - 1)))$, and (iii) finite-place perturbations on any finite set $T$ preserve
exact real-axis pole orders of `PaperLib.AutomorphicForm.dirichletPartialL`. -/
private theorem density_zero_tolerance_witness :
    sparseRationalPrimes.Infinite ∧
    sparseRationalPrimes.HasDirichletDensity 0 ∧
    (∀ M : ℝ, ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
      ∃ T : Finset sparseRationalPrimes,
        M < ∑ v ∈ T, (Ideal.absNorm v.1.asIdeal : ℝ) ^ (1 - σ)) ∧
    ¬ Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] (1 : ℝ))
      (fun σ : ℝ ↦ ∑' v : sparseRationalPrimes, (Ideal.absNorm v.1.asIdeal : ℝ) ^ (1 - σ)) ∧
    Tendsto
      (fun σ : ℝ ↦
        (∑' v : sparseRationalPrimes,
          ‖(1 : ℝ)‖ * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ)) / Real.log (1 / (σ - 1)))
      (𝓝[>] (1 : ℝ)) (𝓝 0) ∧
    (∀ (N : ℕ) [NeZero N] (S T : Finset (HeightOneSpectrum (𝓞 ℚ)))
      (χ₁ χ₂ : DirichletCharacter ℂ N),
      dirichletRamifiedPrimes N ⊆ S →
      HasRealPoleOrderAtOne
        (fun s : ℂ ↦ dirichletPartialL S χ₁ χ₂ s *
          ∏ v ∈ T, invRankinSelbergLocalFactor (dirichletSatake χ₁ v)
            ((dirichletSatake χ₂ v).map (starRingEnd ℂ)) ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))
        (let := Classical.propDecidable; if χ₁ = χ₂ then (1 : ℤ) else 0)) := by
  classical
  have hinf := sparseRationalPrimes_infinite
  have hdens := hasDirichletDensity_zero_sparseRationalPrimes
  have hsum_naive : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
      Summable fun v : sparseRationalPrimes ↦ (Ideal.absNorm v.1.asIdeal : ℝ) ^ (1 - σ) := by
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
    exact summable_sparseRationalPrimes_rpow (sub_neg.mpr hσ)
  have hsum_neg1 : Summable fun v : sparseRationalPrimes ↦
      (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-1 : ℝ) :=
    summable_sparseRationalPrimes_rpow (by norm_num : (-1 : ℝ) < 0)
  have hcs : Tendsto
      (fun σ : ℝ ↦
        (∑' v : sparseRationalPrimes,
          ‖(1 : ℝ)‖ * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ)) / Real.log (1 / (σ - 1)))
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    refine tendsto_density_zero_cauchy_schwarz_div_log_zero hdens (fun _ ↦ (1 : ℝ))
      (C := 1) (by norm_num) ?_
    have hlog_ge : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
        (∑' v : sparseRationalPrimes, (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-1 : ℝ)) ≤
          Real.log (1 / (σ - 1)) :=
      (Real.tendsto_log_one_div_sub_atTop (1 : ℝ)).eventually (Ici_mem_atTop _)
    filter_upwards [self_mem_nhdsWithin, hlog_ge] with σ (hσ : 1 < σ) hM
    have hsum_σ : Summable fun v : sparseRationalPrimes ↦
        (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ) :=
      summable_sparseRationalPrimes_rpow (by linarith)
    refine ⟨by simpa using hsum_σ, ?_⟩
    have hle : (∑' v : sparseRationalPrimes, (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ)) ≤
        ∑' v : sparseRationalPrimes, (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-1 : ℝ) := by
      refine hsum_σ.tsum_le_tsum (fun v ↦ ?_) hsum_neg1
      have hq1 : (1 : ℝ) ≤ (Ideal.absNorm v.1.asIdeal : ℝ) := by
        rw [absNorm_eq_primesEquiv]
        exact_mod_cast (Rat.HeightOneSpectrum.primesEquiv v.1).2.one_lt.le
      exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
    simpa using hle.trans hM
  refine ⟨hinf, hdens, fun M ↦ exists_finset_sum_rpow_one_sub_gt_of_infinite hinf M,
    not_isBoundedUnder_naive_js_majorant hinf hsum_naive, hcs, ?_⟩
  intro N _ S T χ₁ χ₂ hS
  have hF := isRankinSelbergIsobaricFamily_dirichlet N
  have hpole : HasRealPoleOrderAtOne (dirichletPartialL S χ₁ χ₂)
      (if χ₁ = χ₂ then (1 : ℤ) else 0) :=
    (hasComplexPoleOrderAtOne_partialL hF hS hS).toReal
  refine hasRealPoleOrderAtOne_mul_finset_invRankinSelbergLocalFactor hpole T _ _
    (fun v _ α hα ↦ dirichletSatake_norm_lt_rpow_half χ₁ v hα)
    (fun v _ β hβ ↦ ?_)
  rcases Multiset.mem_map.mp hβ with ⟨α, hα, rfl⟩
  simpa using dirichletSatake_norm_lt_rpow_half χ₂ v hα

/-! ### Witness 4: Shifted Isobaric & Adelic $\mathrm{GL}_1(\mathbb{A}_\mathbb{Q})$ Witnesses -/

/-- **Concrete Shifted Isobaric Witness**: for the shifted isobaric sum
$P = (\mathbf{1} \otimes |\det|^{1/2})^{\boxplus 2} \boxplus \chi_3$ on `DirichletCharacter ℂ 3`,
the shifted test partial $L$-function against $(\mathbf{1}, 1/2)$ has exact complex pole order $2$
at $s = 1$, and $P$ is uniquely determined by its shifted Satake multisets outside any finite set
$S$ containing the prime $3$. -/
theorem shifted_isobaric_witness_dirichlet_three
    (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (hS : dirichletRamifiedPrimes 3 ⊆ S) :
    let P : ShiftedIsobaricSum (DirichletCharacter ℂ 3) :=
      Finsupp.single ((1 : DirichletCharacter ℂ 3), (1 / 2 : ℂ)) 2 +
        Finsupp.single (dirichletCharModThree, (0 : ℂ)) 1
    HasComplexPoleOrderAtOne
      (shiftedTestPartialL dirichletPartialL S P (1 : DirichletCharacter ℂ 3) (1 / 2 : ℂ)) 2 ∧
    ∀ Q : ShiftedIsobaricSum (DirichletCharacter ℂ 3),
      (∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ S →
        shiftedSatakeMultiset dirichletSatake P v = shiftedSatakeMultiset dirichletSatake Q v) →
      P = Q := by
  classical
  intro P
  have hF := isRankinSelbergIsobaricFamily_dirichlet 3
  have hP_eval : P ((1 : DirichletCharacter ℂ 3), (1 / 2 : ℂ)) = 2 := by
    simp [P]
  have hmax : ∀ p ∈ P.support, p.2.re ≤ (1 / 2 : ℂ).re := by
    intro p hp
    have hmem : p ∈ (Finsupp.single ((1 : DirichletCharacter ℂ 3), (1 / 2 : ℂ)) 2).support ∪
        (Finsupp.single (dirichletCharModThree, (0 : ℂ)) 1).support :=
      Finsupp.support_add hp
    rcases Finset.mem_union.mp hmem with h1 | h2
    · have hp1 : p = ((1 : DirichletCharacter ℂ 3), (1 / 2 : ℂ)) := by simpa using h1
      subst hp1; exact le_rfl
    · have hp2 : p = (dirichletCharModThree, (0 : ℂ)) := by simpa using h2
      subst hp2; norm_num
  have hSP : shiftedIsobaricRamifiedPrimes
      (fun _ : DirichletCharacter ℂ 3 ↦ dirichletRamifiedPrimes 3) P ⊆ S := by
    intro v hv
    rw [shiftedIsobaricRamifiedPrimes_def, Finset.mem_biUnion] at hv
    rcases hv with ⟨_, _, hvm⟩
    exact hS hvm
  refine ⟨?_, fun Q hsat ↦ shiftedIsobaricSum_eq_of_satake_eq_outside_finset hF hsat⟩
  have hpole := hasComplexPoleOrderAtOne_shiftedTestPartialL hF
    (a₀ := (1 : DirichletCharacter ℂ 3)) (z₀ := (1 / 2 : ℂ)) hmax hSP hS
  rw [hP_eval] at hpole
  exact hpole

private lemma subsingleton_maxUnipotentSubgroup_one (A : Type*) [CommRing A] :
    Subsingleton (maxUnipotentSubgroup A 1) := by
  refine ⟨fun u v ↦ Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦ ?_⟩
  have hij : i = j := Subsingleton.elim i j
  have hu : u.1.val i j = (1 : Matrix (Fin 1) (Fin 1) A) i j := u.2.1 i j hij
  have hv : v.1.val i j = (1 : Matrix (Fin 1) (Fin 1) A) i j := v.2.1 i j hij
  rw [hu, hv]

private lemma subsingleton_rightCosetQuotient_rationalMaxUnipotent_one :
    Subsingleton (RightCosetQuotient (rationalMaxUnipotentSubgroup (𝓞 ℚ) ℚ 1)) := by
  have _ := subsingleton_maxUnipotentSubgroup_one (AdeleRing (𝓞 ℚ) ℚ)
  refine ⟨fun x y ↦ Quotient.inductionOn₂ x y fun a b ↦ ?_⟩
  rw [Subsingleton.elim a b]

/-- **Concrete Adelic Strong Multiplicity One Witness on $\mathrm{GL}_1(\mathbb{A}_\mathbb{Q})$**:
non-vacuous instantiation of
`PaperLib.AutomorphicForm.strong_multiplicity_one_adelic_of_satake_eq_outside_finset` at rank $1$
($m = 0$)
with the Dirichlet family modulo $3$, the nonzero $1$-dimensional subspace
$V = \mathbb{C} \cdot \mathbf{1}$ of functions on $\mathrm{GL}_1(\mathbb{A}_\mathbb{Q})$, the
Dirac measure on $U_1(\mathbb{Q}) \backslash U_1(\mathbb{A}_\mathbb{Q})$, and the trivial additive
character $\psi = 1$. -/
theorem strong_multiplicity_one_adelic_witness_gl1 :
    let _ : MeasurableSpace (RightCosetQuotient (rationalMaxUnipotentSubgroup (𝓞 ℚ) ℚ 1)) := ⊤
    let V : Submodule ℂ (GL (Fin 1) (AdeleRing (𝓞 ℚ) ℚ) → ℂ) :=
      Submodule.span ℂ {fun _ ↦ (1 : ℂ)}
    let μU : Measure (RightCosetQuotient (rationalMaxUnipotentSubgroup (𝓞 ℚ) ℚ 1)) :=
      Measure.dirac (Quotient.mk _ 1)
    let ψ : AddChar (AdeleRing (𝓞 ℚ) ℚ) Circle := 1
    V ≠ ⊥ ∧
    IsRightInvariantCosetMeasure (rationalMaxUnipotentSubgroup (𝓞 ℚ) ℚ 1) μU ∧
    (∀ φ ∈ V, HasShalikaFourierExpansion (𝓞 ℚ) ℚ 0 ψ (fun _ ↦ rfl) μU φ) ∧
    ∃ hV : ∀ h, V ≤ V.comap (adelicRightRep (𝓞 ℚ) ℚ 1 h),
      Module.finrank ℂ
        (Representation.IntertwiningMap
          ((adelicRightRep (𝓞 ℚ) ℚ 1).subrepresentation V hV)
          (adelicWhittakerRep (𝓞 ℚ) ℚ 1 ψ)) = 1 ∧
      ∀ (V₂ : Submodule ℂ (GL (Fin 1) (AdeleRing (𝓞 ℚ) ℚ) → ℂ)),
        (∀ h, V₂ ≤ V₂.comap (adelicRightRep (𝓞 ℚ) ℚ 1 h)) →
        (∀ φ ∈ V₂, ∀ γ : GL (Fin 1) ℚ, ∀ g, φ (rationalGLHom (𝓞 ℚ) ℚ 1 γ * g) = φ g) →
        (∀ φ ∈ V₂, ∀ g, Integrable (whittakerIntegrand (𝓞 ℚ) ℚ 1 ψ (fun _ ↦ rfl) φ g) μU) →
        (∀ φ ∈ V₂, HasShalikaFourierExpansion (𝓞 ℚ) ℚ 0 ψ (fun _ ↦ rfl) μU φ) →
        (∃ e : V ≃ₗ[ℂ] V₂,
          ∀ h (v : V),
            (e ⟨adelicRightRep (𝓞 ℚ) ℚ 1 h v.1, hV h v.2⟩ :
                GL (Fin 1) (AdeleRing (𝓞 ℚ) ℚ) → ℂ) =
              adelicRightRep (𝓞 ℚ) ℚ 1 h
                (e v : GL (Fin 1) (AdeleRing (𝓞 ℚ) ℚ) → ℂ)) →
        V = V₂ := by
  classical
  let _ : MeasurableSpace (RightCosetQuotient (rationalMaxUnipotentSubgroup (𝓞 ℚ) ℚ 1)) := ⊤
  let V : Submodule ℂ (GL (Fin 1) (AdeleRing (𝓞 ℚ) ℚ) → ℂ) :=
    Submodule.span ℂ {fun _ ↦ (1 : ℂ)}
  let μU : Measure (RightCosetQuotient (rationalMaxUnipotentSubgroup (𝓞 ℚ) ℚ 1)) :=
    Measure.dirac (Quotient.mk _ 1)
  let ψ : AddChar (AdeleRing (𝓞 ℚ) ℚ) Circle := 1
  let φ₀ : GL (Fin 1) (AdeleRing (𝓞 ℚ) ℚ) → ℂ := fun _ ↦ (1 : ℂ)
  have hφ₀_mem : φ₀ ∈ V := Submodule.subset_span (Set.mem_singleton φ₀)
  have hV_ne : V ≠ ⊥ := fun hbot ↦ by
    have hmem : φ₀ ∈ (⊥ : Submodule ℂ _) := hbot ▸ hφ₀_mem
    have h0 : φ₀ = 0 := by simpa using hmem
    exact one_ne_zero (congrFun h0 1)
  have hV_inv : ∀ h, V ≤ V.comap (adelicRightRep (𝓞 ℚ) ℚ 1 h) := by
    intro h φ hφ
    rw [Submodule.mem_span_singleton] at hφ
    rcases hφ with ⟨c, rfl⟩
    have htr : adelicRightRep (𝓞 ℚ) ℚ 1 h (c • φ₀) = c • φ₀ := by
      ext g; simp [φ₀]
    rw [Submodule.mem_comap, htr]
    exact Submodule.smul_mem V c hφ₀_mem
  have hinv : ∀ φ ∈ V, ∀ γ : GL (Fin 1) ℚ, ∀ g,
      φ (rationalGLHom (𝓞 ℚ) ℚ 1 γ * g) = φ g := by
    intro φ hφ γ g
    rw [Submodule.mem_span_singleton] at hφ
    rcases hφ with ⟨c, rfl⟩
    simp
  have hψ : ∀ x : ℚ, ψ (algebraMap ℚ (AdeleRing (𝓞 ℚ) ℚ) x) = 1 := fun _ ↦ rfl
  have hmeas : ∀ u, Measurable (rightMulCoset (rationalMaxUnipotentSubgroup (𝓞 ℚ) ℚ 1) u) :=
    fun _ ↦ Measurable.of_discrete
  have hμU : IsRightInvariantCosetMeasure (rationalMaxUnipotentSubgroup (𝓞 ℚ) ℚ 1) μU := by
    have _ := subsingleton_rightCosetQuotient_rationalMaxUnipotent_one
    rw [isRightInvariantCosetMeasure_iff]
    intro u
    dsimp only [μU]
    rw [Measure.map_dirac' (hmeas u)]
    congr 1
    exact Subsingleton.elim _ _
  have hint : ∀ φ ∈ V, ∀ g,
      Integrable (whittakerIntegrand (𝓞 ℚ) ℚ 1 ψ hψ φ g) μU :=
    fun _ _ _ ↦ integrable_dirac (by simp)
  have hsh_one : HasShalikaFourierExpansion (𝓞 ℚ) ℚ 0 ψ hψ μU φ₀ := by
    rw [hasShalikaFourierExpansion_zero_iff]
    intro g
    rw [globalWhittakerFun_def, integral_dirac' _ _ Measurable.of_discrete.stronglyMeasurable]
    rw [whittakerIntegrand_mk hψ (hinv φ₀ hφ₀_mem), map_one, Circle.coe_one, map_one, mul_one]
  have hsh : ∀ φ ∈ V, HasShalikaFourierExpansion (𝓞 ℚ) ℚ 0 ψ hψ μU φ := by
    intro φ hφ
    rw [Submodule.mem_span_singleton] at hφ
    rcases hφ with ⟨c, rfl⟩
    exact hsh_one.smul hmeas hμU (hinv φ₀ hφ₀_mem) c
  have hmemW : ∀ c : ℂ, (fun _ : GL (Fin 1) (AdeleRing (𝓞 ℚ) ℚ) ↦ c) ∈
      whittakerModelSubspace (𝓞 ℚ) ℚ 1 ψ := by
    intro c
    rw [mem_whittakerModelSubspace_iff]
    intro u _
    have _ := subsingleton_maxUnipotentSubgroup_one (AdeleRing (𝓞 ℚ) ℚ)
    have hu : u = 1 := Subsingleton.elim u 1
    subst hu
    simp
  let evalHom :
      Representation.IntertwiningMap
          ((adelicRightRep (𝓞 ℚ) ℚ 1).subrepresentation V hV_inv)
          (adelicWhittakerRep (𝓞 ℚ) ℚ 1 ψ) ≃ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ (f ⟨φ₀, hφ₀_mem⟩ : GL (Fin 1) (AdeleRing (𝓞 ℚ) ℚ) → ℂ) 1
      invFun := fun z ↦
        { toLinearMap :=
            { toFun := fun v ↦ ⟨fun _ ↦ z * v.1 1, hmemW (z * v.1 1)⟩
              map_add' := fun u v ↦ by apply Subtype.ext; ext g; simp [mul_add]
              map_smul' := fun c v ↦ by apply Subtype.ext; ext g; simp [mul_left_comm] }
          isIntertwining' := fun h ↦ by
            ext v g
            simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
              adelicWhittakerRep_apply]
            congr 1
            rw [Representation.subrepresentation_apply, LinearMap.restrict_apply]
            dsimp only
            rw [adelicRightRep_apply]
            rcases Submodule.mem_span_singleton.mp v.2 with ⟨c, hc⟩
            rw [← hc]
            simp }
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun f ↦ by
        ext v g
        rcases Submodule.mem_span_singleton.mp v.2 with ⟨c, hc⟩
        have hv : v = c • (⟨φ₀, hφ₀_mem⟩ : V) := Subtype.ext hc.symm
        rw [hv]
        simp only [map_smul, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
        have hconst :
            (f ⟨φ₀, hφ₀_mem⟩ : GL (Fin 1) (AdeleRing (𝓞 ℚ) ℚ) → ℂ) g =
              (f ⟨φ₀, hφ₀_mem⟩ : GL (Fin 1) (AdeleRing (𝓞 ℚ) ℚ) → ℂ) 1 := by
          have hintw := congrFun
            (congrArg Subtype.val
              (Representation.IntertwiningMap.isIntertwining _ _ f g ⟨φ₀, hφ₀_mem⟩)) 1
          have hfix :
              ((adelicRightRep (𝓞 ℚ) ℚ 1).subrepresentation V hV_inv) g ⟨φ₀, hφ₀_mem⟩ =
                ⟨φ₀, hφ₀_mem⟩ := Subtype.ext (by ext x; simp [φ₀])
          rw [hfix] at hintw
          simpa [adelicWhittakerRep_apply] using hintw.symm
        change c * ((f ⟨φ₀, hφ₀_mem⟩ : GL (Fin 1) (AdeleRing (𝓞 ℚ) ℚ) → ℂ) 1 * φ₀ 1) =
          c * (f ⟨φ₀, hφ₀_mem⟩ : GL (Fin 1) (AdeleRing (𝓞 ℚ) ℚ) → ℂ) g
        rw [hconst]
        simp [φ₀]
      right_inv := fun z ↦ by simp [φ₀] }
  have _ : Module.Finite ℂ
      (Representation.IntertwiningMap
        ((adelicRightRep (𝓞 ℚ) ℚ 1).subrepresentation V hV_inv)
        (adelicWhittakerRep (𝓞 ℚ) ℚ 1 ψ)) :=
    Module.Finite.equiv evalHom.symm
  have hdim_eq : Module.finrank ℂ
      (Representation.IntertwiningMap
        ((adelicRightRep (𝓞 ℚ) ℚ 1).subrepresentation V hV_inv)
        (adelicWhittakerRep (𝓞 ℚ) ℚ 1 ψ)) = 1 := by
    rw [evalHom.finrank_eq, Module.finrank_self]
  refine ⟨hV_ne, hμU, hsh, hV_inv, hdim_eq, fun V₂ hV₂ hinv₂ hint₂ hsh₂ heq ↦ ?_⟩
  exact strong_multiplicity_one_adelic_of_satake_eq_outside_finset (m := 0)
    (isRankinSelbergIsobaricFamily_dirichlet 3)
    (S := dirichletRamifiedPrimes 3) (a₁ := (1 : DirichletCharacter ℂ 3))
    (a₂ := 1) (fun _ _ ↦ rfl) hψ hmeas hμU hV_inv hV₂ hinv hinv₂ hint hint₂ hsh hsh₂
    (fun _ ↦ heq) hdim_eq.le

/-- **Concrete $2$-Dimensional Non-Abelian Whittaker Multiplicity One Witness**:
on the symmetric group $G = S_3$ acting by right translation on $\mathrm{Fun}(S_3, \mathbb{C})$
with unipotent $3$-cycle $\sigma = (0\,1\,2)$ and primitive cube root of unity
$\omega = (-1 + i\sqrt{3})/2$, the $\psi$-Whittaker model
$W_\psi = \{f \colon S_3 \to \mathbb{C} \mid \forall g,\, f(\sigma g) = \omega f(g)\}$
satisfies $\dim_{\mathbb{C}} W_\psi = 2$ (strictly higher-dimensional, unlike $\mathrm{GL}_1$),
has $\dim_{\mathbb{C}} \mathrm{Hom}_{S_3}(W_\psi, W_\psi) = 1$, and satisfies full subspace
multiplicity one
(`PaperLib.AutomorphicForm.subspace_eq_of_equiv_of_intertwining_finrank_le_one`) via the
Whittaker projection $P_\psi(f)(g) = \frac{1}{3}\sum_{k=0}^2 \omega^{-k} f(\sigma^k g)$. -/
private theorem whittaker_multiplicity_one_dim_two_witness :
    let G := Equiv.Perm (Fin 3)
    let σ : G := Equiv.swap 0 1 * Equiv.swap 1 2
    let ω : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2
    let ρ : Representation ℂ G (G → ℂ) :=
      { toFun := fun h ↦
          { toFun := fun f g ↦ f (g * h)
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        map_one' := by ext f g; simp
        map_mul' := fun _ _ ↦ by ext f g; simp [mul_assoc] }
    let Wψ : Submodule ℂ (G → ℂ) :=
      { carrier := {f | ∀ g : G, f (σ * g) = ω * f g}
        add_mem' := fun h₁ h₂ g ↦ by simp [h₁ g, h₂ g, mul_add]
        zero_mem' := fun _ ↦ by simp
        smul_mem' := fun c _ h g ↦ by simp [h g, mul_left_comm] }
    ∃ (hWψ : ∀ h : G, Wψ ≤ Wψ.comap (ρ h))
      (Pψ : Representation.IntertwiningMap ρ (ρ.subrepresentation Wψ hWψ)),
      Module.finrank ℂ Wψ = 2 ∧
      Module.finrank ℂ
        (Representation.IntertwiningMap
          (ρ.subrepresentation Wψ hWψ) (ρ.subrepresentation Wψ hWψ)) = 1 ∧
      (∀ w : Wψ, Pψ w.1 = w) ∧
      ∀ (V₂ : Submodule ℂ (G → ℂ)),
        (∃ e : Wψ ≃ₗ[ℂ] V₂,
          ∀ h (v : Wψ), (e ⟨ρ h v.1, hWψ h v.2⟩ : G → ℂ) = ρ h (e v : G → ℂ)) →
        (∀ φ ∈ Wψ ⊔ V₂, Pψ φ = 0 → φ = 0) →
        Wψ = V₂ := by
  classical
  let G := Equiv.Perm (Fin 3)
  let σ : G := Equiv.swap 0 1 * Equiv.swap 1 2
  let τ : G := Equiv.swap 1 2
  let ω : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2
  have hω_sq : ω ^ 2 + ω + 1 = 0 := by
    dsimp only [ω]
    have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    ring_nf; rw [Complex.I_sq, hsq3]; ring
  have hω_cube : ω ^ 3 = 1 :=
    sub_eq_zero.mp <| by linear_combination (ω - 1) * hω_sq
  have hω_ne_sq : ω ≠ ω ^ 2 := fun h ↦ by
    have him := congrArg Complex.im h
    have hω_im : ω.im = Real.sqrt 3 / 2 := by simp [ω, div_eq_mul_inv, mul_comm]
    have hω2_im : (ω ^ 2).im = -(Real.sqrt 3 / 2) := by
      have hsq : ω ^ 2 = -ω - 1 := by linear_combination hω_sq
      rw [hsq]; simp [hω_im]
    rw [hω_im, hω2_im] at him
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have hσ3 : σ ^ 3 = 1 := by decide
  have hτ2 : τ * τ = 1 := by decide
  have hτσ : τ * σ = σ ^ 2 * τ := by decide
  have hG_cases : ∀ g : G,
      g = 1 ∨ g = σ ∨ g = σ ^ 2 ∨ g = τ ∨ g = σ * τ ∨ g = σ ^ 2 * τ := by decide
  let ρ : Representation ℂ G (G → ℂ) :=
    { toFun := fun h ↦
        { toFun := fun f g ↦ f (g * h)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_one' := by ext f g; simp
      map_mul' := fun _ _ ↦ by ext f g; simp [mul_assoc] }
  let Wψ : Submodule ℂ (G → ℂ) :=
    { carrier := {f | ∀ g : G, f (σ * g) = ω * f g}
      add_mem' := fun h₁ h₂ g ↦ by simp [h₁ g, h₂ g, mul_add]
      zero_mem' := fun _ ↦ by simp
      smul_mem' := fun c _ h g ↦ by simp [h g, mul_left_comm] }
  have hWψ : ∀ h : G, Wψ ≤ Wψ.comap (ρ h) := fun h f hf g ↦ by
    change f ((σ * g) * h) = ω * f (g * h); rw [mul_assoc]; exact hf (g * h)
  have hPψ_mem : ∀ f : G → ℂ,
      (fun g : G ↦ (f g + ω ^ 2 * f (σ * g) + ω * f (σ ^ 2 * g)) / 3) ∈ Wψ := fun f g ↦ by
    change (f (σ * g) + ω ^ 2 * f (σ * (σ * g)) + ω * f (σ ^ 2 * (σ * g))) / 3 =
      ω * ((f g + ω ^ 2 * f (σ * g) + ω * f (σ ^ 2 * g)) / 3)
    have h1 : σ * (σ * g) = σ ^ 2 * g := by simp [pow_two, mul_assoc]
    have h2 : σ ^ 2 * (σ * g) = g := by
      calc σ ^ 2 * (σ * g) = (σ ^ 2 * σ) * g := (mul_assoc _ _ _).symm
        _ = σ ^ 3 * g := by rw [← pow_succ]
        _ = g := by rw [hσ3, one_mul]
    rw [h1, h2]; linear_combination -(f (σ * g) / 3) * hω_cube
  let Pψ : Representation.IntertwiningMap ρ (ρ.subrepresentation Wψ hWψ) :=
    { toLinearMap :=
        { toFun := fun f ↦
            ⟨fun g ↦ (f g + ω ^ 2 * f (σ * g) + ω * f (σ ^ 2 * g)) / 3, hPψ_mem f⟩
          map_add' := fun f₁ f₂ ↦ by apply Subtype.ext; ext g; dsimp; ring
          map_smul' := fun c f ↦ by apply Subtype.ext; ext g; dsimp; ring }
      isIntertwining' := fun h ↦ by
        apply LinearMap.ext; intro f; apply Subtype.ext; ext g
        change (f (g * h) + ω ^ 2 * f ((σ * g) * h) + ω * f ((σ ^ 2 * g) * h)) / 3 =
          (f (g * h) + ω ^ 2 * f (σ * (g * h)) + ω * f (σ ^ 2 * (g * h))) / 3
        simp [mul_assoc] }
  have hPψ_id : ∀ w : Wψ, Pψ w.1 = w := fun w ↦ by
    apply Subtype.ext; ext g
    change (w.1 g + ω ^ 2 * w.1 (σ * g) + ω * w.1 (σ ^ 2 * g)) / 3 = w.1 g
    have h2 : w.1 (σ ^ 2 * g) = ω ^ 2 * w.1 g := by
      have : σ ^ 2 * g = σ * (σ * g) := by simp [pow_two, mul_assoc]
      rw [this, w.2, w.2]; ring
    rw [w.2, h2]; linear_combination (2 * w.1 g / 3) * hω_cube
  let mkW : (Fin 2 → ℂ) → G → ℂ := fun v g ↦
    (if Equiv.Perm.sign g = 1 then v 0 else v 1) * ω ^ (g 0 : ℕ)
  have hmkW_mem : ∀ v : Fin 2 → ℂ, mkW v ∈ Wψ := fun v g ↦ by
    change (if Equiv.Perm.sign (σ * g) = 1 then v 0 else v 1) * ω ^ ((σ * g) 0 : ℕ) =
      ω * ((if Equiv.Perm.sign g = 1 then v 0 else v 1) * ω ^ (g 0 : ℕ))
    have hsign : Equiv.Perm.sign (σ * g) = Equiv.Perm.sign g := by
      have hσs : Equiv.Perm.sign σ = 1 := by decide
      rw [map_mul, hσs, one_mul]
    rw [hsign]
    have hpow : ω ^ ((σ * g) 0 : ℕ) = ω * ω ^ (g 0 : ℕ) := by
      rcases hG_cases g with rfl | rfl | rfl | rfl | rfl | rfl
      · have h0 : ((σ * (1 : G)) 0 : ℕ) = 1 := by decide
        have h1 : ((1 : G) 0 : ℕ) = 0 := by decide
        rw [h0, h1]; simp
      · have h0 : ((σ * σ) 0 : ℕ) = 2 := by decide
        have h1 : (σ 0 : ℕ) = 1 := by decide
        rw [h0, h1]; ring
      · have h0 : ((σ * σ ^ 2) 0 : ℕ) = 0 := by decide
        have h1 : ((σ ^ 2) 0 : ℕ) = 2 := by decide
        rw [h0, h1]; linear_combination -hω_cube
      · have h0 : ((σ * τ) 0 : ℕ) = 1 := by decide
        have h1 : (τ 0 : ℕ) = 0 := by decide
        rw [h0, h1]; simp
      · have h0 : ((σ * (σ * τ)) 0 : ℕ) = 2 := by decide
        have h1 : ((σ * τ) 0 : ℕ) = 1 := by decide
        rw [h0, h1]; ring
      · have h0 : ((σ * (σ ^ 2 * τ)) 0 : ℕ) = 0 := by decide
        have h1 : ((σ ^ 2 * τ) 0 : ℕ) = 2 := by decide
        rw [h0, h1]; linear_combination -hω_cube
    rw [hpow]; ring
  have hσ_sign : Equiv.Perm.sign σ = 1 := by decide
  have hτ_sign : Equiv.Perm.sign τ ≠ 1 := by decide
  have h1_0 : ((1 : G) 0 : ℕ) = 0 := by decide
  have hτ_0 : (τ 0 : ℕ) = 0 := by decide
  let coordEquiv : Wψ ≃ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun w ↦ ![w.1 1, w.1 τ]
      invFun := fun v ↦ ⟨mkW v, hmkW_mem v⟩
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      left_inv := fun w ↦ by
        apply Subtype.ext; ext g
        have hσ2g : ∀ x : G, w.1 (σ ^ 2 * x) = ω ^ 2 * w.1 x := fun x ↦ by
          have : σ ^ 2 * x = σ * (σ * x) := by simp [pow_two, mul_assoc]
          rw [this, w.2, w.2]; ring
        rcases hG_cases g with rfl | rfl | rfl | rfl | rfl | rfl
        · simp [mkW, h1_0]
        · have h0 : (σ 0 : ℕ) = 1 := by decide
          simpa [mkW, hσ_sign, h0, mul_comm] using (w.2 1).symm
        · have hs : Equiv.Perm.sign (σ ^ 2) = 1 := by decide
          have h0 : ((σ ^ 2) 0 : ℕ) = 2 := by decide
          simpa [mkW, hs, h0, mul_comm] using (hσ2g 1).symm
        · simp [mkW, hτ_sign, hτ_0]
        · have h0 : ((σ * τ) 0 : ℕ) = 1 := by decide
          simpa [mkW, hσ_sign, hτ_sign, h0, mul_comm] using (w.2 τ).symm
        · have h0 : ((σ ^ 2 * τ) 0 : ℕ) = 2 := by decide
          simpa [mkW, hσ_sign, hτ_sign, h0, mul_comm] using (hσ2g τ).symm
      right_inv := fun v ↦ by
        ext i; fin_cases i
        · simp [mkW, h1_0]
        · simp [mkW, hτ_sign, hτ_0] }
  have hdim_Wψ : Module.finrank ℂ Wψ = 2 := by
    rw [coordEquiv.finrank_eq, Module.finrank_fin_fun]
  let e₀ : Wψ := coordEquiv.symm ![1, 0]
  let e₁ : Wψ := coordEquiv.symm ![0, 1]
  have he₀_1 : e₀.1 1 = 1 := by simp [e₀, coordEquiv, mkW, h1_0]
  have he₀_τ : e₀.1 τ = 0 := by simp [e₀, coordEquiv, mkW, hτ_sign]
  have he₁_1 : e₁.1 1 = 0 := by simp [e₁, coordEquiv, mkW]
  have he₁_τ : e₁.1 τ = 1 := by simp [e₁, coordEquiv, mkW, hτ_sign, hτ_0]
  have hw_decomp : ∀ w : Wψ, w = w.1 1 • e₀ + w.1 τ • e₁ := fun w ↦ by
    apply coordEquiv.injective; ext i; fin_cases i <;>
      simp [coordEquiv, he₀_1, he₁_1, he₀_τ, he₁_τ]
  have hRσ_e₀ : (ρ.subrepresentation Wψ hWψ) σ e₀ = ω • e₀ := by
    apply coordEquiv.injective; ext i; fin_cases i
    · change e₀.1 (1 * σ) = ω * e₀.1 1
      rw [one_mul, ← mul_one σ, e₀.2 1, he₀_1]
    · change e₀.1 (τ * σ) = ω * e₀.1 τ
      have h : τ * σ = σ * (σ * τ) := by rw [hτσ, pow_two, mul_assoc]
      rw [h, e₀.2, e₀.2, he₀_τ]; ring
  have hRσ_e₁ : (ρ.subrepresentation Wψ hWψ) σ e₁ = ω ^ 2 • e₁ := by
    apply coordEquiv.injective; ext i; fin_cases i
    · change e₁.1 (1 * σ) = ω ^ 2 * e₁.1 1
      rw [one_mul, ← mul_one σ, e₁.2 1, he₁_1]; ring
    · change e₁.1 (τ * σ) = ω ^ 2 * e₁.1 τ
      have h : τ * σ = σ * (σ * τ) := by rw [hτσ, pow_two, mul_assoc]
      rw [h, e₁.2, e₁.2, he₁_τ]; ring
  have hRτ_e₀ : (ρ.subrepresentation Wψ hWψ) τ e₀ = e₁ := by
    apply coordEquiv.injective; ext i; fin_cases i
    · change e₀.1 (1 * τ) = e₁.1 1; rw [one_mul, he₀_τ, he₁_1]
    · change e₀.1 (τ * τ) = e₁.1 τ; rw [hτ2, he₀_1, he₁_τ]
  let endEquiv :
      Representation.IntertwiningMap
          (ρ.subrepresentation Wψ hWψ) (ρ.subrepresentation Wψ hWψ) ≃ₗ[ℂ] ℂ :=
    { toFun := fun T ↦ (T e₀).1 1
      invFun := fun c ↦ c • Representation.IntertwiningMap.id (ρ.subrepresentation Wψ hWψ)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun T ↦ by
        have hTσ := Representation.IntertwiningMap.isIntertwining _ _ T σ e₀
        rw [hRσ_e₀, map_smul] at hTσ
        have hTe₀_decomp : T e₀ = (T e₀).1 1 • e₀ + (T e₀).1 τ • e₁ := hw_decomp (T e₀)
        have hTe₀_τ : (T e₀).1 τ = 0 := by
          have h1 : (ρ.subrepresentation Wψ hWψ) σ (T e₀) =
              (ω * (T e₀).1 1) • e₀ + (ω ^ 2 * (T e₀).1 τ) • e₁ := by
            conv_lhs => rw [hTe₀_decomp]
            rw [map_add, map_smul, map_smul, hRσ_e₀, hRσ_e₁, smul_smul, smul_smul, mul_comm _ ω,
              mul_comm _ (ω ^ 2)]
          have h2 : ω • T e₀ = (ω * (T e₀).1 1) • e₀ + (ω * (T e₀).1 τ) • e₁ := by
            conv_lhs => rw [hTe₀_decomp]
            rw [smul_add, smul_smul, smul_smul]
          have heq : (ω * (T e₀).1 1) • e₀ + (ω ^ 2 * (T e₀).1 τ) • e₁ =
              (ω * (T e₀).1 1) • e₀ + (ω * (T e₀).1 τ) • e₁ := by
            rw [← h1, ← h2, hTσ]
          have hτ_eq := congrFun (congrArg coordEquiv heq) 1
          simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, coordEquiv,
            LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_one,
            Matrix.cons_val_zero, he₀_τ, he₁_τ, mul_zero, zero_add, mul_one] at hτ_eq
          exact (mul_eq_zero.mp (by linear_combination -hτ_eq :
            (ω - ω ^ 2) * (T e₀).1 τ = 0)).resolve_left (sub_ne_zero.mpr hω_ne_sq)
        have hTe₀ : T e₀ = (T e₀).1 1 • e₀ := by
          calc T e₀ = (T e₀).1 1 • e₀ + (T e₀).1 τ • e₁ := hTe₀_decomp
            _ = (T e₀).1 1 • e₀ := by rw [hTe₀_τ, zero_smul, add_zero]
        have hTe₁ : T e₁ = (T e₀).1 1 • e₁ := by
          have hTτ := Representation.IntertwiningMap.isIntertwining _ _ T τ e₀
          rw [hRτ_e₀, hTe₀, map_smul, hRτ_e₀] at hTτ
          exact hTτ
        apply Representation.IntertwiningMap.ext
        apply LinearMap.ext
        intro w
        change (T e₀).1 1 • w = T w
        rw [hw_decomp w, map_add, map_smul, map_smul, hTe₀, hTe₁, smul_add, smul_smul,
          smul_smul, smul_smul, smul_smul, mul_comm (w.1 1), mul_comm (w.1 τ)]
        simp [he₀_1]
      right_inv := fun c ↦ by simp [he₀_1] }
  have _ : Module.Finite ℂ
      (Representation.IntertwiningMap
        (ρ.subrepresentation Wψ hWψ) (ρ.subrepresentation Wψ hWψ)) :=
    Module.Finite.equiv endEquiv.symm
  have hdim_hom : Module.finrank ℂ
      (Representation.IntertwiningMap
        (ρ.subrepresentation Wψ hWψ) (ρ.subrepresentation Wψ hWψ)) = 1 := by
    rw [endEquiv.finrank_eq, Module.finrank_self]
  refine ⟨hWψ, Pψ, hdim_Wψ, hdim_hom, hPψ_id, fun V₂ ⟨e, he⟩ hPinj ↦ ?_⟩
  exact subspace_eq_of_equiv_of_intertwining_finrank_le_one hWψ e he Pψ hPinj hdim_hom.le

end ConcreteWitnesses

end PaperLib.AutomorphicForm
