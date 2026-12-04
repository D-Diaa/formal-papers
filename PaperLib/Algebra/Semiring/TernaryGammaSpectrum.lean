/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.Semiring.BourneQuotient
public import PaperLib.Algebra.Semiring.TernaryGamma
public import PaperLib.Algebra.Semiring.TwoSidedPrime

/-!
# Prime Spectrum, Zariski Topology, and Morita Equivalence for Ternary Γ-Semirings

We develop prime and semiprime ideals, `m`-systems, the prime radical
`PaperLib.AddTernaryGammaSemiring.Ideal.primeRadical`, and the Zariski prime spectrum
`PaperLib.AddTernaryGammaSemiring.PrimeSpectrum T Γ` of a ternary `Γ`-semiring `(T, Γ, [·])`. We
prove the Krull–McCoy prime radical theorem, construct the Zariski `T₀` topology via
`V(A) ∪ V(B) = V(⟨A Γ B Γ T⟩)` with singleton closures `closure {P} = zeroLocus P`, establish the
ideal order isomorphism `PaperLib.AddTernaryGammaSemiring.matrixIdealOrderIso` for rectangular
matrices `Matrix m n S` (preserving subtractive ideals), and prove the Morita homeomorphism
`TwoSidedPrimeSpectrum S ≃ₜ PrimeSpectrum (Matrix m n S) (Matrix n m S)`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.AddTernaryGammaSemiring.IsMSystem`: `m`-systems in a ternary `Γ`-semiring.
* `PaperLib.AddTernaryGammaSemiring.Ideal.IsPrime`,
  `PaperLib.AddTernaryGammaSemiring.Ideal.IsSemiprime`: prime and semiprime ternary `Γ`-ideals.
* `PaperLib.AddTernaryGammaSemiring.Ideal.primeRadical`: the prime radical `β(I)` of an ideal `I`.
* `PaperLib.AddTernaryGammaSemiring.PrimeSpectrum`,
  `PaperLib.AddTernaryGammaSemiring.PrimeSpectrum.zeroLocus`,
  `PaperLib.AddTernaryGammaSemiring.PrimeSpectrum.instTopologicalSpace`: the Zariski prime spectrum.
* `PaperLib.AddTernaryGammaSemiring.instAddTernaryGammaSemiringMatrix`: canonical ternary
  `Matrix n m S`-semiring structure on `Matrix m n S`.
* `PaperLib.AddTernaryGammaSemiring.matrixIdealOrderIso`: order isomorphism between two-sided
  ideals of `S` and ternary `Γ`-ideals of `Matrix m n S`.
* `PaperLib.AddTernaryGammaSemiring.moritaSpectrumHomeomorph`: Morita homeomorphism between
  `TwoSidedPrimeSpectrum S` and `PrimeSpectrum (Matrix m n S) (Matrix n m S)`.

## Main results

* `PaperLib.AddTernaryGammaSemiring.Ideal.isPrime_iff_compl_isMSystem`,
  `PaperLib.AddTernaryGammaSemiring.Ideal.isPrime_of_maximal_disjoint_isMSystem`,
  `PaperLib.AddTernaryGammaSemiring.Ideal.exists_isPrime_le_disjoint_isMSystem`,
  `PaperLib.AddTernaryGammaSemiring.Ideal.mem_primeRadical_iff_forall_isMSystem`,
  `PaperLib.AddTernaryGammaSemiring.Ideal.isSemiprime_iff_primeRadical_eq_self`: Krull–McCoy prime
  radical theorem.
* `PaperLib.AddTernaryGammaSemiring.PrimeSpectrum.zeroLocus_union_eq_submonoidTernaryProd`,
  `PaperLib.AddTernaryGammaSemiring.PrimeSpectrum.zeroLocus_primeRadical`,
  `PaperLib.AddTernaryGammaSemiring.PrimeSpectrum.closure_singleton`,
  `PaperLib.AddTernaryGammaSemiring.PrimeSpectrum.instT0Space`: Zariski `T₀` topology on the prime
  spectrum.
* `PaperLib.AddTernaryGammaSemiring.isSubtractive_matrixIdealOrderIso_iff`,
  `PaperLib.AddTernaryGammaSemiring.isPrime_matrixIdealOrderIso_iff`: preservation of
  subtractiveness and primality under the rectangular matrix ideal correspondence.

## References

* [M. F. Atiyah and I. G. Macdonald, *Introduction to commutative algebra*][atiyah-macdonald]
  (1969), Addison-Wesley Publishing Co., Reading, Mass.-London-Don Mills, Ont, Ch. 1, Exercises
  15–18, MR242802.
* J. S. Golan, *Semirings and their Applications* (1999), Kluwer Academic Publishers, Ch. 6–7,
  doi:10.1007/978-94-015-9333-5, ISBN 978-0-7923-5786-5.
* [T. Y. Lam, *Lectures on Modules and Rings*][lam_1999] (1999), Springer New York, NY, Ch. 4,
  Section 10; Ch. 6, Sections 17–18, doi:10.1007/978-1-4612-0525-8.

## Tags

ternary gamma semiring, prime ideal, semiprime ideal, m-system, prime radical, Zariski topology,
prime spectrum, Morita equivalence
-/

public section

universe u v

open AddTernaryGammaSemiring
open scoped AddTernaryGammaSemiring

namespace PaperLib.AddTernaryGammaSemiring

/-! ### Prime Ideals, Semiprime Ideals, `m`-Systems, and the Prime Radical -/

/-- A subset `M ⊆ T` of a ternary `Γ`-semiring is an `m`-system if for all `a, b, c ∈ M` there
exist `a' ∈ ⟨a⟩`, `b' ∈ ⟨b⟩`, `c' ∈ ⟨c⟩`, and `α, β : Γ` such that `[a' α b' β c'] ∈ M`. -/
def IsMSystem (Γ : Type v) {T : Type u} [AddCommMonoid T] [AddCommMonoid Γ]
    [AddTernaryGammaSemiring T Γ] (M : Set T) : Prop :=
  ∀ ⦃a b c : T⦄, a ∈ M → b ∈ M → c ∈ M →
    ∃ a' ∈ _root_.AddTernaryGammaSemiring.Ideal.spanSingleton Γ a,
      ∃ b' ∈ _root_.AddTernaryGammaSemiring.Ideal.spanSingleton Γ b,
        ∃ c' ∈ _root_.AddTernaryGammaSemiring.Ideal.spanSingleton Γ c,
          ∃ α β : Γ, ternaryMul a' α b' β c' ∈ M

section MSystemAPI
variable {T : Type u} {Γ : Type v} [AddCommMonoid T] [AddCommMonoid Γ] [AddTernaryGammaSemiring T Γ]

/-- Definitional unfolding of `IsMSystem`. -/
theorem isMSystem_def (M : Set T) :
    IsMSystem Γ M = (∀ ⦃a b c : T⦄, a ∈ M → b ∈ M → c ∈ M →
      ∃ a' ∈ _root_.AddTernaryGammaSemiring.Ideal.spanSingleton Γ a,
        ∃ b' ∈ _root_.AddTernaryGammaSemiring.Ideal.spanSingleton Γ b,
          ∃ c' ∈ _root_.AddTernaryGammaSemiring.Ideal.spanSingleton Γ c,
            ∃ α β : Γ, ternaryMul a' α b' β c' ∈ M) := by rfl

/-- Characterization of `m`-systems by principal-ideal witnesses under `ternaryMul`. -/
@[grind =] theorem isMSystem_iff {M : Set T} :
    IsMSystem Γ M ↔ ∀ ⦃a b c : T⦄, a ∈ M → b ∈ M → c ∈ M →
      ∃ a' ∈ _root_.AddTernaryGammaSemiring.Ideal.spanSingleton Γ a,
        ∃ b' ∈ _root_.AddTernaryGammaSemiring.Ideal.spanSingleton Γ b,
          ∃ c' ∈ _root_.AddTernaryGammaSemiring.Ideal.spanSingleton Γ c,
            ∃ α β : Γ, ternaryMul a' α b' β c' ∈ M := Iff.rfl

end MSystemAPI

namespace Ideal

open _root_.AddTernaryGammaSemiring.Ideal

section PrimeAndSemiprime
variable {T : Type u} {Γ : Type v} [AddCommMonoid T] [AddCommMonoid Γ] [AddTernaryGammaSemiring T Γ]

/-- A ternary `Γ`-ideal `P` is prime if `P ≠ ⊤` and `(A Γ B Γ C) ⊆ P` implies `A ≤ P`, `B ≤ P`,
or `C ≤ P` for all ideals `A, B, C` of `(T, Γ)`. -/
class IsPrime (P : _root_.AddTernaryGammaSemiring.Ideal T Γ) : Prop where
  /-- A prime ternary `Γ`-ideal is proper (`P ≠ ⊤`). -/
  ne_top : P ≠ ⊤
  /-- Ideal-level ternary primality: `(A Γ B Γ C) ⊆ P → A ≤ P ∨ B ≤ P ∨ C ≤ P`. -/
  le_or_le_of_setTernaryProd_subset :
    ∀ {A B C : _root_.AddTernaryGammaSemiring.Ideal T Γ},
      setTernaryProd Γ (A : Set T) (B : Set T) (C : Set T) ⊆ P → A ≤ P ∨ B ≤ P ∨ C ≤ P

/-- Characterization of prime ternary `Γ`-ideals by properness and ternary ideal primality. -/
@[grind =] theorem isPrime_iff {P : _root_.AddTernaryGammaSemiring.Ideal T Γ} :
    IsPrime P ↔ P ≠ ⊤ ∧ ∀ ⦃A B C : _root_.AddTernaryGammaSemiring.Ideal T Γ⦄,
      setTernaryProd Γ (A : Set T) (B : Set T) (C : Set T) ⊆ P → A ≤ P ∨ B ≤ P ∨ C ≤ P :=
  ⟨fun h ↦ ⟨h.ne_top, fun _ _ _ hsub ↦ h.le_or_le_of_setTernaryProd_subset hsub⟩,
    fun h ↦ ⟨h.1, fun hsub ↦ h.2 hsub⟩⟩

/-- Principal-ideal characterization of prime ternary `Γ`-ideals: `P` is prime if and only if
`P ≠ ⊤` and `(⟨a⟩ Γ ⟨b⟩ Γ ⟨c⟩) ⊆ P` implies `a ∈ P`, `b ∈ P`, or `c ∈ P` for all `a, b, c : T`. -/
theorem isPrime_iff_spanSingleton {P : _root_.AddTernaryGammaSemiring.Ideal T Γ} :
    IsPrime P ↔ P ≠ ⊤ ∧ ∀ a b c : T,
      setTernaryProd Γ (spanSingleton Γ a : Set T) (spanSingleton Γ b : Set T)
        (spanSingleton Γ c : Set T) ⊆ P → a ∈ P ∨ b ∈ P ∨ c ∈ P := by
  refine ⟨fun hP ↦ ⟨hP.ne_top, fun a b c hsub ↦ ?_⟩,
    fun ⟨hne, hprin⟩ ↦ ⟨hne, fun {A B C} hsub ↦ ?_⟩⟩
  · simpa only [spanSingleton_le_iff_mem] using hP.le_or_le_of_setTernaryProd_subset hsub
  · by_contra! hnot; rcases hnot with ⟨hA, hB, hC⟩
    obtain ⟨a, haA, haP⟩ := Set.not_subset.mp hA
    obtain ⟨b, hbB, hbP⟩ := Set.not_subset.mp hB
    obtain ⟨c, hcC, hcP⟩ := Set.not_subset.mp hC
    have hmono := (setTernaryProd_mono
      (SetLike.coe_subset_coe.mpr (spanSingleton_le_iff_mem.mpr haA))
      (SetLike.coe_subset_coe.mpr (spanSingleton_le_iff_mem.mpr hbB))
      (SetLike.coe_subset_coe.mpr (spanSingleton_le_iff_mem.mpr hcC))).trans hsub
    exact (hprin a b c hmono).elim haP fun h ↦ h.elim hbP hcP

/-- A ternary `Γ`-ideal `I` is semiprime if `(A Γ A Γ A) ⊆ I` implies `A ≤ I` for every ideal `A`
of `(T, Γ)`. -/
class IsSemiprime (I : _root_.AddTernaryGammaSemiring.Ideal T Γ) : Prop where
  /-- Ideal-level ternary semiprimality: `(A Γ A Γ A) ⊆ I → A ≤ I`. -/
  le_of_setTernaryProd_self_subset :
    ∀ {A : _root_.AddTernaryGammaSemiring.Ideal T Γ},
      setTernaryProd Γ (A : Set T) (A : Set T) (A : Set T) ⊆ I → A ≤ I

/-- Characterization of semiprime ternary `Γ`-ideals by self-product absorption. -/
@[grind =] theorem isSemiprime_iff {I : _root_.AddTernaryGammaSemiring.Ideal T Γ} :
    IsSemiprime I ↔
      ∀ ⦃A : _root_.AddTernaryGammaSemiring.Ideal T Γ⦄,
        setTernaryProd Γ (A : Set T) (A : Set T) (A : Set T) ⊆ I → A ≤ I :=
  ⟨fun h _ hsub ↦ h.le_of_setTernaryProd_self_subset hsub, fun h ↦ ⟨fun hsub ↦ h hsub⟩⟩

/-- Principal-ideal characterization of semiprime ternary `Γ`-ideals. -/
theorem isSemiprime_iff_spanSingleton {I : _root_.AddTernaryGammaSemiring.Ideal T Γ} :
    IsSemiprime I ↔ ∀ a : T,
      setTernaryProd Γ (spanSingleton Γ a : Set T) (spanSingleton Γ a : Set T)
        (spanSingleton Γ a : Set T) ⊆ I → a ∈ I := by
  refine ⟨fun hI a hsub ↦ spanSingleton_le_iff_mem.mp (hI.le_of_setTernaryProd_self_subset hsub),
    fun hprin ↦ ⟨fun {A} hsub a ha ↦ ?_⟩⟩
  have hle : (spanSingleton Γ a : Set T) ⊆ A :=
    SetLike.coe_subset_coe.mpr (spanSingleton_le_iff_mem.mpr ha)
  exact hprin a ((setTernaryProd_mono hle hle hle).trans hsub)

/-- Every prime ternary `Γ`-ideal is semiprime. -/
theorem IsPrime.isSemiprime {P : _root_.AddTernaryGammaSemiring.Ideal T Γ} (hP : IsPrime P) :
    IsSemiprime P where
  le_of_setTernaryProd_self_subset hsub :=
    (hP.le_or_le_of_setTernaryProd_subset hsub).elim id fun h ↦ h.elim id id

/-- Lower-priority instance deducing `IsSemiprime P` from `[IsPrime P]`. -/
instance (priority := 100) IsPrime.instIsSemiprime {P : _root_.AddTernaryGammaSemiring.Ideal T Γ}
    [hP : IsPrime P] : IsSemiprime P := hP.isSemiprime

/-- The improper ideal `⊤` is semiprime in every ternary `Γ`-semiring. -/
instance instIsSemiprimeTop : IsSemiprime (⊤ : _root_.AddTernaryGammaSemiring.Ideal T Γ) where
  le_of_setTernaryProd_self_subset _ := le_top

/-- Any infimum of semiprime ternary `Γ`-ideals is semiprime. -/
theorem isSemiprime_sInf {S : Set (_root_.AddTernaryGammaSemiring.Ideal T Γ)}
    (hS : ∀ J ∈ S, IsSemiprime J) : IsSemiprime (sInf S) where
  le_of_setTernaryProd_self_subset hsub :=
    le_sInf fun J hJ ↦ (hS J hJ).le_of_setTernaryProd_self_subset
      (hsub.trans (SetLike.coe_subset_coe.mpr (sInf_le hJ)))

/-- Binary intersection `I ⊓ J` of semiprime ternary `Γ`-ideals is semiprime. -/
instance instIsSemiprimeInf (I J : _root_.AddTernaryGammaSemiring.Ideal T Γ)
    [IsSemiprime I] [IsSemiprime J] : IsSemiprime (I ⊓ J) where
  le_of_setTernaryProd_self_subset hsub :=
    le_inf (IsSemiprime.le_of_setTernaryProd_self_subset
        (hsub.trans (SetLike.coe_subset_coe.mpr inf_le_left)))
      (IsSemiprime.le_of_setTernaryProd_self_subset
        (hsub.trans (SetLike.coe_subset_coe.mpr inf_le_right)))

/-- The prime radical `β(I)` of a ternary `Γ`-ideal `I`, defined as the infimum of all prime
ideals of `(T, Γ)` containing `I` (equal to `⊤` if no prime ideal contains `I`). -/
def primeRadical (I : _root_.AddTernaryGammaSemiring.Ideal T Γ) :
    _root_.AddTernaryGammaSemiring.Ideal T Γ :=
  sInf {P : _root_.AddTernaryGammaSemiring.Ideal T Γ | IsPrime P ∧ I ≤ P}

/-- Definitional unfolding of `Ideal.primeRadical`. -/
theorem primeRadical_def (I : _root_.AddTernaryGammaSemiring.Ideal T Γ) :
    primeRadical I =
      sInf {P : _root_.AddTernaryGammaSemiring.Ideal T Γ | IsPrime P ∧ I ≤ P} := by rfl

/-- An element belongs to `primeRadical I` iff it belongs to every prime ideal containing `I`. -/
@[grind =] theorem mem_primeRadical_iff {I : _root_.AddTernaryGammaSemiring.Ideal T Γ} {x : T} :
    x ∈ primeRadical I ↔
      ∀ P : _root_.AddTernaryGammaSemiring.Ideal T Γ, IsPrime P → I ≤ P → x ∈ P := by
  simp only [primeRadical_def, mem_sInf, Set.mem_ofPred_eq, and_imp]

/-- Every ideal is contained in its prime radical (`I ≤ primeRadical I`). -/
theorem le_primeRadical (I : _root_.AddTernaryGammaSemiring.Ideal T Γ) : I ≤ primeRadical I :=
  fun _ hx ↦ mem_primeRadical_iff.mpr fun _ _ hIP ↦ hIP hx

/-- If `P` is a prime ideal with `I ≤ P`, then `primeRadical I ≤ P`. -/
theorem primeRadical_le_of_isPrime {I P : _root_.AddTernaryGammaSemiring.Ideal T Γ}
    [hP : IsPrime P] (hIP : I ≤ P) : primeRadical I ≤ P := sInf_le ⟨hP, hIP⟩

/-- Monotonicity of `Ideal.primeRadical`. -/
@[gcongr] theorem primeRadical_mono {I J : _root_.AddTernaryGammaSemiring.Ideal T Γ}
    (hIJ : I ≤ J) : primeRadical I ≤ primeRadical J :=
  fun _ hx ↦ mem_primeRadical_iff.mpr fun P hP hJP ↦
    mem_primeRadical_iff.mp hx P hP (hIJ.trans hJP)

/-- The prime radical of the improper ideal `⊤` is `⊤`. -/
@[simp] theorem primeRadical_top :
    primeRadical (⊤ : _root_.AddTernaryGammaSemiring.Ideal T Γ) = ⊤ :=
  top_unique (le_primeRadical ⊤)

/-- The prime radical of any ternary `Γ`-ideal is semiprime. -/
instance instIsSemiprimePrimeRadical (I : _root_.AddTernaryGammaSemiring.Ideal T Γ) :
    IsSemiprime (primeRadical I) :=
  isSemiprime_sInf fun _ hP ↦ hP.1.isSemiprime

/-! ### Krull–McCoy Prime Radical Theorem -/

/-- Krull–McCoy Theorem (i): a ternary `Γ`-ideal `P` is prime if and only if `P ≠ ⊤` and its
complement `Pᶜ` in `T` is an `m`-system. -/
theorem isPrime_iff_compl_isMSystem {P : _root_.AddTernaryGammaSemiring.Ideal T Γ} :
    IsPrime P ↔ P ≠ ⊤ ∧ IsMSystem Γ (P : Set T)ᶜ := by
  rw [isPrime_iff_spanSingleton, isMSystem_iff]
  refine and_congr_right fun _ ↦ ⟨fun hprin a b c ha hb hc ↦ ?_, fun hM a b c hsub ↦ ?_⟩
  · by_contra! hall
    have hsub : setTernaryProd Γ (spanSingleton Γ a : Set T) (spanSingleton Γ b : Set T)
        (spanSingleton Γ c : Set T) ⊆ P := by
      rintro _ ⟨a', ha', α, b', hb', β, c', hc', rfl⟩
      exact Set.notMem_compl_iff.mp (hall a' ha' b' hb' c' hc' α β)
    exact (hprin a b c hsub).elim ha fun h ↦ h.elim hb hc
  · by_contra! hnot; rcases hnot with ⟨ha, hb, hc⟩
    obtain ⟨a', ha', b', hb', c', hc', α, β, hmem⟩ := hM ha hb hc
    exact hmem (hsub (ternaryMul_mem_setTernaryProd ha' α hb' β hc'))

/-- Complement characterization of primality for a proper ternary `Γ`-ideal `P ≠ ⊤`. -/
theorem isPrime_iff_compl_isMSystem_of_ne_top {P : _root_.AddTernaryGammaSemiring.Ideal T Γ}
    (hP : P ≠ ⊤) : IsPrime P ↔ IsMSystem Γ (P : Set T)ᶜ := by
  rw [isPrime_iff_compl_isMSystem, and_iff_right hP]

private lemma ternaryMul_add_mem_of_mem {P : _root_.AddTernaryGammaSemiring.Ideal T Γ}
    {p₁ a p₂ b p₃ c : T} {α β : Γ}
    (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P) (hp₃ : p₃ ∈ P) (habc : ternaryMul a α b β c ∈ P) :
    ternaryMul (p₁ + a) α (p₂ + b) β (p₃ + c) ∈ P := by
  rw [ternaryMul_add_first, ternaryMul_add_third a, ternaryMul_add_fifth a α b]
  exact P.add_mem (P.mul_left_mem hp₁)
    (P.add_mem (P.mul_mid_mem hp₂) (P.add_mem (P.mul_right_mem hp₃) habc))

private lemma exists_mem_sup_and_mem_of_maximal {I P K : _root_.AddTernaryGammaSemiring.Ideal T Γ}
    {M : Set T}
    (hmax : Maximal (fun J : _root_.AddTernaryGammaSemiring.Ideal T Γ ↦
      I ≤ J ∧ Disjoint (J : Set T) M) P)
    (hKP : ¬ K ≤ P) : ∃ m ∈ P ⊔ K, m ∈ M := by
  have hnot_disj : ¬ Disjoint ((P ⊔ K : _root_.AddTernaryGammaSemiring.Ideal T Γ) : Set T) M :=
    fun hdisj ↦
      hKP (le_sup_right.trans (hmax.le_of_ge ⟨hmax.prop.1.trans le_sup_left, hdisj⟩ le_sup_left))
  obtain ⟨m, hmPK, hmM⟩ := Set.not_disjoint_iff.mp hnot_disj
  exact ⟨m, hmPK, hmM⟩

/-- Krull–McCoy Theorem (ii), maximal primality: any ideal `P` maximal among ideals of `(T, Γ)`
containing `I` and disjoint from a nonempty `m`-system `M` is prime. -/
theorem isPrime_of_maximal_disjoint_isMSystem {I P : _root_.AddTernaryGammaSemiring.Ideal T Γ}
    {M : Set T} (hM_ne : M.Nonempty) (hM : IsMSystem Γ M)
    (hmax : Maximal (fun J : _root_.AddTernaryGammaSemiring.Ideal T Γ ↦
      I ≤ J ∧ Disjoint (J : Set T) M) P) : IsPrime P := by
  refine ⟨?_, fun {A B C} hABC ↦ ?_⟩
  · rintro rfl; obtain ⟨m₀, hm₀⟩ := hM_ne
    exact Set.disjoint_left.mp hmax.prop.2 (mem_top m₀) hm₀
  · by_contra! hnot; rcases hnot with ⟨hA, hB, hC⟩
    obtain ⟨m₁, hm₁PA, hm₁M⟩ := exists_mem_sup_and_mem_of_maximal hmax hA
    obtain ⟨m₂, hm₂PB, hm₂M⟩ := exists_mem_sup_and_mem_of_maximal hmax hB
    obtain ⟨m₃, hm₃PC, hm₃M⟩ := exists_mem_sup_and_mem_of_maximal hmax hC
    obtain ⟨m₁', hm₁', m₂', hm₂', m₃', hm₃', α, β, hzM⟩ := hM hm₁M hm₂M hm₃M
    obtain ⟨p₁, hp₁, a, ha, rfl⟩ := mem_sup_iff.mp (spanSingleton_le_iff_mem.mpr hm₁PA hm₁')
    obtain ⟨p₂, hp₂, b, hb, rfl⟩ := mem_sup_iff.mp (spanSingleton_le_iff_mem.mpr hm₂PB hm₂')
    obtain ⟨p₃, hp₃, c, hc, rfl⟩ := mem_sup_iff.mp (spanSingleton_le_iff_mem.mpr hm₃PC hm₃')
    exact Set.disjoint_left.mp hmax.prop.2
      (ternaryMul_add_mem_of_mem hp₁ hp₂ hp₃ (hABC (ternaryMul_mem_setTernaryProd ha α hb β hc)))
      hzM

/-- Krull–McCoy Theorem (ii), Zorn existence: if `M ⊆ T` is a nonempty `m`-system disjoint from
an ideal `I`, there exists a prime ideal `P` with `I ≤ P` and `Disjoint (P : Set T) M`. -/
theorem exists_isPrime_le_disjoint_isMSystem {I : _root_.AddTernaryGammaSemiring.Ideal T Γ}
    {M : Set T} (hM_ne : M.Nonempty) (hM : IsMSystem Γ M) (hdisj : Disjoint (I : Set T) M) :
    ∃ P : _root_.AddTernaryGammaSemiring.Ideal T Γ,
      IsPrime P ∧ I ≤ P ∧ Disjoint (P : Set T) M := by
  let S : Set (_root_.AddTernaryGammaSemiring.Ideal T Γ) :=
    {J : _root_.AddTernaryGammaSemiring.Ideal T Γ | I ≤ J ∧ Disjoint (J : Set T) M}
  obtain ⟨P, -, hmax⟩ := zorn_le_nonempty₀ S (fun c hcs hc J₀ hJ₀ ↦ by
    refine ⟨sSup c, ⟨(hcs hJ₀).1.trans (le_sSup hJ₀), Set.disjoint_left.mpr fun x hx xm ↦ ?_⟩,
      fun J hJ ↦ le_sSup hJ⟩
    obtain ⟨J, hJc, hxJ⟩ := (mem_sSup_of_directedOn ⟨J₀, hJ₀⟩ hc.directedOn).mp hx
    exact Set.disjoint_left.mp (hcs hJc).2 hxJ xm) I ⟨le_rfl, hdisj⟩
  exact ⟨P, isPrime_of_maximal_disjoint_isMSystem hM_ne hM hmax, hmax.prop.1, hmax.prop.2⟩

/-- Krull–McCoy Theorem (iii), `m`-system radical formula: an element `x : T` belongs to
`primeRadical I` if and only if every `m`-system containing `x` meets `I`. -/
theorem mem_primeRadical_iff_forall_isMSystem {I : _root_.AddTernaryGammaSemiring.Ideal T Γ}
    {x : T} :
    x ∈ primeRadical I ↔ ∀ M : Set T, IsMSystem Γ M → x ∈ M → (M ∩ I).Nonempty := by
  refine ⟨fun hx M hM hxM ↦ ?_, fun h ↦ mem_primeRadical_iff.mpr fun P hP hIP ↦ ?_⟩
  · by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
    have hdisj := Set.disjoint_iff_inter_eq_empty.mpr (Set.inter_comm M I ▸ hne)
    obtain ⟨P, hP, hIP, hdisjP⟩ := exists_isPrime_le_disjoint_isMSystem ⟨x, hxM⟩ hM hdisj
    exact Set.disjoint_left.mp hdisjP (mem_primeRadical_iff.mp hx P hP hIP) hxM
  · by_contra hxP
    obtain ⟨y, hyP, hyI⟩ := h (P : Set T)ᶜ (isPrime_iff_compl_isMSystem.mp hP).2 hxP
    exact hyP (hIP hyI)

private structure TernaryStep (T : Type u) (Γ : Type v) where
  a : T
  α : Γ
  b : T
  β : Γ
  c : T

private lemma exists_step_notMem_of_isSemiprime {I : _root_.AddTernaryGammaSemiring.Ideal T Γ}
    (hI : IsSemiprime I) {y : T} (hy : y ∉ I) :
    ∃ q : TernaryStep T Γ, q.a ∈ spanSingleton Γ y ∧ q.b ∈ spanSingleton Γ y ∧
      q.c ∈ spanSingleton Γ y ∧ ternaryMul q.a q.α q.b q.β q.c ∉ I := by
  have hnsub : ¬ setTernaryProd Γ (spanSingleton Γ y : Set T) (spanSingleton Γ y : Set T)
      (spanSingleton Γ y : Set T) ⊆ I :=
    fun hsub ↦ hy (isSemiprime_iff_spanSingleton.mp hI y hsub)
  obtain ⟨_, ⟨a, ha, α, b, hb, β, c, hc, rfl⟩, hz⟩ := Set.not_subset.mp hnsub
  exact ⟨⟨a, α, b, β, c⟩, ha, hb, hc, hz⟩

/-- Krull–McCoy Theorem (iii), semiprime characterization: a ternary `Γ`-ideal `I` is semiprime
if and only if `primeRadical I = I`. -/
theorem isSemiprime_iff_primeRadical_eq_self {I : _root_.AddTernaryGammaSemiring.Ideal T Γ} :
    IsSemiprime I ↔ primeRadical I = I := by
  refine ⟨fun hI ↦ le_antisymm (fun x₀ hx₀_rad ↦ ?_) (le_primeRadical I),
    fun h ↦ h ▸ inferInstance⟩
  -- Step 1: Assuming `x₀ ∉ I`, build a descending-principal sequence outside `I`.
  by_contra hx₀; classical
  let step : {y : T // y ∉ I} → TernaryStep T Γ :=
    fun u ↦ Classical.choose (exists_step_notMem_of_isSemiprime hI u.2)
  have hstep := fun u : {y : T // y ∉ I} ↦
    Classical.choose_spec (exists_step_notMem_of_isSemiprime hI u.2)
  let seq : ℕ → {y : T // y ∉ I} := Nat.rec ⟨x₀, hx₀⟩ fun _ u ↦
    ⟨ternaryMul (step u).a (step u).α (step u).b (step u).β (step u).c, (hstep u).2.2.2⟩
  have hseq_anti : ∀ {j k : ℕ}, j ≤ k → spanSingleton Γ (seq k).1 ≤ spanSingleton Γ (seq j).1 := by
    intro j k hjk; induction hjk with
    | refl => exact le_rfl
    | step _ ih => exact (spanSingleton_mono_mem
        ((spanSingleton Γ _).mul_left_mem (hstep _).1)).trans ih
  -- Step 2: The range of `seq` is an `m`-system containing `x₀` and disjoint from `I`.
  let M : Set T := Set.range fun n : ℕ ↦ (seq n).1
  have hM : IsMSystem Γ M := by
    rintro _ _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨k, rfl⟩
    let n := max (max i j) k
    exact ⟨(step (seq n)).a,
      hseq_anti ((le_max_left i j).trans (le_max_left _ k)) (hstep (seq n)).1,
      (step (seq n)).b,
      hseq_anti ((le_max_right i j).trans (le_max_left _ k)) (hstep (seq n)).2.1,
      (step (seq n)).c,
      hseq_anti (le_max_right _ k) (hstep (seq n)).2.2.1,
      (step (seq n)).α, (step (seq n)).β, ⟨n + 1, rfl⟩⟩
  obtain ⟨_, ⟨⟨n, rfl⟩, hnI⟩⟩ :=
    mem_primeRadical_iff_forall_isMSystem.mp hx₀_rad M hM ⟨0, rfl⟩
  exact (seq n).2 hnI

/-- The prime radical operator is idempotent. -/
@[simp] theorem primeRadical_idem (I : _root_.AddTernaryGammaSemiring.Ideal T Γ) :
    primeRadical (primeRadical I) = primeRadical I :=
  isSemiprime_iff_primeRadical_eq_self.mp inferInstance

end PrimeAndSemiprime
end Ideal

/-! ### Prime Spectrum and Zariski Topology -/

/-- The prime spectrum `Spec(T)` of a ternary `Γ`-semiring `(T, Γ)`, consisting of all prime
ideals of `(T, Γ)`. -/
@[ext]
structure PrimeSpectrum (T : Type u) (Γ : Type v) [AddCommMonoid T] [AddCommMonoid Γ]
    [AddTernaryGammaSemiring T Γ] where
  /-- The underlying prime ideal of `(T, Γ)`. -/
  asIdeal : _root_.AddTernaryGammaSemiring.Ideal T Γ
  /-- Proof that `asIdeal` is prime. -/
  isPrime : Ideal.IsPrime asIdeal

attribute [instance] PrimeSpectrum.isPrime

namespace PrimeSpectrum
section Zariski
variable {T : Type u} {Γ : Type v} [AddCommMonoid T] [AddCommMonoid Γ] [AddTernaryGammaSemiring T Γ]

/-- `SetLike` instance identifying a point of `PrimeSpectrum T Γ` with its underlying subset. -/
instance instSetLike : SetLike (PrimeSpectrum T Γ) T where
  coe P := P.asIdeal
  coe_injective _ _ h := PrimeSpectrum.ext (SetLike.coe_injective h)

/-- Coercion of a point of `PrimeSpectrum T Γ` to `Set T` is its underlying ideal. -/
theorem coe_def (P : PrimeSpectrum T Γ) : (P : Set T) = P.asIdeal := rfl

/-- Membership in a point of `PrimeSpectrum T Γ` is membership in its underlying ideal. -/
theorem mem_iff {P : PrimeSpectrum T Γ} {x : T} : x ∈ P ↔ x ∈ P.asIdeal := Iff.rfl

/-- The Zariski zero locus `V(s) = {P ∈ Spec(T) | s ⊆ P}` of a subset `s ⊆ T`. -/
def zeroLocus (s : Set T) : Set (PrimeSpectrum T Γ) := {P | s ⊆ P.asIdeal}

/-- Definitional unfolding of `PrimeSpectrum.zeroLocus`. -/
theorem zeroLocus_def (s : Set T) :
    zeroLocus (Γ := Γ) s = {P : PrimeSpectrum T Γ | s ⊆ P.asIdeal} := by rfl

/-- A prime ideal belongs to `zeroLocus s` if and only if it contains `s`. -/
@[simp, grind =] theorem mem_zeroLocus_iff {s : Set T} {P : PrimeSpectrum T Γ} :
    P ∈ zeroLocus (Γ := Γ) s ↔ s ⊆ P.asIdeal := Iff.rfl

/-- The zero locus of the empty set is the entire prime spectrum. -/
@[simp] theorem zeroLocus_empty : zeroLocus (Γ := Γ) (∅ : Set T) = Set.univ :=
  Set.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ Set.empty_subset _⟩

/-- The zero locus of `{0}` is the entire prime spectrum. -/
@[simp] theorem zeroLocus_singleton_zero : zeroLocus (Γ := Γ) ({0} : Set T) = Set.univ :=
  Set.ext fun P ↦ ⟨fun _ ↦ trivial, fun _ ↦ Set.singleton_subset_iff.mpr P.asIdeal.zero_mem⟩

/-- The zero locus of `Set.univ` is empty, since every prime ideal is proper. -/
@[simp] theorem zeroLocus_univ : zeroLocus (Γ := Γ) (Set.univ : Set T) = ∅ := by
  ext P; simp only [mem_zeroLocus_iff, Set.univ_subset_iff, Set.mem_empty_iff_false, iff_false]
  exact fun h ↦ P.isPrime.ne_top
    (_root_.AddTernaryGammaSemiring.Ideal.eq_top_iff_forall.mpr fun x ↦
      Set.eq_univ_iff_forall.mp h x)

/-- `zeroLocus` turns indexed unions into indexed intersections. -/
theorem zeroLocus_iUnion {ι : Sort*} (f : ι → Set T) :
    zeroLocus (Γ := Γ) (⋃ i, f i) = ⋂ i, zeroLocus (Γ := Γ) (f i) := by
  ext P; simp only [mem_zeroLocus_iff, Set.iUnion_subset_iff, Set.mem_iInter]

/-- `zeroLocus` turns set unions `⋃₀ S` into intersections. -/
theorem zeroLocus_sUnion (S : Set (Set T)) :
    zeroLocus (Γ := Γ) (⋃₀ S) = ⋂ s ∈ S, zeroLocus (Γ := Γ) s := by
  ext P; simp only [mem_zeroLocus_iff, Set.sUnion_subset_iff, Set.mem_iInter]

/-- The zero locus of the ideal generated by `s` equals the zero locus of `s`. -/
@[simp] theorem zeroLocus_span (s : Set T) :
    zeroLocus (Γ := Γ) (_root_.AddTernaryGammaSemiring.Ideal.span Γ s : Set T) =
      zeroLocus (Γ := Γ) s := by
  ext P
  simp only [mem_zeroLocus_iff, SetLike.coe_subset_coe,
    _root_.AddTernaryGammaSemiring.Ideal.span_le]

/-- Binary union identity for zero loci of ternary `Γ`-ideals: `V(A) ∪ V(B) = V(⟨A Γ B Γ T⟩)`. -/
theorem zeroLocus_union_eq_submonoidTernaryProd
    (A B : _root_.AddTernaryGammaSemiring.Ideal T Γ) :
    zeroLocus (Γ := Γ) (A : Set T) ∪ zeroLocus (Γ := Γ) (B : Set T) =
      zeroLocus (Γ := Γ) (submonoidTernaryProd Γ (A : Set T) (B : Set T) Set.univ : Set T) := by
  ext P; simp only [Set.mem_union, mem_zeroLocus_iff, SetLike.coe_subset_coe]
  change (A ≤ P.asIdeal ∨ B ≤ P.asIdeal) ↔
    submonoidTernaryProd Γ (A : Set T) (B : Set T) Set.univ ≤ P.asIdeal.toAddSubmonoid
  rw [submonoidTernaryProd_le_iff, _root_.AddTernaryGammaSemiring.Ideal.coe_toAddSubmonoid]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro (hA | hB)
    · exact (setTernaryProd_mono (SetLike.coe_subset_coe.mpr hA)
        Set.Subset.rfl Set.Subset.rfl).trans P.asIdeal.setTernaryProd_left_subset
    · exact (setTernaryProd_mono Set.Subset.rfl
        (SetLike.coe_subset_coe.mpr hB) Set.Subset.rfl).trans P.asIdeal.setTernaryProd_mid_subset
  · have htop :
        setTernaryProd Γ (A : Set T) (B : Set T)
          ((⊤ : _root_.AddTernaryGammaSemiring.Ideal T Γ) : Set T) ⊆ P.asIdeal := by
      rwa [_root_.AddTernaryGammaSemiring.Ideal.coe_top]
    exact (P.isPrime.le_or_le_of_setTernaryProd_subset htop).elim Or.inl fun h' ↦
      h'.elim Or.inr fun hT ↦ False.elim (P.isPrime.ne_top (top_unique hT))

/-- An ideal and its prime radical define the same Zariski zero locus. -/
@[simp] theorem zeroLocus_primeRadical (I : _root_.AddTernaryGammaSemiring.Ideal T Γ) :
    zeroLocus (Γ := Γ) (Ideal.primeRadical I : Set T) = zeroLocus (Γ := Γ) (I : Set T) := by
  ext P; simp only [mem_zeroLocus_iff, SetLike.coe_subset_coe]
  exact ⟨(Ideal.le_primeRadical I).trans, fun h ↦ Ideal.primeRadical_le_of_isPrime h⟩

/-- The Zariski topology on `PrimeSpectrum T Γ`, whose closed sets are precisely the zero loci
`zeroLocus (I : Set T)` of ternary `Γ`-ideals `I : AddTernaryGammaSemiring.Ideal T Γ`. -/
instance instTopologicalSpace : TopologicalSpace (PrimeSpectrum T Γ) :=
  TopologicalSpace.ofClosed
    {Z | ∃ I : _root_.AddTernaryGammaSemiring.Ideal T Γ, Z = zeroLocus (Γ := Γ) (I : Set T)}
    ⟨⊤, by simp only [_root_.AddTernaryGammaSemiring.Ideal.coe_top, zeroLocus_univ]⟩
    (fun A hA ↦ by
      refine ⟨_root_.AddTernaryGammaSemiring.Ideal.span Γ
        (⋃ (I : _root_.AddTernaryGammaSemiring.Ideal T Γ)
          (_ : zeroLocus (Γ := Γ) (I : Set T) ∈ A), (I : Set T)), ?_⟩
      rw [zeroLocus_span]; ext P
      simp only [Set.mem_sInter, mem_zeroLocus_iff, Set.iUnion_subset_iff]
      exact ⟨fun h I hI ↦ h _ hI, fun h _ hZ ↦ by obtain ⟨I, rfl⟩ := hA hZ; exact h I hZ⟩)
    (by
      rintro _ ⟨I₁, rfl⟩ _ ⟨I₂, rfl⟩
      exact ⟨_root_.AddTernaryGammaSemiring.Ideal.span Γ
        (submonoidTernaryProd Γ (I₁ : Set T) (I₂ : Set T) Set.univ : Set T), by
          rw [zeroLocus_span, zeroLocus_union_eq_submonoidTernaryProd]⟩)

/-- A subset of `PrimeSpectrum T Γ` is Zariski open iff its complement is the zero locus of an
ideal of `(T, Γ)`. -/
theorem isOpen_iff {U : Set (PrimeSpectrum T Γ)} :
    IsOpen U ↔ ∃ I : _root_.AddTernaryGammaSemiring.Ideal T Γ,
      Uᶜ = zeroLocus (Γ := Γ) (I : Set T) := Iff.rfl

/-- A subset of `PrimeSpectrum T Γ` is Zariski closed iff it is the zero locus of an ideal of
`(T, Γ)`. -/
theorem isClosed_iff {Z : Set (PrimeSpectrum T Γ)} :
    IsClosed Z ↔ ∃ I : _root_.AddTernaryGammaSemiring.Ideal T Γ,
      Z = zeroLocus (Γ := Γ) (I : Set T) := by
  rw [← isOpen_compl_iff, isOpen_iff, compl_compl]

/-- Every `zeroLocus s` is closed in the Zariski topology on `PrimeSpectrum T Γ`. -/
theorem isClosed_zeroLocus (s : Set T) : IsClosed (zeroLocus (Γ := Γ) s) :=
  isClosed_iff.mpr ⟨_root_.AddTernaryGammaSemiring.Ideal.span Γ s, (zeroLocus_span s).symm⟩

/-- The Zariski closure of a singleton `{P}` in `PrimeSpectrum T Γ` is
`zeroLocus (P.asIdeal : Set T)`. -/
theorem closure_singleton (P : PrimeSpectrum T Γ) :
    closure ({P} : Set (PrimeSpectrum T Γ)) = zeroLocus (Γ := Γ) (P.asIdeal : Set T) := by
  refine Set.Subset.antisymm
    (closure_minimal (Set.singleton_subset_iff.mpr Set.Subset.rfl)
      (isClosed_zeroLocus (P.asIdeal : Set T))) ?_
  obtain ⟨I, hcl⟩ := isClosed_iff.mp (isClosed_closure (s := ({P} : Set (PrimeSpectrum T Γ))))
  have hIP : (I : Set T) ⊆ P.asIdeal := by
    have hP : P ∈ closure ({P} : Set (PrimeSpectrum T Γ)) := subset_closure rfl
    rwa [hcl, mem_zeroLocus_iff] at hP
  intro Q hQ
  rw [hcl, mem_zeroLocus_iff]
  exact hIP.trans hQ

/-- The Zariski topology on `PrimeSpectrum T Γ` satisfies the `T₀` separation axiom. -/
instance instT0Space : T0Space (PrimeSpectrum T Γ) := by
  rw [t0Space_iff_inseparable]
  intro P Q hPQ
  have hcl :
      zeroLocus (Γ := Γ) (P.asIdeal : Set T) = zeroLocus (Γ := Γ) (Q.asIdeal : Set T) := by
    rw [← closure_singleton P, ← closure_singleton Q, inseparable_iff_closure_eq.mp hPQ]
  have hPQ_le : P.asIdeal ≤ Q.asIdeal :=
    SetLike.coe_subset_coe.mp (mem_zeroLocus_iff.mp (hcl ▸ mem_zeroLocus_iff.mpr Set.Subset.rfl))
  have hQP_le : Q.asIdeal ≤ P.asIdeal :=
    SetLike.coe_subset_coe.mp
      (mem_zeroLocus_iff.mp (hcl.symm ▸ mem_zeroLocus_iff.mpr Set.Subset.rfl))
  exact PrimeSpectrum.ext (le_antisymm hPQ_le hQP_le)

end Zariski
end PrimeSpectrum

/-! ### Concrete Prime and Semiprime Examples over `(ℕ, ℕ)` -/

section NatExamples

private def natDvdIdeal (k : ℕ) : _root_.AddTernaryGammaSemiring.Ideal ℕ ℕ where
  carrier := {n : ℕ | k ∣ n}
  zero_mem' := dvd_zero k
  add_mem' ha hb := Nat.dvd_add ha hb
  mul_left_mem' {a b c α β} ha :=
    (nat_ternaryMul_apply a α b β c).symm ▸ (((ha.mul_right α).mul_right b).mul_right β).mul_right c
  mul_mid_mem' {a b c α β} hb :=
    (nat_ternaryMul_apply a α b β c).symm ▸ ((hb.mul_left (a * α)).mul_right β).mul_right c
  mul_right_mem' {a b c α β} hc :=
    (nat_ternaryMul_apply a α b β c).symm ▸ hc.mul_left (a * α * b * β)

private lemma mem_spanSingleton_nat_iff {k n : ℕ} :
    n ∈ _root_.AddTernaryGammaSemiring.Ideal.spanSingleton ℕ k ↔ k ∣ n := by
  refine ⟨fun h ↦
    (_root_.AddTernaryGammaSemiring.Ideal.spanSingleton_le_iff_mem (I := natDvdIdeal k)).mpr
      (dvd_refl k) h, ?_⟩
  rintro ⟨m, rfl⟩
  have hm : m • k ∈ _root_.AddTernaryGammaSemiring.Ideal.spanSingleton ℕ k :=
    nsmul_mem (_root_.AddTernaryGammaSemiring.Ideal.mem_spanSingleton_self k) m
  rwa [smul_eq_mul, mul_comm] at hm

namespace Ideal

open _root_.AddTernaryGammaSemiring.Ideal

/-- The zero ideal `⊥` in `(ℕ, ℕ)` is prime. -/
instance instIsPrimeBotNat : IsPrime (⊥ : _root_.AddTernaryGammaSemiring.Ideal ℕ ℕ) := by
  rw [isPrime_iff_spanSingleton]
  refine ⟨ne_top_iff_exists.mpr ⟨1, by simp only [mem_bot, one_ne_zero,
    not_false_eq_true]⟩, fun a b c hsub ↦ ?_⟩
  have hmem := hsub (ternaryMul_mem_setTernaryProd (mem_spanSingleton_self a) 1
    (mem_spanSingleton_self b) 1 (mem_spanSingleton_self c))
  rw [SetLike.mem_coe, mem_bot, nat_ternaryMul_apply, mul_one, mul_one, mul_eq_zero,
    mul_eq_zero] at hmem
  simp only [mem_bot]
  exact hmem.elim (fun h ↦ h.elim Or.inl (Or.inr ∘ Or.inl)) (Or.inr ∘ Or.inr)

/-- The principal ternary `ℕ`-ideal `⟨2⟩` in `(ℕ, ℕ)` is prime. -/
instance instIsPrimeSpanSingletonTwoNat : IsPrime (spanSingleton ℕ (2 : ℕ)) := by
  rw [isPrime_iff_spanSingleton]
  refine ⟨ne_top_iff_exists.mpr ⟨1, by rw [mem_spanSingleton_nat_iff]; decide⟩,
    fun a b c hsub ↦ ?_⟩
  have hmem := hsub (ternaryMul_mem_setTernaryProd (mem_spanSingleton_self a) 1
    (mem_spanSingleton_self b) 1 (mem_spanSingleton_self c))
  rw [SetLike.mem_coe, mem_spanSingleton_nat_iff, nat_ternaryMul_apply, mul_one, mul_one,
    Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, Nat.mul_mod a b] at hmem
  simp only [mem_spanSingleton_nat_iff, Nat.dvd_iff_mod_eq_zero]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;> simp_all

/-- The principal ideal `⟨4⟩` in `(ℕ, ℕ)` is not semiprime (`2 ∉ ⟨4⟩`). -/
theorem not_isSemiprime_spanSingleton_four_nat :
    ¬ IsSemiprime (spanSingleton ℕ (4 : ℕ)) := by
  intro hsemi
  have hsub : setTernaryProd ℕ (spanSingleton ℕ (2 : ℕ) : Set ℕ)
      (spanSingleton ℕ (2 : ℕ) : Set ℕ) (spanSingleton ℕ (2 : ℕ) : Set ℕ) ⊆
      spanSingleton ℕ (4 : ℕ) := by
    rintro _ ⟨a, ha, α, b, hb, β, c, hc, rfl⟩
    rw [SetLike.mem_coe, mem_spanSingleton_nat_iff] at ha hb hc ⊢
    obtain ⟨ka, rfl⟩ := ha; obtain ⟨kb, rfl⟩ := hb; obtain ⟨kc, rfl⟩ := hc
    exact ⟨2 * ka * α * kb * β * kc, by rw [nat_ternaryMul_apply]; ring⟩
  have h2 := isSemiprime_iff_spanSingleton.mp hsemi 2 hsub
  rw [mem_spanSingleton_nat_iff] at h2; exact absurd h2 (by decide)

/-- The principal ideal `⟨4⟩` in `(ℕ, ℕ)` is not prime. -/
theorem not_isPrime_spanSingleton_four_nat : ¬ IsPrime (spanSingleton ℕ (4 : ℕ)) :=
  fun hP ↦ not_isSemiprime_spanSingleton_four_nat hP.isSemiprime

/-- `(ℕ, ℕ)` admits both prime and non-prime ternary `ℕ`-ideals. -/
theorem exists_isPrime_and_not_isPrime_nat :
    (∃ P : _root_.AddTernaryGammaSemiring.Ideal ℕ ℕ, IsPrime P) ∧
      ∃ I : _root_.AddTernaryGammaSemiring.Ideal ℕ ℕ, ¬ IsPrime I :=
  ⟨⟨spanSingleton ℕ 2, inferInstance⟩,
    ⟨spanSingleton ℕ 4, not_isPrime_spanSingleton_four_nat⟩⟩

/-- `(ℕ, ℕ)` admits both semiprime and non-semiprime ternary `ℕ`-ideals. -/
theorem exists_isSemiprime_and_not_isSemiprime_nat :
    (∃ I : _root_.AddTernaryGammaSemiring.Ideal ℕ ℕ, IsSemiprime I) ∧
      ∃ J : _root_.AddTernaryGammaSemiring.Ideal ℕ ℕ, ¬ IsSemiprime J :=
  ⟨⟨spanSingleton ℕ 2, inferInstance⟩,
    ⟨spanSingleton ℕ 4, not_isSemiprime_spanSingleton_four_nat⟩⟩

end Ideal

namespace PrimeSpectrum

/-- `PrimeSpectrum ℕ ℕ` is nontrivial, witnessed by `⊥` and `⟨2⟩`. -/
instance instNontrivialNat : Nontrivial (PrimeSpectrum ℕ ℕ) where
  exists_pair_ne := by
    refine ⟨⟨⊥, inferInstance⟩,
      ⟨_root_.AddTernaryGammaSemiring.Ideal.spanSingleton ℕ 2, inferInstance⟩, fun h ↦ ?_⟩
    have heq :
        (⊥ : _root_.AddTernaryGammaSemiring.Ideal ℕ ℕ) =
          _root_.AddTernaryGammaSemiring.Ideal.spanSingleton ℕ 2 :=
      congrArg PrimeSpectrum.asIdeal h
    have h2 : (2 : ℕ) ∈ _root_.AddTernaryGammaSemiring.Ideal.spanSingleton ℕ 2 :=
      _root_.AddTernaryGammaSemiring.Ideal.mem_spanSingleton_self 2
    rw [← heq, _root_.AddTernaryGammaSemiring.Ideal.mem_bot] at h2
    exact absurd h2 (by decide)

end PrimeSpectrum

/-- The singleton `{(1 : ℕ)}` is an `m`-system in `(ℕ, ℕ)`. -/
theorem isMSystem_singleton_one_nat : IsMSystem ℕ ({(1 : ℕ)} : Set ℕ) := by
  rintro _ _ _ rfl rfl rfl
  exact ⟨1, _root_.AddTernaryGammaSemiring.Ideal.mem_spanSingleton_self 1,
    1, _root_.AddTernaryGammaSemiring.Ideal.mem_spanSingleton_self 1,
    1, _root_.AddTernaryGammaSemiring.Ideal.mem_spanSingleton_self 1, 1, 1, rfl⟩

/-- The singleton `{(2 : ℕ)}` is not an `m`-system in `(ℕ, ℕ)`. -/
theorem not_isMSystem_singleton_two_nat : ¬ IsMSystem ℕ ({(2 : ℕ)} : Set ℕ) := by
  intro hM
  obtain ⟨a', ha', b', hb', c', hc', α, β, hmul⟩ :=
    hM (Set.mem_singleton 2) (Set.mem_singleton 2) (Set.mem_singleton 2)
  rw [mem_spanSingleton_nat_iff] at ha' hb' hc'
  obtain ⟨ka, rfl⟩ := ha'; obtain ⟨kb, rfl⟩ := hb'; obtain ⟨kc, rfl⟩ := hc'
  rw [Set.mem_singleton_iff, nat_ternaryMul_apply] at hmul
  have hdvd : 8 ∣ (2 : ℕ) := ⟨ka * α * kb * β * kc, by rw [← hmul]; ring⟩
  exact absurd hdvd (by decide)

/-- `(ℕ, ℕ)` admits both nonempty `m`-systems and nonempty subsets that are not `m`-systems. -/
theorem exists_isMSystem_and_not_isMSystem_nat :
    (∃ M : Set ℕ, M.Nonempty ∧ IsMSystem ℕ M) ∧ ∃ N : Set ℕ, N.Nonempty ∧ ¬ IsMSystem ℕ N :=
  ⟨⟨{1}, Set.singleton_nonempty 1, isMSystem_singleton_one_nat⟩,
    ⟨{2}, Set.singleton_nonempty 2, not_isMSystem_singleton_two_nat⟩⟩

end NatExamples

/-! ### Rectangular Matrix Ternary `Γ`-Semiring and Morita Spectrum Equivalence -/

section MatrixSemiring
variable {m n S : Type*} [Fintype m] [Fintype n] [Semiring S]

/-- Canonical ternary `Γ`-semiring structure on rectangular matrices `Matrix m n S` paired against
`Matrix n m S`, with pentary product `[A Φ B Ψ C] = A * Φ * B * Ψ * C`. -/
instance instAddTernaryGammaSemiringMatrix :
    AddTernaryGammaSemiring (Matrix m n S) (Matrix n m S) where
  ternaryMul A Φ B Ψ C := A * Φ * B * Ψ * C
  ternaryMul_add_first _ _ _ _ _ _ := by simp only [Matrix.add_mul]
  ternaryMul_add_second _ _ _ _ _ _ := by simp only [Matrix.mul_add, Matrix.add_mul]
  ternaryMul_add_third _ _ _ _ _ _ := by simp only [Matrix.mul_add, Matrix.add_mul]
  ternaryMul_add_fourth _ _ _ _ _ _ := by simp only [Matrix.mul_add, Matrix.add_mul]
  ternaryMul_add_fifth _ _ _ _ _ _ := by simp only [Matrix.mul_add]
  ternaryMul_zero_first _ _ _ _ := by simp only [Matrix.zero_mul]
  ternaryMul_zero_second _ _ _ _ := by simp only [Matrix.mul_zero, Matrix.zero_mul]
  ternaryMul_zero_third _ _ _ _ := by simp only [Matrix.mul_zero, Matrix.zero_mul]
  ternaryMul_zero_fourth _ _ _ _ := by simp only [Matrix.mul_zero, Matrix.zero_mul]
  ternaryMul_zero_fifth _ _ _ _ := by simp only [Matrix.mul_zero]
  ternaryMul_assoc_left _ _ _ _ _ _ _ _ _ := by simp only [Matrix.mul_assoc]
  ternaryMul_assoc_right _ _ _ _ _ _ _ _ _ := by simp only [Matrix.mul_assoc]

/-- Evaluation of `ternaryMul` on rectangular matrices as the five-fold matrix product
`A * Φ * B * Ψ * C`. -/
@[simp, grind =] theorem matrix_ternaryMul_apply (A : Matrix m n S) (Φ : Matrix n m S)
    (B : Matrix m n S) (Ψ : Matrix n m S) (C : Matrix m n S) :
    ternaryMul A Φ B Ψ C = A * Φ * B * Ψ * C := rfl

end MatrixSemiring

section RectangularMorita

private lemma mul_entry_mem_of_left {l m n S : Type*} [Fintype m] [Semiring S]
    (J : _root_.Ideal S) [J.IsTwoSided] {M : Matrix l m S} (hM : ∀ p q, M p q ∈ J)
    (N : Matrix m n S) (p : l) (q : n) : (M * N) p q ∈ J := by
  rw [Matrix.mul_apply]; exact sum_mem fun k _ ↦ J.mul_mem_right (N k q) (hM p k)

private lemma mul_entry_mem_of_right {l m n S : Type*} [Fintype m] [Semiring S]
    (J : _root_.Ideal S) {M : Matrix l m S} {N : Matrix m n S} (hN : ∀ p q, N p q ∈ J)
    (p : l) (q : n) : (M * N) p q ∈ J := by
  rw [Matrix.mul_apply]; exact sum_mem fun k _ ↦ J.mul_mem_left (M p k) (hN k q)

private lemma single_entry_in_ideal_iff {m n S : Type*} [DecidableEq m] [DecidableEq n]
    [Semiring S] (J : _root_.Ideal S) (p : m) (q : n) (s : S) :
    (∀ p' q', Matrix.single p q s p' q' ∈ J) ↔ s ∈ J := by
  refine ⟨fun h ↦ by simpa only [Matrix.single_apply_same] using h p q, fun hs p' q' ↦ ?_⟩
  rw [Matrix.single_apply]; split_ifs
  · exact hs
  · exact J.zero_mem

section DecidableMatrixHelpers
variable {m n S : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Semiring S]

private lemma matrix_ternaryMul_single (u p : m) (q₀ q w : n) (p₀ : m) (x y : S)
    (A : Matrix m n S) :
    ternaryMul (Matrix.single u q₀ x) (Matrix.single q₀ p (1 : S))
      A (Matrix.single q p₀ (1 : S)) (Matrix.single p₀ w y) =
      Matrix.single u w (x * A p q * y) := by
  simp only [matrix_ternaryMul_apply, Matrix.single_mul_single_same,
    Matrix.single_mul_mul_single, mul_one]

private lemma single_entry_mem_of_mem
    {I : _root_.AddTernaryGammaSemiring.Ideal (Matrix m n S) (Matrix n m S)}
    {A : Matrix m n S} (hA : A ∈ I) (u p : m) (w q : n) :
    Matrix.single u w (A p q) ∈ I := by
  have heq := matrix_ternaryMul_single u p w q w p (1 : S) (1 : S) A
  rw [one_mul, mul_one] at heq; exact heq ▸ I.mul_mid_mem hA

end DecidableMatrixHelpers

section MoritaEquiv
variable {m n S : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  [Nonempty m] [Nonempty n] [Semiring S]

variable (m n S) in
/-- Order isomorphism between two-sided ideals of a unital semiring `S` and ternary `Γ`-ideals of
`Matrix m n S` (paired with `Matrix n m S`) for finite nonempty index types `m` and `n`, sending
`J` to `{A | ∀ p q, A p q ∈ J}` and `I` to `{s | ∀ p q, Matrix.single p q s ∈ I}`. -/
def matrixIdealOrderIso :
    {J : _root_.Ideal S // J.IsTwoSided} ≃o
      _root_.AddTernaryGammaSemiring.Ideal (Matrix m n S) (Matrix n m S) where
  toFun J :=
    { carrier := {A : Matrix m n S | ∀ p q, A p q ∈ J.1}
      zero_mem' := fun _ _ ↦ by simp only [Matrix.zero_apply, J.1.zero_mem]
      add_mem' := fun ha hb p q ↦ J.1.add_mem (ha p q) (hb p q)
      mul_left_mem' := fun {A B C Φ Ψ} hA ↦ by
        have := J.2
        exact mul_entry_mem_of_left J.1 (mul_entry_mem_of_left J.1
          (mul_entry_mem_of_left J.1 (mul_entry_mem_of_left J.1 hA Φ) B) Ψ) C
      mul_mid_mem' := fun {_ B C Φ Ψ} hB ↦ by
        have := J.2
        exact mul_entry_mem_of_left J.1 (mul_entry_mem_of_left J.1
          (mul_entry_mem_of_right J.1 hB) Ψ) C
      mul_right_mem' := fun {_ _ _ _ _} hC ↦ mul_entry_mem_of_right J.1 hC }
  invFun I :=
    ⟨{ carrier := {s : S | ∀ p : m, ∀ q : n, Matrix.single p q s ∈ I}
       zero_mem' := fun p q ↦ by simp only [Matrix.single_zero, I.zero_mem]
       add_mem' := fun {a b} ha hb p q ↦
         (Matrix.single_add p q a b).symm ▸ I.add_mem (ha p q) (hb p q)
       smul_mem' := fun r s hs p q ↦ by
         have heq := matrix_ternaryMul_single p p q q q p r (1 : S) (Matrix.single p q s)
         rw [Matrix.single_apply_same, mul_one] at heq; exact heq ▸ I.mul_mid_mem (hs p q) },
     ⟨fun {s} r hs p q ↦ by
       have heq := matrix_ternaryMul_single p p q q q p (1 : S) r (Matrix.single p q s)
       rw [Matrix.single_apply_same, one_mul] at heq; exact heq ▸ I.mul_mid_mem (hs p q)⟩⟩
  left_inv J := by
    obtain ⟨p₀⟩ := ‹Nonempty m›; obtain ⟨q₀⟩ := ‹Nonempty n›; ext s
    exact ⟨fun h ↦ (single_entry_in_ideal_iff J.1 p₀ q₀ s).mp (h p₀ q₀),
      fun hs p q ↦ (single_entry_in_ideal_iff J.1 p q s).mpr hs⟩
  right_inv I := by
    ext A; refine ⟨fun hA ↦ ?_, fun hA p q u w ↦ single_entry_mem_of_mem hA u p w q⟩
    rw [Matrix.matrix_eq_sum_single A]; exact sum_mem fun p _ ↦ sum_mem fun q _ ↦ hA p q p q
  map_rel_iff' {J₁ J₂} := by
    obtain ⟨p₀⟩ := ‹Nonempty m›; obtain ⟨q₀⟩ := ‹Nonempty n›
    exact ⟨fun h s hs ↦ (single_entry_in_ideal_iff J₂.1 p₀ q₀ s).mp
        (h ((single_entry_in_ideal_iff J₁.1 p₀ q₀ s).mpr hs)),
      fun h _ hA p q ↦ h (hA p q)⟩

/-- A matrix `A` belongs to `matrixIdealOrderIso m n S J` iff every entry of `A` lies in `J`. -/
@[grind =] theorem mem_matrixIdealOrderIso_iff {J : {J : _root_.Ideal S // J.IsTwoSided}}
    {A : Matrix m n S} : A ∈ matrixIdealOrderIso m n S J ↔ ∀ p q, A p q ∈ J.1 := Iff.rfl

/-- An element `s : S` belongs to `(matrixIdealOrderIso m n S).symm I` iff every single-entry
matrix `Matrix.single p q s` lies in `I`. -/
@[grind =] theorem mem_symm_matrixIdealOrderIso_iff
    {I : _root_.AddTernaryGammaSemiring.Ideal (Matrix m n S) (Matrix n m S)} {s : S} :
    s ∈ ((matrixIdealOrderIso m n S).symm I).1 ↔ ∀ p q, Matrix.single p q s ∈ I := Iff.rfl

/-- Single-position membership criterion for `(matrixIdealOrderIso m n S).symm I`: `s` belongs to
the corresponding ideal of `S` iff `Matrix.single p₀ q₀ s ∈ I` for one fixed position `(p₀, q₀)`. -/
theorem mem_symm_matrixIdealOrderIso_iff_single
    {I : _root_.AddTernaryGammaSemiring.Ideal (Matrix m n S) (Matrix n m S)}
    (p₀ : m) (q₀ : n) {s : S} :
    s ∈ ((matrixIdealOrderIso m n S).symm I).1 ↔ Matrix.single p₀ q₀ s ∈ I := by
  rw [mem_symm_matrixIdealOrderIso_iff]
  exact ⟨fun h ↦ h p₀ q₀, fun h p q ↦ by
    simpa only [Matrix.single_apply_same] using single_entry_mem_of_mem h p p₀ q q₀⟩

/-- Subtractive ideal preservation under `matrixIdealOrderIso`: `M_{m × n}(J)` is subtractive in
`Matrix m n S` if and only if `J` is subtractive in `S`. -/
theorem isSubtractive_matrixIdealOrderIso_iff (J : {J : _root_.Ideal S // J.IsTwoSided}) :
    (matrixIdealOrderIso m n S J).IsSubtractive ↔ J.1.IsSubtractive := by
  rw [_root_.AddTernaryGammaSemiring.Ideal.isSubtractive_iff, _root_.Ideal.isSubtractive_iff]
  obtain ⟨p₀⟩ := ‹Nonempty m›; obtain ⟨q₀⟩ := ‹Nonempty n›
  refine ⟨fun h x y hxy hy ↦ ?_, fun h A B hAB hB p q ↦ h (hAB p q) (hB p q)⟩
  have hadd : Matrix.single p₀ q₀ x + Matrix.single p₀ q₀ y ∈ matrixIdealOrderIso m n S J := by
    rw [← Matrix.single_add]; exact (single_entry_in_ideal_iff J.1 p₀ q₀ (x + y)).mpr hxy
  exact (single_entry_in_ideal_iff J.1 p₀ q₀ x).mp
    (h hadd ((single_entry_in_ideal_iff J.1 p₀ q₀ y).mpr hy))

/-- Primality preservation under `matrixIdealOrderIso`: `M_{m × n}(J)` is a prime ternary
`Γ`-ideal of `Matrix m n S` if and only if `J` is a two-sided prime ideal of `S`. -/
theorem isPrime_matrixIdealOrderIso_iff (J : {J : _root_.Ideal S // J.IsTwoSided}) :
    Ideal.IsPrime (matrixIdealOrderIso m n S J) ↔ J.1.IsTwoSidedPrime := by
  obtain ⟨p₀⟩ := ‹Nonempty m›; obtain ⟨q₀⟩ := ‹Nonempty n›; have := J.2
  have htop_iff : matrixIdealOrderIso m n S J = ⊤ ↔ J.1 = ⊤ := by
    rw [_root_.AddTernaryGammaSemiring.Ideal.eq_top_iff_forall, J.1.eq_top_iff_one]
    exact ⟨fun h ↦ by simpa only [Matrix.single_apply_same] using
      mem_matrixIdealOrderIso_iff.mp (h (Matrix.single p₀ q₀ 1)) p₀ q₀,
      fun h1 A p q ↦ by simpa only [mul_one] using J.1.mul_mem_left (A p q) h1⟩
  refine ⟨fun hP ↦ @_root_.Ideal.IsTwoSidedPrime.mk S _ J.1 J.2
    (mt htop_iff.mpr hP.ne_top) fun {J₁ J₂} h₁ h₂ hmul ↦ ?_,
    fun hP ↦ ⟨mt htop_iff.mp hP.ne_top, fun {A B C} hABC ↦ ?_⟩⟩
  · -- Step 1: Matrix primality implies two-sided primality in `S`.
    let M₁ := matrixIdealOrderIso m n S ⟨J₁, h₁⟩; let M₂ := matrixIdealOrderIso m n S ⟨J₂, h₂⟩
    have hprod : setTernaryProd (Matrix n m S) (M₁ : Set (Matrix m n S))
        (M₂ : Set (Matrix m n S))
        ((⊤ : _root_.AddTernaryGammaSemiring.Ideal (Matrix m n S) (Matrix n m S)) : Set _) ⊆
        matrixIdealOrderIso m n S J := by
      rintro _ ⟨X, hX, Φ, Y, hY, Ψ, Z, -, rfl⟩
      have hXΦY : ∀ p q, (X * Φ * Y) p q ∈ J.1 := fun p q ↦ by
        rw [Matrix.mul_apply]
        exact sum_mem fun k _ ↦ hmul _ (mul_entry_mem_of_left J₁ hX Φ p k) _ (hY k q)
      exact mul_entry_mem_of_left J.1 (mul_entry_mem_of_left J.1 hXΦY Ψ) Z
    exact (hP.le_or_le_of_setTernaryProd_subset hprod).elim
      (fun hle₁ ↦ Or.inl ((matrixIdealOrderIso m n S).map_rel_iff.mp hle₁))
      fun h' ↦ h'.elim
        (fun hle₂ ↦ Or.inr ((matrixIdealOrderIso m n S).map_rel_iff.mp hle₂))
        fun htop ↦ False.elim (hP.ne_top (top_unique htop))
  · -- Step 2: Two-sided primality in `S` implies matrix primality.
    let J₁ := (matrixIdealOrderIso m n S).symm A
    let J₂ := (matrixIdealOrderIso m n S).symm B
    let J₃ := (matrixIdealOrderIso m n S).symm C
    have := J₁.2; have := J₂.2; have := J₃.2
    have habc : ∀ a ∈ J₁.1, ∀ b ∈ J₂.1, ∀ c ∈ J₃.1, a * b * c ∈ J.1 := fun a ha b hb c hc ↦ by
      have hmem := hABC (ternaryMul_mem_setTernaryProd
        ((mem_symm_matrixIdealOrderIso_iff.mp ha) p₀ q₀) (Matrix.single q₀ p₀ 1)
        ((mem_symm_matrixIdealOrderIso_iff.mp hb) p₀ q₀) (Matrix.single q₀ p₀ 1)
        ((mem_symm_matrixIdealOrderIso_iff.mp hc) p₀ q₀))
      have heq := matrix_ternaryMul_single p₀ p₀ q₀ q₀ q₀ p₀ a c (Matrix.single p₀ q₀ b)
      rw [Matrix.single_apply_same] at heq
      have hsingle : Matrix.single p₀ q₀ (a * b * c) ∈ matrixIdealOrderIso m n S J := heq ▸ hmem
      simpa only [Matrix.single_apply_same] using mem_matrixIdealOrderIso_iff.mp hsingle p₀ q₀
    have hmul₁ : ∀ a ∈ J₁.1, ∀ z ∈ J₂.1 * J₃.1, a * z ∈ J.1 := fun a ha z hz ↦
      Submodule.mul_induction_on hz
        (fun b hb c hc ↦ (mul_assoc a b c).symm ▸ habc a ha b hb c hc)
        (fun _ _ hx hy ↦ mul_add a _ _ ▸ J.1.add_mem hx hy)
    exact (hP.le_or_le_of_mul_subset hmul₁).elim
      (fun h₁ ↦ Or.inl ((matrixIdealOrderIso m n S).symm_apply_le.mp h₁))
      fun h₂₃ ↦ (hP.le_or_le_of_mul_le h₂₃).elim
        (fun h₂ ↦ Or.inr (Or.inl ((matrixIdealOrderIso m n S).symm_apply_le.mp h₂)))
        (fun h₃ ↦ Or.inr (Or.inr ((matrixIdealOrderIso m n S).symm_apply_le.mp h₃)))

variable (m n S) in
/-- Morita Spectrum Homeomorphism: for finite nonempty index types `m` and `n` and a unital
semiring `S`, `P ↦ M_{m × n}(P)` induces a Zariski homeomorphism from `TwoSidedPrimeSpectrum S`
onto `PrimeSpectrum (Matrix m n S) (Matrix n m S)`. -/
def moritaSpectrumHomeomorph :
    TwoSidedPrimeSpectrum S ≃ₜ PrimeSpectrum (Matrix m n S) (Matrix n m S) where
  toFun P :=
    ⟨matrixIdealOrderIso m n S ⟨P.asIdeal, P.isTwoSidedPrime.toIsTwoSided⟩,
      (isPrime_matrixIdealOrderIso_iff _).mpr P.isTwoSidedPrime⟩
  invFun Q :=
    ⟨((matrixIdealOrderIso m n S).symm Q.asIdeal).1,
      (isPrime_matrixIdealOrderIso_iff ((matrixIdealOrderIso m n S).symm Q.asIdeal)).mp
        ((matrixIdealOrderIso m n S).apply_symm_apply Q.asIdeal ▸ Q.isPrime)⟩
  left_inv P := TwoSidedPrimeSpectrum.ext <|
    congrArg Subtype.val ((matrixIdealOrderIso m n S).symm_apply_apply
      ⟨P.asIdeal, P.isTwoSidedPrime.toIsTwoSided⟩)
  right_inv Q := PrimeSpectrum.ext ((matrixIdealOrderIso m n S).apply_symm_apply Q.asIdeal)
  continuous_toFun := continuous_iff_isClosed.mpr fun Z hZ ↦ by
    obtain ⟨I, rfl⟩ := PrimeSpectrum.isClosed_iff.mp hZ
    let J := (matrixIdealOrderIso m n S).symm I; have := J.2
    convert TwoSidedPrimeSpectrum.isClosed_zeroLocus_of_isTwoSided J.1 using 1
    ext P; simp only [Set.mem_preimage, PrimeSpectrum.mem_zeroLocus_iff,
      TwoSidedPrimeSpectrum.mem_zeroLocus_iff, SetLike.coe_subset_coe]
    exact (matrixIdealOrderIso m n S).symm_apply_le.symm
  continuous_invFun := continuous_iff_isClosed.mpr fun Z hZ ↦ by
    obtain ⟨J, hJ2, rfl⟩ := TwoSidedPrimeSpectrum.isClosed_iff.mp hZ
    let I := matrixIdealOrderIso m n S ⟨J, hJ2⟩
    convert PrimeSpectrum.isClosed_zeroLocus (I : Set (Matrix m n S)) using 1
    ext Q; simp only [Set.mem_preimage, TwoSidedPrimeSpectrum.mem_zeroLocus_iff,
      PrimeSpectrum.mem_zeroLocus_iff, SetLike.coe_subset_coe]
    exact (matrixIdealOrderIso m n S).le_symm_apply (x := ⟨J, hJ2⟩) (y := Q.asIdeal)

/-- The underlying ideal of `moritaSpectrumHomeomorph m n S P` is the matrix ideal corresponding to
`P.asIdeal`. -/
@[simp, grind =] theorem moritaSpectrumHomeomorph_asIdeal (P : TwoSidedPrimeSpectrum S) :
    (moritaSpectrumHomeomorph m n S P).asIdeal =
      matrixIdealOrderIso m n S ⟨P.asIdeal, P.isTwoSidedPrime.toIsTwoSided⟩ := by rfl

/-- The underlying ideal of `(moritaSpectrumHomeomorph m n S).symm Q` is the ideal of `S`
corresponding to `Q.asIdeal`. -/
@[simp, grind =] theorem moritaSpectrumHomeomorph_symm_asIdeal
    (Q : PrimeSpectrum (Matrix m n S) (Matrix n m S)) :
    ((moritaSpectrumHomeomorph m n S).symm Q).asIdeal =
      ((matrixIdealOrderIso m n S).symm Q.asIdeal).1 := by rfl

end MoritaEquiv
end RectangularMorita
end PaperLib.AddTernaryGammaSemiring
