module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse

/-!
# Conjugate-Self-Dual Quadratic Base Change and Galois Splitting Patching

Cyclic quadratic base change for conjugate-self-dual regular algebraic Satake families and Galois
representations on `GL_n`: order-two Galois sign characters and fixed-field descent, Legendre and
CRT bad-prime splitting patching, `dualWeight` and `conjDualSatake` characteristic-polynomial
symmetries, index-two Clifford irreducibility, `HeckePacket` base change, and concrete rank-two,
rank-three, dihedral, `GL₂(ℂ)`, and `ℤˣ` witnesses (Chenevier-Harris 2013 and Arthur-Clozel 1989).
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.QuadraticBasePatching

open Matrix Polynomial
open scoped ComplexConjugate NumberField

/-! ### Quadratic Galois Automorphisms, Sign Characters, and Fixed-Field Descent -/

/-- Integer sign attached to `σ : L ≃ₐ[E] L`, equal to `1` on `1` and `-1` otherwise. -/
noncomputable def galSignVal (E L : Type*) [Field E] [Field L] [Algebra E L]
    (σ : L ≃ₐ[E] L) : ℤ := by classical exact if σ = 1 then 1 else -1

/-- `galSignVal` evaluates to `1` at the identity automorphism. -/
@[scoped simp]
theorem galSignVal_one (E L : Type*) [Field E] [Field L] [Algebra E L] : galSignVal E L 1 = 1 := by
  classical simp [galSignVal]

/-- `galSignVal` evaluates to `-1` at any non-identity automorphism. -/
theorem galSignVal_of_ne_one {E L : Type*} [Field E] [Field L] [Algebra E L] {σ : L ≃ₐ[E] L}
    (hσ : σ ≠ 1) : galSignVal E L σ = -1 := by classical simp [galSignVal, hσ]

/-- Every value of `galSignVal` squares to `1`. -/
@[scoped simp]
theorem galSignVal_sq (E L : Type*) [Field E] [Field L] [Algebra E L] (σ : L ≃ₐ[E] L) :
    galSignVal E L σ ^ 2 = 1 := by
  classical
  by_cases hσ : σ = 1
  · simp [galSignVal, hσ]
  · simp [galSignVal, hσ]

/-- In a Galois automorphism group of cardinality `2`, every automorphism squares to `1`. -/
theorem aut_sq_eq_one {E L : Type*} [Field E] [Field L] [Algebra E L] [Finite (L ≃ₐ[E] L)]
    (hcard : Nat.card (L ≃ₐ[E] L) = 2) (σ : L ≃ₐ[E] L) : σ * σ = 1 := by
  let ft : Fintype (L ≃ₐ[E] L) := Fintype.ofFinite (L ≃ₐ[E] L)
  have hfc : @Fintype.card (L ≃ₐ[E] L) ft = 2 := by
    simpa [@Nat.card_eq_fintype_card (L ≃ₐ[E] L) ft] using hcard
  simpa [hfc, sq] using @pow_card_eq_one (L ≃ₐ[E] L) _ ft σ

/-- Every automorphism group of cardinality `2` admits a nontrivial involution. -/
theorem exists_gal_involution {E L : Type*} [Field E] [Field L] [Algebra E L] [Finite (L ≃ₐ[E] L)]
    (hcard : Nat.card (L ≃ₐ[E] L) = 2) : ∃ τ : L ≃ₐ[E] L, τ ≠ 1 ∧ τ * τ = 1 := by
  have hnt : Nontrivial (L ≃ₐ[E] L) :=
    (Finite.one_lt_card_iff_nontrivial (α := L ≃ₐ[E] L)).mp (by omega)
  exact let ⟨τ, hτ⟩ := exists_ne (1 : L ≃ₐ[E] L)
    ⟨τ, hτ, aut_sq_eq_one hcard τ⟩

/-- In an automorphism group of cardinality `2`, every element equals `1` or `τ`. -/
theorem aut_eq_one_or_eq {E L : Type*} [Field E] [Field L] [Algebra E L] [Finite (L ≃ₐ[E] L)]
    (hcard : Nat.card (L ≃ₐ[E] L) = 2) {τ : L ≃ₐ[E] L} (hτ : τ ≠ 1) (σ : L ≃ₐ[E] L) :
    σ = 1 ∨ σ = τ := by
  classical
  let ft : Fintype (L ≃ₐ[E] L) := Fintype.ofFinite (L ≃ₐ[E] L)
  have hfc : @Fintype.card (L ≃ₐ[E] L) ft = 2 := by
    simpa [@Nat.card_eq_fintype_card (L ≃ₐ[E] L) ft] using hcard
  have huniv : ({1, τ} : Finset (L ≃ₐ[E] L)) = @Finset.univ (L ≃ₐ[E] L) ft :=
    @Finset.eq_univ_of_card (L ≃ₐ[E] L) ft {1, τ} ((Finset.card_pair hτ.symm).trans hfc.symm)
  have hmem : σ ∈ ({1, τ} : Finset (L ≃ₐ[E] L)) := huniv.symm ▸ @Finset.mem_univ (L ≃ₐ[E] L) ft σ
  simpa [Finset.mem_insert, Finset.mem_singleton] using hmem

/-- Multiplicativity of `galSignVal` on an automorphism group of cardinality `2`. -/
theorem galSignVal_mul {E L : Type*} [Field E] [Field L] [Algebra E L] [Finite (L ≃ₐ[E] L)]
    (hcard : Nat.card (L ≃ₐ[E] L) = 2) (σ₁ σ₂ : L ≃ₐ[E] L) :
    galSignVal E L (σ₁ * σ₂) = galSignVal E L σ₁ * galSignVal E L σ₂ := by
  obtain ⟨τ, hτ, hτsq⟩ := exists_gal_involution hcard
  rcases aut_eq_one_or_eq hcard hτ σ₁ with rfl | rfl
  · simp
  · rcases aut_eq_one_or_eq hcard hτ σ₂ with rfl | rfl
    · simp [galSignVal_of_ne_one hτ]
    · rw [hτsq, galSignVal_one, galSignVal_of_ne_one hτ]
      norm_num

/-- Quadratic Galois sign character valued in `ℤˣ` on an order-two Galois group. -/
noncomputable def galSignUnits (E L : Type*) [Field E] [Field L] [Algebra E L] [Finite (L ≃ₐ[E] L)]
    (hcard : Nat.card (L ≃ₐ[E] L) = 2) : (L ≃ₐ[E] L) →* ℤˣ where
  toFun σ := ⟨galSignVal E L σ, galSignVal E L σ,
    by simpa [sq] using galSignVal_sq E L σ, by simpa [sq] using galSignVal_sq E L σ⟩
  map_one' := Units.ext (galSignVal_one E L)
  map_mul' σ₁ σ₂ := Units.ext (galSignVal_mul hcard σ₁ σ₂)

/-- Complex quadratic Galois character `ω_{L/E} : (L ≃ₐ[E] L) →* ℂˣ` on an order-two group. -/
noncomputable def galSignChar (E L : Type*) [Field E] [Field L] [Algebra E L] [Finite (L ≃ₐ[E] L)]
    (hcard : Nat.card (L ≃ₐ[E] L) = 2) : (L ≃ₐ[E] L) →* ℂˣ :=
  (Units.map (Int.castRingHom ℂ).toMonoidHom).comp (galSignUnits E L hcard)

/-- Underlying complex value of `galSignChar`. -/
@[scoped simp]
theorem galSignChar_val {E L : Type*} [Field E] [Field L] [Algebra E L] [Finite (L ≃ₐ[E] L)]
    (hcard : Nat.card (L ≃ₐ[E] L) = 2) (σ : L ≃ₐ[E] L) :
    ((galSignChar E L hcard σ : ℂˣ) : ℂ) = (galSignVal E L σ : ℂ) := rfl

/-- `galSignChar` is trivial on `σ` if and only if `σ = 1`, and squares to `1`. -/
theorem galSignChar_eq_one_iff {E L : Type*} [Field E] [Field L] [Algebra E L] [Finite (L ≃ₐ[E] L)]
    (hcard : Nat.card (L ≃ₐ[E] L) = 2) (σ : L ≃ₐ[E] L) :
    (galSignChar E L hcard σ = 1 ↔ σ = 1) ∧ galSignChar E L hcard σ ^ 2 = 1 := by
  refine ⟨⟨fun h ↦ ?_, fun h ↦ h ▸ map_one (galSignChar E L hcard)⟩, ?_⟩
  · by_contra hne
    have hval : ((galSignChar E L hcard σ : ℂˣ) : ℂ) = 1 := congrArg Units.val h
    rw [galSignChar_val, galSignVal_of_ne_one hne] at hval
    norm_num at hval
  · rw [← map_pow, sq, aut_sq_eq_one hcard σ, map_one]

/-- Character orthogonality: the sum of `galSignVal` over an order-two group vanishes. -/
theorem galSignVal_sum_zero {E L : Type*} [Field E] [Field L] [Algebra E L] [Fintype (L ≃ₐ[E] L)]
    (hcard : Fintype.card (L ≃ₐ[E] L) = 2) : ∑ σ : L ≃ₐ[E] L, galSignVal E L σ = 0 := by
  classical
  have hnc : Nat.card (L ≃ₐ[E] L) = 2 := by simpa [Nat.card_eq_fintype_card] using hcard
  obtain ⟨τ, hτ, _⟩ := exists_gal_involution hnc
  have huniv : (Finset.univ : Finset (L ≃ₐ[E] L)) = {1, τ} :=
    (Finset.eq_univ_of_card {1, τ} ((Finset.card_pair hτ.symm).trans hcard.symm)).symm
  rw [huniv, Finset.sum_pair hτ.symm, galSignVal_one, galSignVal_of_ne_one hτ]
  norm_num

/-- Brauer character idempotent identity on an order-two Galois automorphism group. -/
theorem galSignChar_idempotent {E L : Type*} [Field E] [Field L] [Algebra E L] [Fintype (L ≃ₐ[E] L)]
    (hcard : Fintype.card (L ≃ₐ[E] L) = 2) :
    (2 : ℂ)⁻¹ * ∑ σ : L ≃ₐ[E] L, (1 + (galSignVal E L σ : ℂ)) = 1 ∧
      (2 : ℂ)⁻¹ * ∑ σ : L ≃ₐ[E] L, (1 - (galSignVal E L σ : ℂ)) = 1 := by
  have hsum : ∑ σ : L ≃ₐ[E] L, (galSignVal E L σ : ℂ) = 0 := by
    exact_mod_cast galSignVal_sum_zero hcard
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_add_distrib, hsum, add_zero, Finset.sum_const, Finset.card_univ, hcard]
    norm_num
  · rw [Finset.sum_sub_distrib, hsum, sub_zero, Finset.sum_const, Finset.card_univ, hcard]
    norm_num

/-- Relative quadratic trace `x + τ x` attached to `τ : L ≃ₐ[E] L`. -/
def quadTrace {E L : Type*} [Field E] [Field L] [Algebra E L] (τ : L ≃ₐ[E] L) (x : L) : L := x + τ x

/-- Relative quadratic norm `x * τ x` attached to `τ : L ≃ₐ[E] L`. -/
def quadNorm {E L : Type*} [Field E] [Field L] [Algebra E L] (τ : L ≃ₐ[E] L) (x : L) : L := x * τ x

/-- For `τ * τ = 1`, `quadTrace` and `quadNorm` are `τ`-fixed and `quadNorm` is multiplicative. -/
theorem quadTrace_norm_props {E L : Type*} [Field E] [Field L] [Algebra E L] {τ : L ≃ₐ[E] L}
    (hτ : τ * τ = 1) (x y : L) :
    τ (quadTrace τ x) = quadTrace τ x ∧ τ (quadNorm τ x) = quadNorm τ x ∧
      quadNorm τ (x * y) = quadNorm τ x * quadNorm τ y := by
  have hτx : τ (τ x) = x := AlgEquiv.congr_fun hτ x
  refine ⟨by rw [quadTrace, map_add, hτx, add_comm], by rw [quadNorm, map_mul, hτx, mul_comm], ?_⟩
  simp only [quadNorm, map_mul]
  ring

/-- Radical norm `N(a + b θ) = a ^ 2 - b ^ 2 θ ^ 2` when `τ` fixes `a, b` and negates `θ`. -/
theorem quadNorm_rad_sub {E L : Type*} [Field E] [Field L] [Algebra E L] {τ : L ≃ₐ[E] L}
    {a b θ : L} (ha : τ a = a) (hb : τ b = b) (hθ : τ θ = -θ) :
    quadNorm τ (a + b * θ) = a ^ 2 - b ^ 2 * θ ^ 2 := by
  rw [quadNorm, map_add, map_mul, ha, hb, hθ]
  ring

/-- Galois fixed-field descent: `x ∈ Set.range (algebraMap E L)` if and only if `τ x = x`. -/
theorem mem_base_iff_fixed {E L : Type*} [Field E] [Field L] [Algebra E L] [IsGalois E L]
    [Finite (L ≃ₐ[E] L)] (hcard : Nat.card (L ≃ₐ[E] L) = 2) {τ : L ≃ₐ[E] L} (hτ : τ ≠ 1)
    (x : L) : x ∈ Set.range (algebraMap E L) ↔ τ x = x := by
  have hfd : FiniteDimensional E L := IsGalois.finiteDimensional_of_finite E L
  have htop : IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[E] L)) = ⊥ :=
    @IsGalois.fixedField_top E _ L _ _ _ hfd
  refine ⟨fun ⟨a, ha⟩ ↦ ha ▸ τ.commutes a, fun hx ↦ ?_⟩
  have hmem : x ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[E] L)) := fun σ ↦ by
    rcases aut_eq_one_or_eq hcard hτ σ.1 with h1 | h2
    · exact AlgEquiv.congr_fun h1 x
    · exact (AlgEquiv.congr_fun h2 x).trans hx
  rwa [htop, IntermediateField.mem_bot] at hmem

/-- Restriction of a nontrivial involution `τ : L ≃ₐ[E] L` to a nontrivial involution on `𝓞 L`. -/
theorem intRing_involution {E L : Type*} [Field E] [Field L] [NumberField L] [Algebra E L]
    {τ : L ≃ₐ[E] L} (hτ1 : τ ≠ 1) (hτ2 : τ * τ = 1) :
    NumberField.RingOfIntegers.mapAlgEquiv τ ≠ 1 ∧
      NumberField.RingOfIntegers.mapAlgEquiv τ * NumberField.RingOfIntegers.mapAlgEquiv τ = 1 := by
  refine ⟨fun heq ↦ hτ1 ?_, ?_⟩
  · ext x
    obtain ⟨y, z, _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) x
    simp only [map_div₀]
    exact congrArg₂ (· / ·) (congrArg (algebraMap (𝓞 L) L) (AlgEquiv.congr_fun heq y))
      (congrArg (algebraMap (𝓞 L) L) (AlgEquiv.congr_fun heq z))
  · ext y
    exact AlgEquiv.congr_fun hτ2 (y : L)

/-! ### Legendre Splitting Criteria and Chinese Remainder Bad-Prime Patching -/

/-- Prime quadratic residue sign, equal to `legendreSym p d` for prime `p` and `0` otherwise. -/
def primeSplitSign (p : ℕ) (d : ℤ) : ℤ := if hp : p.Prime then @legendreSym p ⟨hp⟩ d else 0

/-- Agreement of `primeSplitSign p d` with `legendreSym p d` at prime `p`. -/
theorem primeSplitSign_of_prime (p : ℕ) [Fact p.Prime] (d : ℤ) :
    primeSplitSign p d = legendreSym p d := by
  have hp : p.Prime := Fact.out
  simp [primeSplitSign, hp]

private theorem zmod_one_ne_zero_of_prime {p : ℕ} (hp : p.Prime) : (1 : ZMod p) ≠ 0 := by
  rw [← Nat.cast_one]
  exact (ZMod.natCast_eq_zero_iff 1 p).not.mpr hp.not_dvd_one

/-- At an odd prime `p` with `legendreSym p d = 1`, `X ^ 2 - d` has distinct linear factors. -/
theorem split_poly_of_legendre_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {d : ℤ}
    (hd0 : (d : ZMod p) ≠ 0) (hleg : legendreSym p d = 1) :
    ∃ r : ZMod p, r ≠ -r ∧ (X ^ 2 - C (d : ZMod p) : (ZMod p)[X]) = (X - C r) * (X + C r) := by
  obtain ⟨r, hr⟩ := (legendreSym.eq_one_iff p hd0).mp hleg
  have hr0 : r ≠ 0 := fun h0 ↦ hd0 (by rw [hr, h0, mul_zero])
  refine ⟨r, fun hneg ↦ ?_, by
    rw [hr, map_mul]
    ring⟩
  have htwo : (2 : ZMod p) * r = 0 := by simpa [two_mul] using eq_neg_iff_add_eq_zero.mp hneg
  have h2ne : (2 : ZMod p) ≠ 0 := fun h20 ↦ by
    have hp_prime : p.Prime := Fact.out
    rcases (Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h20) with h1 | h2
    · exact hp_prime.ne_one h1
    · exact hp2 h2
  exact hr0 ((mul_eq_zero.mp htwo).resolve_left h2ne)

/-- At a prime `p` with `legendreSym p d = -1`, `d` is nonsquare and root-free in `ZMod p`. -/
theorem inert_no_root_of_neg_one {p : ℕ} [Fact p.Prime] {d : ℤ} (hleg : legendreSym p d = -1) :
    ¬ IsSquare (d : ZMod p) ∧ ∀ x : ZMod p, x ^ 2 ≠ (d : ZMod p) := by
  have hnsq : ¬ IsSquare (d : ZMod p) := (legendreSym.eq_neg_one_iff p).mp hleg
  exact ⟨hnsq, fun x hx ↦ hnsq ⟨x, by rw [← hx, sq]⟩⟩

private theorem exists_zmod_crt_finset (S : Finset ℕ) (h0 : ∀ m ∈ S, m ≠ 0)
    (hcop : Set.Pairwise (S : Set ℕ) Nat.Coprime) (target : ℕ → ℕ) :
    ∃ d : ℤ, ∀ m ∈ S, (d : ZMod m) = (target m : ZMod m) := by
  let sol := Nat.chineseRemainderOfFinset target id S h0 hcop
  exact ⟨(sol.1 : ℤ), fun m hm ↦ by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff sol.1 (target m) m).mpr (sol.2 m hm)⟩

/-- Local-global quadratic discriminant patching (Chenevier-Harris Proposition 2.2): for any finite
set `S` of odd primes and odd `q ∉ S`, some non-square `d : ℤ` is `1` mod `S` and inert at `q`. -/
theorem exists_nonsquare_disc_patch (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (hqS : q ∉ S) :
    ∃ d : ℤ, ¬ IsSquare d ∧ legendreSym q d = -1 ∧ ∀ p ∈ S, (d : ZMod p) = 1 := by
  classical
  have hq_prime : q.Prime := Fact.out
  obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare (F := ZMod q)
    ((ZMod.ringChar_zmod_n q).trans_ne hq2)
  let T : Finset ℕ := insert q S
  have hT_p : ∀ m ∈ T, m.Prime := fun m hm ↦
    (Finset.mem_insert.mp hm).elim (fun h ↦ h ▸ hq_prime) (fun h ↦ (hprime m h).1)
  let target : ℕ → ℕ := fun m ↦ if m = q then u.val else 1
  obtain ⟨d, hd⟩ := exists_zmod_crt_finset T (fun m hm ↦ (hT_p m hm).ne_zero)
    (fun m₁ hm₁ m₂ hm₂ hne ↦ (Nat.coprime_primes (hT_p m₁ hm₁) (hT_p m₂ hm₂)).mpr hne) target
  have hdq : (d : ZMod q) = u := by
    simpa [target, ZMod.natCast_zmod_val] using hd q (Finset.mem_insert_self q S)
  refine ⟨d, fun ⟨r, hr⟩ ↦ hu ⟨(r : ZMod q), by rw [← hdq, hr, Int.cast_mul]⟩,
    (legendreSym.eq_neg_one_iff q).mpr (hdq ▸ hu), fun p hp ↦ ?_⟩
  have hp_ne_q : p ≠ q := fun hpq ↦ hqS (hpq ▸ hp)
  simpa [target, hp_ne_q] using hd p (Finset.mem_insert_of_mem hp)

/-- Ground check: `31` splits at `3` and `5`, is inert at `7`, and is nonsquare in `ℤ`. -/
theorem patch_three_five_seven :
    primeSplitSign 3 31 = 1 ∧ primeSplitSign 5 31 = 1 ∧ primeSplitSign 7 31 = -1 ∧
      ¬ IsSquare (31 : ℤ) := by
  refine ⟨by decide, by decide, by decide, fun ⟨r, hr⟩ ↦ ?_⟩
  have hno : ∀ x : ZMod 7, ((31 : ℤ) : ZMod 7) ≠ x * x := by decide
  exact hno (r : ZMod 7) (by rw [hr, Int.cast_mul])

/-! ### Regular Algebraic Infinitesimal Weights and Conjugate-Self-Dual Satake Matrices -/

/-- Order-reversing index involution `i ↦ n - 1 - i` on `Fin n`. -/
def revIdx (n : ℕ) (i : Fin n) : Fin n :=
  ⟨n - 1 - i.1, by
    have hi : i.1 < n := i.2
    omega⟩

/-- Coordinate formula `(revIdx n i).1 = n - 1 - i.1`. -/
@[scoped simp]
theorem revIdx_val (n : ℕ) (i : Fin n) : (revIdx n i).1 = n - 1 - i.1 := rfl

/-- `revIdx n` is an involution on `Fin n`. -/
@[scoped simp]
theorem revIdx_involutive (n : ℕ) (i : Fin n) : revIdx n (revIdx n i) = i := by
  ext
  have hi : i.1 < n := i.2
  simp only [revIdx_val]
  omega

/-- `revIdx n` strictly reverses the linear order on `Fin n`. -/
theorem revIdx_strictAnti (n : ℕ) : StrictAnti (revIdx n) := fun i j hij ↦ by
  have hj : j.1 < n := j.2
  have hij_val : i.1 < j.1 := hij
  change n - 1 - j.1 < n - 1 - i.1
  omega

/-- Conjugate-self-dual weight involution `w ↦ (i ↦ -w (n - 1 - i))` on `Fin n → ℤ`. -/
def dualWeight (n : ℕ) (w : Fin n → ℤ) (i : Fin n) : ℤ := -w (revIdx n i)

/-- Pointwise unfolding of `dualWeight`. -/
@[scoped simp]
theorem dualWeight_apply {n : ℕ} (w : Fin n → ℤ) (i : Fin n) :
    dualWeight n w i = -w (revIdx n i) := rfl

/-- Explicit coordinate formula for `dualWeight` when `1 ≤ n`. -/
theorem dualWeight_eq_sub {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℤ) (i : Fin n) :
    dualWeight n w i =
      -w ⟨n - 1 - i.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hn Nat.one_pos)⟩ := rfl

/-- `dualWeight n` is an involution on `Fin n → ℤ`. -/
@[scoped simp]
theorem dualWeight_involutive {n : ℕ} (w : Fin n → ℤ) : dualWeight n (dualWeight n w) = w :=
  funext fun _ ↦ by simp

/-- `dualWeight n` preserves both `StrictMono` and `StrictAnti`. -/
theorem dualWeight_strictMono {n : ℕ} (w : Fin n → ℤ) :
    (StrictMono w ↔ StrictMono (dualWeight n w)) ∧
      (StrictAnti w → StrictAnti (dualWeight n w)) := by
  have hm : ∀ {v : Fin n → ℤ}, StrictMono v → StrictMono (dualWeight n v) :=
    fun hv _ _ hij ↦ neg_lt_neg (hv (revIdx_strictAnti n hij))
  exact ⟨⟨hm, fun h ↦ by simpa using hm h⟩,
    fun ha _ _ hij ↦ neg_lt_neg (ha (revIdx_strictAnti n hij))⟩

/-- The sum of `dualWeight n w` is `-∑ i, w i`, so self-dual weights sum to `0`. -/
theorem dualWeight_sum_and_zero {n : ℕ} (w : Fin n → ℤ) :
    ∑ i : Fin n, dualWeight n w i = -∑ i : Fin n, w i ∧
      (dualWeight n w = w → ∑ i : Fin n, w i = 0) := by
  let e : Fin n ≃ Fin n := ⟨revIdx n, revIdx n, revIdx_involutive n, revIdx_involutive n⟩
  have hsum : ∑ i : Fin n, dualWeight n w i = -∑ i : Fin n, w i := by
    simp only [dualWeight_apply, Finset.sum_neg_distrib, neg_inj]
    exact Equiv.sum_comp e w
  refine ⟨hsum, fun hsd ↦ ?_⟩
  rw [hsd] at hsum
  omega

/-- Odd-rank parity: if `n = 2 * k + 1` and `dualWeight n w = w`, then `w ⟨k, _⟩ = 0`. -/
theorem midWeight_zero_of_odd {n k : ℕ} (hn : n = 2 * k + 1) {w : Fin n → ℤ}
    (hsd : dualWeight n w = w) : w ⟨k, by omega⟩ = 0 := by
  let mid : Fin n := ⟨k, by omega⟩
  have hrev : revIdx n mid = mid := Fin.ext (by
    change n - 1 - k = k
    omega)
  have heval : -w mid = w mid := by simpa [dualWeight_apply, hrev] using congrFun hsd mid
  generalize w mid = z at heval ⊢
  omega

/-- Antidiagonal permutation matrix `J_n` on `Fin n` with entries `1` on `j = revIdx n i`. -/
def antiDiagMat (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if j = revIdx n i then 1 else 0

/-- Entrywise formula for `antiDiagMat n`. -/
@[scoped simp]
theorem antiDiagMat_apply (n : ℕ) (i j : Fin n) :
    antiDiagMat n i j = if j = revIdx n i then 1 else 0 := rfl

/-- `antiDiagMat n` squares to the identity matrix. -/
@[scoped simp]
theorem antiDiagMat_mul_self (n : ℕ) : antiDiagMat n * antiDiagMat n = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (revIdx n i)]
  · simp only [antiDiagMat_apply, ↓reduceIte, one_mul, revIdx_involutive]
    by_cases h : j = i
    · simp [h]
    · simp [h, Ne.symm h]
  · exact fun _ _ hk ↦ by simp [antiDiagMat_apply, hk]
  · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim

/-- `antiDiagMat n` is Hermitian (`(antiDiagMat n)ᴴ = antiDiagMat n`). -/
@[scoped simp]
theorem antiDiagMat_conjTranspose (n : ℕ) : (antiDiagMat n)ᴴ = antiDiagMat n := by
  ext i j
  rw [conjTranspose_apply, antiDiagMat_apply, antiDiagMat_apply]
  by_cases h : j = revIdx n i
  · have h' : i = revIdx n j := by rw [h, revIdx_involutive]
    rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h').elim),
      ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim), star_one]
  · have h' : i ≠ revIdx n j := fun hi ↦ h (by rw [hi, revIdx_involutive])
    rw [ite_eq_right_iff.mpr (fun hp ↦ (h' hp).elim),
      ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim), star_zero]

private theorem nonsing_inv_eq_of_mul_eq_one {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hprod : A * B = 1) : A⁻¹ = B := by
  have hu : IsUnit A.det := isUnit_iff_exists_inv.mpr ⟨B.det, by
    rw [← Matrix.det_mul, hprod, Matrix.det_one]⟩
  rw [← Matrix.mul_one A⁻¹, ← hprod, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul A hu, Matrix.one_mul]

/-- The determinant of `antiDiagMat n` is a unit, and `(antiDiagMat n)⁻¹ = antiDiagMat n`. -/
theorem isUnit_det_antiDiagMat (n : ℕ) :
    IsUnit (antiDiagMat n).det ∧ (antiDiagMat n)⁻¹ = antiDiagMat n := by
  refine ⟨isUnit_iff_exists_inv.mpr ⟨(antiDiagMat n).det, ?_⟩,
    nonsing_inv_eq_of_mul_eq_one (antiDiagMat_mul_self n)⟩
  rw [← Matrix.det_mul, antiDiagMat_mul_self, Matrix.det_one]

/-- Conjugate-dual Satake matrix `J_n * (Sᴴ)⁻¹ * J_n` attached to `S : Matrix (Fin n) (Fin n) ℂ`. -/
noncomputable def conjDualSatake {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ := antiDiagMat n * (Sᴴ)⁻¹ * antiDiagMat n

/-- Determinant formula `(conjDualSatake S).det = (star S.det)⁻¹` and invertibility preservation. -/
theorem det_conjDualSatake {n : ℕ} {S : Matrix (Fin n) (Fin n) ℂ} (hS : IsUnit S.det) :
    (conjDualSatake S).det = (star S.det)⁻¹ ∧ IsUnit (conjDualSatake S).det := by
  have hJ : (antiDiagMat n).det * (antiDiagMat n).det = 1 := by
    rw [← Matrix.det_mul, antiDiagMat_mul_self, Matrix.det_one]
  have hd : (conjDualSatake S).det = (star S.det)⁻¹ := by
    have hmul : (conjDualSatake S).det =
        ((antiDiagMat n).det * (antiDiagMat n).det) * ((Sᴴ)⁻¹).det := by
      simp only [conjDualSatake, Matrix.det_mul]
      ring
    rw [hmul, hJ, one_mul, Matrix.det_nonsing_inv, Matrix.det_conjTranspose, Ring.inverse_eq_inv']
  exact ⟨hd, hd ▸ Ne.isUnit (inv_ne_zero (star_ne_zero.mpr hS.ne_zero))⟩

/-- Covariant multiplicativity of `conjDualSatake` on invertible matrices. -/
theorem conjDualSatake_mul {n : ℕ} {S₁ S₂ : Matrix (Fin n) (Fin n) ℂ} (hS₁ : IsUnit S₁.det)
    (hS₂ : IsUnit S₂.det) : conjDualSatake (S₁ * S₂) = conjDualSatake S₁ * conjDualSatake S₂ := by
  have h₁ : IsUnit S₁ᴴ.det := Matrix.det_conjTranspose S₁ ▸ Ne.isUnit (star_ne_zero.mpr hS₁.ne_zero)
  have h₂ : IsUnit S₂ᴴ.det := Matrix.det_conjTranspose S₂ ▸ Ne.isUnit (star_ne_zero.mpr hS₂.ne_zero)
  have hinv : ((S₁ * S₂)ᴴ)⁻¹ = (S₁ᴴ)⁻¹ * (S₂ᴴ)⁻¹ := by
    rw [Matrix.conjTranspose_mul]
    refine nonsing_inv_eq_of_mul_eq_one ?_
    rw [show (S₂ᴴ * S₁ᴴ) * ((S₁ᴴ)⁻¹ * (S₂ᴴ)⁻¹) = S₂ᴴ * ((S₁ᴴ * (S₁ᴴ)⁻¹) * (S₂ᴴ)⁻¹) by
      simp only [Matrix.mul_assoc], Matrix.mul_nonsing_inv _ h₁, Matrix.one_mul,
      Matrix.mul_nonsing_inv _ h₂]
  rw [conjDualSatake, conjDualSatake, conjDualSatake, hinv]
  calc
    antiDiagMat n * ((S₁ᴴ)⁻¹ * (S₂ᴴ)⁻¹) * antiDiagMat n
      = antiDiagMat n * ((S₁ᴴ)⁻¹ * ((antiDiagMat n * antiDiagMat n) * ((S₂ᴴ)⁻¹ * antiDiagMat n))) :=
        by simp [antiDiagMat_mul_self, Matrix.mul_assoc]
    _ = (antiDiagMat n * (S₁ᴴ)⁻¹ * antiDiagMat n) * (antiDiagMat n * (S₂ᴴ)⁻¹ * antiDiagMat n) := by
        simp only [Matrix.mul_assoc]

/-- Power compatibility `conjDualSatake (S ^ k) = (conjDualSatake S) ^ k` for invertible `S`. -/
theorem conjDualSatake_pow {n : ℕ} {S : Matrix (Fin n) (Fin n) ℂ} (hS : IsUnit S.det) (k : ℕ) :
    conjDualSatake (S ^ k) = conjDualSatake S ^ k := by
  induction k with
  | zero => simp [conjDualSatake, antiDiagMat_mul_self]
  | succ m ih => rw [pow_succ, conjDualSatake_mul (Matrix.det_pow S m ▸ hS.pow m) hS, ih, pow_succ]

/-- `conjDualSatake` is an involution on invertible matrices. -/
theorem conjDualSatake_involutive {n : ℕ} {S : Matrix (Fin n) (Fin n) ℂ} (hS : IsUnit S.det) :
    conjDualSatake (conjDualSatake S) = S := by
  have hSH : IsUnit Sᴴ.det := Matrix.det_conjTranspose S ▸ Ne.isUnit (star_ne_zero.mpr hS.ne_zero)
  have h_inv_H : ((Sᴴ)⁻¹)ᴴ = S⁻¹ := by
    have hmul_H : ((Sᴴ)⁻¹)ᴴ * S = 1 := by
      simpa [conjTranspose_mul, conjTranspose_conjTranspose] using
        congrArg conjTranspose (Matrix.mul_nonsing_inv _ hSH)
    rw [← Matrix.one_mul S⁻¹, ← hmul_H, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hS,
      Matrix.mul_one]
  have hinner : (conjDualSatake S)ᴴ = antiDiagMat n * S⁻¹ * antiDiagMat n := by
    simp [conjDualSatake, conjTranspose_mul, antiDiagMat_conjTranspose, h_inv_H, Matrix.mul_assoc]
  have hJinv : (antiDiagMat n * S⁻¹ * antiDiagMat n)⁻¹ = antiDiagMat n * S * antiDiagMat n := by
    refine nonsing_inv_eq_of_mul_eq_one ?_
    rw [show (antiDiagMat n * S⁻¹ * antiDiagMat n) * (antiDiagMat n * S * antiDiagMat n) =
        antiDiagMat n * (S⁻¹ * ((antiDiagMat n * antiDiagMat n) * (S * antiDiagMat n))) by
      simp only [Matrix.mul_assoc], antiDiagMat_mul_self, Matrix.one_mul, ← Matrix.mul_assoc S⁻¹,
      Matrix.nonsing_inv_mul _ hS, Matrix.one_mul, antiDiagMat_mul_self]
  rw [conjDualSatake, hinner, hJinv, show antiDiagMat n * (antiDiagMat n * S * antiDiagMat n) *
      antiDiagMat n = (antiDiagMat n * antiDiagMat n) * S * (antiDiagMat n * antiDiagMat n) by
    simp only [Matrix.mul_assoc], antiDiagMat_mul_self, Matrix.one_mul, Matrix.mul_one]

/-- On an invertible `diagonal d`, `conjDualSatake` reverses entries and conjugate-inverts. -/
theorem conjDualSatake_diagonal {n : ℕ} {d : Fin n → ℂ} (hd : ∀ i, d i ≠ 0) :
    conjDualSatake (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ (star (d (revIdx n i)))⁻¹) := by
  have hd_star : (Matrix.diagonal d)ᴴ = Matrix.diagonal (fun i ↦ star (d i)) :=
    Matrix.ext fun i j ↦ by
      by_cases hij : i = j
      · simp [hij]
      · simp [hij, Ne.symm hij]
  have hd_inv : (Matrix.diagonal (fun i ↦ star (d i)))⁻¹ =
      Matrix.diagonal (fun i ↦ (star (d i))⁻¹) :=
    nonsing_inv_eq_of_mul_eq_one (by
      rw [Matrix.diagonal_mul_diagonal]
      refine Matrix.ext fun i j ↦ ?_
      by_cases hij : i = j
      · exact hij ▸ by simpa using mul_inv_cancel₀ (star_ne_zero.mpr (hd i))
      · simp [hij])
  rw [conjDualSatake, hd_star, hd_inv]
  ext i j
  have hleft : (antiDiagMat n * Matrix.diagonal (fun k ↦ (star (d k))⁻¹)) i =
      fun k ↦ if k = revIdx n i then (star (d k))⁻¹ else 0 := funext fun k ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simp [antiDiagMat_apply]
    · exact fun b _ hb ↦ by rw [Matrix.diagonal_apply_ne _ hb, mul_zero]
    · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim
  rw [Matrix.mul_apply]
  simp_rw [congrFun hleft, antiDiagMat_apply]
  rw [Finset.sum_eq_single (revIdx n i)]
  · simp only [↓reduceIte]
    by_cases hij : i = j
    · simp [hij]
    · have hne : j ≠ revIdx n (revIdx n i) := by simpa using Ne.symm hij
      rw [ite_eq_right_iff.mpr (fun hp ↦ (hne hp).elim), mul_zero, Matrix.diagonal_apply_ne _ hij]
  · exact fun b _ hb ↦ by rw [ite_eq_right_iff.mpr (fun hp ↦ (hb hp).elim), zero_mul]
  · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim

/-- Conjugate-reciprocal characteristic polynomial formula for `conjDualSatake S`. -/
theorem charpoly_conjDualSatake {n : ℕ} {S : Matrix (Fin n) (Fin n) ℂ} (hS : IsUnit S.det) :
    (conjDualSatake S).charpoly =
      (-1) ^ n * C (star S.det)⁻¹ * S.charpolyRev.map (starRingEnd ℂ) := by
  have hconj : (conjDualSatake S).charpoly = ((Sᴴ)⁻¹).charpoly := by
    calc
      (conjDualSatake S).charpoly = (antiDiagMat n * (antiDiagMat n * (Sᴴ)⁻¹)).charpoly :=
        Matrix.charpoly_mul_comm _ _
      _ = ((Sᴴ)⁻¹).charpoly := by rw [← Matrix.mul_assoc, antiDiagMat_mul_self, Matrix.one_mul]
  have hSH_unit : IsUnit Sᴴ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_conjTranspose]
    exact Ne.isUnit (star_ne_zero.mpr hS.ne_zero)
  have hSH_rev : Sᴴ.charpolyRev = S.charpolyRev.map (starRingEnd ℂ) := by
    rw [show Sᴴ = (S.map (starRingEnd ℂ))ᵀ from Matrix.ext fun _ _ ↦ by simp,
      Matrix.charpolyRev_transpose, Matrix.charpolyRev_map]
  rw [hconj, Matrix.charpoly_inv Sᴴ hSH_unit, Fintype.card_fin, Matrix.det_conjTranspose,
    Ring.inverse_eq_inv', hSH_rev]

/-- Coefficient-level conjugate-reciprocal symmetry of `(conjDualSatake S).charpoly` for `k ≤ n`. -/
theorem coeff_charpoly_conjDual {n : ℕ} {S : Matrix (Fin n) (Fin n) ℂ} (hS : IsUnit S.det)
    {k : ℕ} (hk : k ≤ n) :
    (conjDualSatake S).charpoly.coeff k =
      (-1) ^ n * (star S.det)⁻¹ * star (S.charpoly.coeff (n - k)) := by
  rw [charpoly_conjDualSatake hS]
  have hc : ((-1 : ℂ[X]) ^ n * C (star S.det)⁻¹) = C ((-1 : ℂ) ^ n * (star S.det)⁻¹) := by
    simp [map_mul, map_pow, map_neg, map_one]
  rw [hc, coeff_C_mul, coeff_map, starRingEnd_apply, Matrix.charpolyRev_eq_reflect,
    Fintype.card_fin, Polynomial.coeff_reflect, Polynomial.revAt_le hk]

/-- Second elementary symmetric invariant `e_2(S)` of `S`, summing `2 × 2` principal minors. -/
def elemSymTwo {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
    (S p.1 p.1 * S p.2 p.2 - S p.1 p.2 * S p.2 p.1)

/-- Newton-Girard trace-square identity: `trace (S ^ 2) = (trace S) ^ 2 - 2 * elemSymTwo S`. -/
theorem trace_sq_satake {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ) :
    (S ^ 2).trace = S.trace ^ 2 - 2 * elemSymTwo S := by
  let U : Finset (Fin n × Fin n) := Finset.univ
  let ltSet := U.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  let eqSet := U.filter (fun p : Fin n × Fin n ↦ p.1 = p.2)
  let gtSet := U.filter (fun p : Fin n × Fin n ↦ p.2 < p.1)
  have hpart : ∀ f : Fin n × Fin n → ℂ,
      ∑ p ∈ U, f p = ∑ p ∈ ltSet, f p + (∑ p ∈ eqSet, f p + ∑ p ∈ gtSet, f p) := fun f ↦ by
    have hdisj1 : Disjoint ltSet (eqSet ∪ gtSet) := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
      simp only [ltSet, eqSet, gtSet, Finset.mem_union, Finset.mem_filter] at hp1 hp2
      exact hp2.elim (fun h2 ↦ (ne_of_lt hp1.2) h2.2) (fun h2 ↦ lt_asymm hp1.2 h2.2)
    have hdisj2 : Disjoint eqSet gtSet := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
      simp only [eqSet, gtSet, Finset.mem_filter] at hp1 hp2
      exact (ne_of_lt hp2.2) hp1.2.symm
    have hunion : U = ltSet ∪ (eqSet ∪ gtSet) := Finset.ext fun p ↦ by
      simp only [U, ltSet, eqSet, gtSet, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
        true_and]
      exact ⟨fun _ ↦ lt_trichotomy p.1 p.2, fun _ ↦ trivial⟩
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2]
  have hswap : ∀ g : Fin n × Fin n → ℂ, ∑ p ∈ gtSet, g p = ∑ p ∈ ltSet, g (p.2, p.1) := fun g ↦
    Finset.sum_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ by simpa [gtSet, ltSet, U] using hp)
      (fun _ _ _ _ heq ↦ Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
      (fun q hq ↦ ⟨(q.2, q.1), by simpa [gtSet, ltSet, U] using hq, rfl⟩) (fun _ _ ↦ rfl)
  have htr_sq : S.trace ^ 2 = ∑ p ∈ U, S p.1 p.1 * S p.2 p.2 := by
    rw [sq, Matrix.trace, Finset.sum_mul]
    simp_rw [Matrix.diag_apply, Finset.mul_sum]
    exact (Finset.sum_product' _ _ _).symm
  have hsq_tr : (S ^ 2).trace = ∑ p ∈ U, S p.1 p.2 * S p.2 p.1 := by
    rw [sq, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    exact (Finset.sum_product' _ _ _).symm
  have heq_diag : ∑ p ∈ eqSet, S p.1 p.2 * S p.2 p.1 = ∑ p ∈ eqSet, S p.1 p.1 * S p.2 p.2 :=
    Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  rw [htr_sq, hsq_tr, hpart (fun p ↦ S p.1 p.1 * S p.2 p.2),
    hpart (fun p ↦ S p.1 p.2 * S p.2 p.1), hswap (fun p ↦ S p.1 p.1 * S p.2 p.2),
    hswap (fun p ↦ S p.1 p.2 * S p.2 p.1), heq_diag, elemSymTwo,
    Finset.sum_congr rfl (fun (p : Fin n × Fin n) _ ↦ mul_comm (S p.2 p.2) (S p.1 p.1)),
    Finset.sum_congr rfl (fun (p : Fin n × Fin n) _ ↦ mul_comm (S p.2 p.1) (S p.1 p.2)),
    Finset.sum_sub_distrib]
  ring

/-- Local quadratic base-change Satake matrix `S ^ 2` at an inert prime. -/
def inertSatake {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := S ^ 2

/-- Local quadratic base-change Satake pair `(S, conjDualSatake S)` at a split place. -/
noncomputable def splitSatake {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ := (S, conjDualSatake S)

/-- Inert quadratic base-change doubling preserves `IsUnit det`, `conjDualSatake`, and trace. -/
theorem inertSatake_preserves {n : ℕ} {S : Matrix (Fin n) (Fin n) ℂ} (hS : IsUnit S.det) :
    IsUnit (inertSatake S).det ∧ conjDualSatake (inertSatake S) = inertSatake (conjDualSatake S) ∧
      (inertSatake S).trace = S.trace ^ 2 - 2 * elemSymTwo S :=
  ⟨Matrix.det_pow S 2 ▸ hS.pow 2, conjDualSatake_pow hS 2, trace_sq_satake S⟩

/-- Split quadratic base-change Satake pairing preserves invertibility and mutual duality. -/
theorem splitSatake_preserves {n : ℕ} {S : Matrix (Fin n) (Fin n) ℂ} (hS : IsUnit S.det) :
    IsUnit (splitSatake S).1.det ∧ IsUnit (splitSatake S).2.det ∧
      (splitSatake S).2 = conjDualSatake (splitSatake S).1 ∧
      (splitSatake S).1 = conjDualSatake (splitSatake S).2 :=
  ⟨hS, (det_conjDualSatake hS).2, rfl, (conjDualSatake_involutive hS).symm⟩

/-! ### Index-Two Clifford Base-Change Criterion and Concrete Automorphic Packets -/

/-- Irreducibility of an `n`-dimensional complex group representation `ρ` on `Fin n → ℂ`. -/
def IsGroupIrred {G : Type*} [Group G] {n : ℕ} (ρ : G →* ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))) : Prop :=
  ∀ W : Submodule ℂ (Fin n → ℂ), (∀ g : G, W.map (ρ g).toLinearMap ≤ W) → W = ⊥ ∨ W = ⊤

/-- Irreducibility of the restricted representation `ρ|_{ker ω}` on the index-two kernel of `ω`. -/
def IsKerIrred {G : Type*} [Group G] {n : ℕ} (ω : G →* ℂˣ)
    (ρ : G →* ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))) : Prop :=
  ∀ W : Submodule ℂ (Fin n → ℂ),
    (∀ h : G, ((ω h : ℂˣ) : ℂ) = 1 → W.map (ρ h).toLinearMap ≤ W) → W = ⊥ ∨ W = ⊤

/-- Quadratic twist-equivalence `ρ ≃ ρ ⊗ ω` via a `ℂ`-linear automorphism `P` of `Fin n → ℂ`. -/
def IsTwistEquiv {G : Type*} [Group G] {n : ℕ} (ω : G →* ℂˣ)
    (ρ : G →* ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))) : Prop :=
  ∃ P : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ), ∀ g : G,
    P.toLinearMap ∘ₗ (ρ g).toLinearMap = ((ω g : ℂˣ) : ℂ) • ((ρ g).toLinearMap ∘ₗ P.toLinearMap)

/-- Schur obstruction: if `1 ≤ n`, `ω` takes `-1`, and `IsTwistEquiv ω ρ`, `ρ|_{ker ω}` splits. -/
theorem not_kerIrred_of_twistEquiv {G : Type*} [Group G] {n : ℕ} (hn : 1 ≤ n) {ω : G →* ℂˣ}
    (hτ : ∃ τ : G, ((ω τ : ℂˣ) : ℂ) = -1) {ρ : G →* ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))}
    (htw : IsTwistEquiv ω ρ) : ¬ IsKerIrred ω ρ := by
  intro hker
  obtain ⟨τ, hωτ⟩ := hτ
  obtain ⟨P, hP⟩ := htw
  let i0 : Fin n := ⟨0, hn⟩
  have hnt : Nontrivial (Fin n → ℂ) := ⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ zero_ne_one (congrFun h i0)⟩
  obtain ⟨μ, hμ⟩ := @Module.End.exists_eigenvalue ℂ (Fin n → ℂ) _ _ _ _ _ hnt P.toLinearMap
  let Eμ : Submodule ℂ (Fin n → ℂ) := Module.End.eigenspace P.toLinearMap μ
  have hE_inv : ∀ h : G, ((ω h : ℂˣ) : ℂ) = 1 → Eμ.map (ρ h).toLinearMap ≤ Eμ := by
    rintro h hωh _ ⟨x, hx, rfl⟩
    change x ∈ Module.End.eigenspace P.toLinearMap μ at hx
    change (ρ h).toLinearMap x ∈ Module.End.eigenspace P.toLinearMap μ
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    have hcomm := LinearMap.congr_fun (hP h) x
    simp only [LinearMap.comp_apply, hωh, one_smul] at hcomm
    rw [hcomm, hx, map_smul]
  rcases hker Eμ hE_inv with hbot | htop
  · exact hμ hbot
  · have hP_sc : ∀ v : Fin n → ℂ, P v = μ • v := fun v ↦ by
      have hv : v ∈ Eμ := htop.symm ▸ Submodule.mem_top
      exact Module.End.mem_eigenspace_iff.mp hv
    let e0 : Fin n → ℂ := fun j ↦ if j = i0 then 1 else 0
    have he0_ne : e0 ≠ 0 := fun hz ↦ by simpa [e0] using congrFun hz i0
    have hμ_ne : μ ≠ 0 := fun hμ0 ↦
      he0_ne (P.injective (by rw [hP_sc e0, hμ0, zero_smul, map_zero]))
    have hτ_rel := LinearMap.congr_fun (hP τ) e0
    simp only [LinearMap.comp_apply, hωτ] at hτ_rel
    change P (ρ τ e0) = (-1 : ℂ) • (ρ τ) (P e0) at hτ_rel
    rw [hP_sc (ρ τ e0), hP_sc e0, map_smul, neg_one_smul] at hτ_rel
    have h2μ : (2 * μ) • (ρ τ e0) = 0 := by
      rw [two_mul, add_smul]
      conv_lhs =>
        arg 1
        rw [hτ_rel]
      exact neg_add_cancel _
    exact he0_ne ((ρ τ).injective (((smul_eq_zero.mp h2μ).resolve_left
      (mul_ne_zero two_ne_zero hμ_ne)).trans (map_zero (ρ τ)).symm))

/-- Clifford index-two base-change irreducibility when `¬ IsTwistEquiv ω ρ`. -/
theorem kerIrred_of_not_twistEquiv {G : Type*} [Group G] {n : ℕ} {ω : G →* ℂˣ}
    (hsign : ∀ g : G, ((ω g : ℂˣ) : ℂ) = 1 ∨ ((ω g : ℂˣ) : ℂ) = -1)
    (hτ : ∃ τ : G, ((ω τ : ℂˣ) : ℂ) = -1) {ρ : G →* ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))}
    (hirr : IsGroupIrred ρ) (hnot : ¬ IsTwistEquiv ω ρ) : IsKerIrred ω ρ := by
  intro W₀ hW₀
  by_contra hproper
  push Not at hproper
  obtain ⟨hW₀_bot, hW₀_top⟩ := hproper
  obtain ⟨τ, hωτ⟩ := hτ
  let W₁ : Submodule ℂ (Fin n → ℂ) := W₀.map (ρ τ).toLinearMap
  have hact_mul : ∀ g₁ g₂ : G, ∀ u : Fin n → ℂ,
      (ρ (g₁ * g₂)).toLinearMap u = (ρ g₁).toLinearMap ((ρ g₂).toLinearMap u) := fun g₁ g₂ _ ↦ by
    rw [ρ.map_mul]
    rfl
  have hτ2_ker : ((ω (τ * τ) : ℂˣ) : ℂ) = 1 := by norm_num [map_mul, Units.val_mul, hωτ]
  have hW₁_ker : ∀ h : G, ((ω h : ℂˣ) : ℂ) = 1 → W₁.map (ρ h).toLinearMap ≤ W₁ := by
    rintro h hωh _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hconj_ker : ((ω (τ⁻¹ * h * τ) : ℂˣ) : ℂ) = 1 := by
      norm_num [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, hωτ, hωh]
    refine ⟨(ρ (τ⁻¹ * h * τ)).toLinearMap y,
      hW₀ (τ⁻¹ * h * τ) hconj_ker (Submodule.mem_map_of_mem hy), ?_⟩
    rw [← hact_mul τ (τ⁻¹ * h * τ) y, show τ * (τ⁻¹ * h * τ) = h * τ by group, hact_mul h τ y]
  have hW₁_τ : W₁.map (ρ τ).toLinearMap ≤ W₀ := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [← hact_mul τ τ y]
    exact hW₀ (τ * τ) hτ2_ker (Submodule.mem_map_of_mem hy)
  have hcoset : ∀ g : G, ((ω g : ℂˣ) : ℂ) = -1 → ∃ h : G, ((ω h : ℂˣ) : ℂ) = 1 ∧ g = τ * h :=
    fun g hωg ↦ ⟨τ⁻¹ * g,
      by norm_num [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, hωτ, hωg], by group⟩
  have hsup_ker : ∀ h : G, ((ω h : ℂˣ) : ℂ) = 1 → (W₀ ⊔ W₁).map (ρ h).toLinearMap ≤ W₀ ⊔ W₁ :=
    fun h hh1 ↦ by
      rw [Submodule.map_sup]
      exact sup_le ((hW₀ h hh1).trans le_sup_left) ((hW₁_ker h hh1).trans le_sup_right)
  have hsup_G : ∀ g : G, (W₀ ⊔ W₁).map (ρ g).toLinearMap ≤ W₀ ⊔ W₁ := fun g ↦ by
    rcases hsign g with hg1 | hg_neg
    · exact hsup_ker g hg1
    · obtain ⟨h, hh1, rfl⟩ := hcoset g hg_neg
      rintro _ ⟨v, hv, rfl⟩
      rw [hact_mul τ h v]
      rcases Submodule.mem_sup.mp (hsup_ker h hh1 (Submodule.mem_map_of_mem hv)) with
        ⟨u₀, hu₀, u₁, hu₁, huv⟩
      rw [← huv, map_add]
      exact add_mem (Submodule.mem_sup_right (Submodule.mem_map_of_mem hu₀))
        (Submodule.mem_sup_left (hW₁_τ (Submodule.mem_map_of_mem hu₁)))
  have hinf_G : ∀ g : G, (W₀ ⊓ W₁).map (ρ g).toLinearMap ≤ W₀ ⊓ W₁ := fun g ↦ by
    rcases hsign g with hg1 | hg_neg
    · rintro _ ⟨v, ⟨hv₀, hv₁⟩, rfl⟩
      exact ⟨hW₀ g hg1 (Submodule.mem_map_of_mem hv₀), hW₁_ker g hg1 (Submodule.mem_map_of_mem hv₁)⟩
    · obtain ⟨h, hh1, rfl⟩ := hcoset g hg_neg
      rintro _ ⟨v, ⟨hv₀, hv₁⟩, rfl⟩
      rw [hact_mul τ h v]
      exact ⟨hW₁_τ (Submodule.mem_map_of_mem (hW₁_ker h hh1 (Submodule.mem_map_of_mem hv₁))),
        Submodule.mem_map_of_mem (hW₀ h hh1 (Submodule.mem_map_of_mem hv₀))⟩
  have hcompl : IsCompl W₀ W₁ :=
    ⟨disjoint_iff.mpr ((hirr (W₀ ⊓ W₁) hinf_G).resolve_right
      (fun ht ↦ hW₀_top (top_le_iff.mp (ht.symm.le.trans inf_le_left)))),
     codisjoint_iff.mpr ((hirr (W₀ ⊔ W₁) hsup_G).resolve_left
      (fun hb ↦ hW₀_bot (le_bot_iff.mp (le_sup_left.trans hb.le))))⟩
  let pr₀ := W₀.projection W₁ hcompl
  let pr₁ := W₁.projection W₀ hcompl.symm
  let P_lin : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := pr₀ - pr₁
  have hP_eval : ∀ u₀ ∈ W₀, ∀ u₁ ∈ W₁, P_lin (u₀ + u₁) = u₀ - u₁ := fun u₀ hu₀ u₁ hu₁ ↦ by
    rw [map_add]
    change (pr₀ u₀ - pr₁ u₀) + (pr₀ u₁ - pr₁ u₁) = u₀ - u₁
    rw [(Submodule.projection_eq_self_iff hcompl u₀).mpr hu₀,
      (Submodule.projection_apply_eq_zero_iff hcompl.symm).mpr hu₀,
      (Submodule.projection_apply_eq_zero_iff hcompl).mpr hu₁,
      (Submodule.projection_eq_self_iff hcompl.symm u₁).mpr hu₁, sub_zero, zero_sub, sub_eq_add_neg]
  have hdec : ∀ u : Fin n → ℂ, u = pr₀ u + pr₁ u ∧ pr₀ u ∈ W₀ ∧ pr₁ u ∈ W₁ := fun u ↦
    ⟨(Submodule.projection_add_projection_eq_self hcompl u).symm,
      Submodule.projection_apply_mem hcompl u, Submodule.projection_apply_mem hcompl.symm u⟩
  have hP_inv : P_lin ∘ₗ P_lin = LinearMap.id := LinearMap.ext fun v ↦ by
    obtain ⟨hv, hm₀, hm₁⟩ := hdec v
    change P_lin (P_lin v) = v
    rw [hv, hP_eval _ hm₀ _ hm₁, sub_eq_add_neg, hP_eval _ hm₀ _ (neg_mem hm₁), sub_neg_eq_add]
  have hker_comm : ∀ h : G, ((ω h : ℂˣ) : ℂ) = 1 →
      ∀ u : Fin n → ℂ, P_lin ((ρ h).toLinearMap u) = (ρ h).toLinearMap (P_lin u) := fun h hh1 u ↦ by
    obtain ⟨hu, hu₀, hu₁⟩ := hdec u
    conv_lhs => rw [hu, map_add, hP_eval _ (hW₀ h hh1 (Submodule.mem_map_of_mem hu₀)) _
      (hW₁_ker h hh1 (Submodule.mem_map_of_mem hu₁))]
    conv_rhs => rw [hu, hP_eval _ hu₀ _ hu₁, map_sub]
  have hτ_anti : ∀ u : Fin n → ℂ,
      P_lin ((ρ τ).toLinearMap u) = -((ρ τ).toLinearMap (P_lin u)) := fun u ↦ by
    obtain ⟨hu, hu₀, hu₁⟩ := hdec u
    conv_lhs => rw [hu, map_add, add_comm,
      hP_eval _ (hW₁_τ (Submodule.mem_map_of_mem hu₁)) _ (Submodule.mem_map_of_mem hu₀)]
    conv_rhs => rw [hu, hP_eval _ hu₀ _ hu₁, map_sub, neg_sub]
  refine hnot ⟨LinearEquiv.ofLinearMap P_lin P_lin hP_inv hP_inv, fun g ↦ LinearMap.ext fun v ↦ ?_⟩
  change P_lin ((ρ g).toLinearMap v) = ((ω g : ℂˣ) : ℂ) • (ρ g).toLinearMap (P_lin v)
  rcases hsign g with hg1 | hg_neg
  · rw [hker_comm g hg1 v, hg1, one_smul]
  · obtain ⟨h, hh1, rfl⟩ := hcoset g hg_neg
    rw [hact_mul τ h v, hτ_anti, hker_comm h hh1 v, ← hact_mul τ h (P_lin v), hg_neg, neg_one_smul]

/-- Complete Clifford-Arthur-Clozel quadratic base-change irreducibility equivalence over `ℂ`. -/
theorem kerIrred_iff_not_twistEquiv {G : Type*} [Group G] {n : ℕ} (hn : 1 ≤ n) {ω : G →* ℂˣ}
    (hsign : ∀ g : G, ((ω g : ℂˣ) : ℂ) = 1 ∨ ((ω g : ℂˣ) : ℂ) = -1)
    (hτ : ∃ τ : G, ((ω τ : ℂˣ) : ℂ) = -1) {ρ : G →* ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))}
    (hirr : IsGroupIrred ρ) : IsKerIrred ω ρ ↔ ¬ IsTwistEquiv ω ρ :=
  ⟨fun hker htw ↦ not_kerIrred_of_twistEquiv hn hτ htw hker,
    kerIrred_of_not_twistEquiv hsign hτ hirr⟩

/-- Concrete automorphic Hecke-Satake packet of rank `n`, bundling primary and conjugate-place
Satake families, a Hecke-monodromy endomorphism, weights, ramified primes, and a modulus. -/
structure HeckePacket (n : ℕ) where
  /-- Primary unramified Satake matrix at each prime index `p : ℕ`. -/
  satake : ℕ → Matrix (Fin n) (Fin n) ℂ
  /-- Conjugate-place Satake matrix at each prime index `p : ℕ`. -/
  conjSatake : ℕ → Matrix (Fin n) (Fin n) ℂ
  /-- Auxiliary Hecke-monodromy linear endomorphism on `Fin n → ℂ`. -/
  monodromy : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)
  /-- Infinitesimal Hodge-Tate cocharacter weight vector `Fin n → ℤ`. -/
  weight : Fin n → ℤ
  /-- Finite set of ramified prime places. -/
  badPlaces : Finset ℕ
  /-- Global splitting conductor modulus. -/
  modulus : ℕ

/-- Extensionality for `HeckePacket`. -/
@[scoped ext]
theorem HeckePacket.ext {n : ℕ} {P₁ P₂ : HeckePacket n} (hs : P₁.satake = P₂.satake)
    (hc : P₁.conjSatake = P₂.conjSatake) (hm : P₁.monodromy = P₂.monodromy)
    (hw : P₁.weight = P₂.weight) (hb : P₁.badPlaces = P₂.badPlaces)
    (hmod : P₁.modulus = P₂.modulus) : P₁ = P₂ := by
  cases P₁
  cases P₂
  congr

/-- Canonical inhabited instance on `HeckePacket n`. -/
noncomputable scoped instance instInhabitedPacket {n : ℕ} : Inhabited (HeckePacket n) :=
  ⟨⟨fun p ↦ (p : ℂ) • antiDiagMat n, fun p ↦ (p : ℂ) • antiDiagMat n,
    (antiDiagMat n).mulVecLin, fun i ↦ 2 * (i.1 : ℤ) - (n : ℤ), {2}, 4⟩⟩

/-- Quadratic character twist `P ⊗ ω_d` of a `HeckePacket` by `primeSplitSign · d`. -/
def quadTwist {n : ℕ} (d : ℤ) (P : HeckePacket n) : HeckePacket n :=
  ⟨fun p ↦ (primeSplitSign p d : ℂ) • P.satake p,
   fun p ↦ (primeSplitSign p d : ℂ) • P.conjSatake p,
   -P.monodromy, P.weight, P.badPlaces, P.modulus * d.natAbs⟩

/-- Primary Satake matrix of `quadTwist d P` at `p`. -/
@[scoped simp]
theorem quadTwist_satake {n : ℕ} (d : ℤ) (P : HeckePacket n) (p : ℕ) :
    (quadTwist d P).satake p = (primeSplitSign p d : ℂ) • P.satake p := rfl

/-- Cyclic quadratic CM base-change lift `BC_d(P)` of a `HeckePacket` along discriminant `d : ℤ`. -/
noncomputable def quadBaseLift {n : ℕ} (d : ℤ) (P : HeckePacket n) : HeckePacket n :=
  ⟨fun p ↦ if primeSplitSign p d = 1 then P.satake p else P.satake p ^ 2,
   fun p ↦ if primeSplitSign p d = 1 then conjDualSatake (P.satake p) else P.conjSatake p ^ 2,
   P.monodromy ∘ₗ P.monodromy, P.weight, P.badPlaces, P.modulus⟩

/-- Primary Satake matrix of `quadBaseLift d P` at `p`. -/
@[scoped simp]
theorem quadBaseLift_satake {n : ℕ} (d : ℤ) (P : HeckePacket n) (p : ℕ) :
    (quadBaseLift d P).satake p =
      if primeSplitSign p d = 1 then P.satake p else P.satake p ^ 2 := rfl

/-- Infinitesimal weight invariance of `quadBaseLift d P`. -/
@[scoped simp]
theorem quadBaseLift_weight {n : ℕ} (d : ℤ) (P : HeckePacket n) :
    (quadBaseLift d P).weight = P.weight := rfl

/-- Conjugate-self-duality of a `HeckePacket` outside its ramified primes. -/
def IsConjDual {n : ℕ} (P : HeckePacket n) : Prop :=
  (∀ p : ℕ, p.Prime → p ∉ P.badPlaces →
    IsUnit (P.satake p).det ∧ P.conjSatake p = conjDualSatake (P.satake p)) ∧
    dualWeight n P.weight = P.weight

/-- Irreducibility (non-isobaric cuspidality) of the unramified Satake action on `Fin n → ℂ`. -/
def IsSatakeIrred {n : ℕ} (P : HeckePacket n) : Prop :=
  ∀ W : Submodule ℂ (Fin n → ℂ),
    (∀ p : ℕ, p.Prime → p ∉ P.badPlaces → W.map (P.satake p).mulVecLin ≤ W) → W = ⊥ ∨ W = ⊤

/-- Reducible isobaric direct-sum decomposition `Fin n → ℂ = W₁ ⊕ W₂` across unramified primes. -/
def IsIsobaric {n : ℕ} (P : HeckePacket n) : Prop :=
  ∃ W₁ W₂ : Submodule ℂ (Fin n → ℂ), W₁ ≠ ⊥ ∧ W₂ ≠ ⊥ ∧ IsCompl W₁ W₂ ∧
    ∀ p : ℕ, p.Prime → p ∉ P.badPlaces →
      W₁.map (P.satake p).mulVecLin ≤ W₁ ∧ W₂.map (P.satake p).mulVecLin ≤ W₂

/-- Characteristic-polynomial quadratic self-twist equivalence `P ≃ P ⊗ ω_d` outside `badPlaces`. -/
def IsSelfTwist {n : ℕ} (d : ℤ) (P : HeckePacket n) : Prop :=
  ∀ p : ℕ, p.Prime → p ∉ P.badPlaces → (P.satake p).charpoly = ((quadTwist d P).satake p).charpoly

/-- Conductor divisibility and injective monodromy compatibility on a `HeckePacket`. -/
def IsLevelAdmissible {n : ℕ} (P : HeckePacket n) : Prop :=
  1 ≤ P.modulus ∧ (∀ p ∈ P.badPlaces, p ∣ P.modulus) ∧ Function.Injective P.monodromy

/-- `quadBaseLift` preserves conductor divisibility and monodromy injectivity. -/
theorem quadBaseLift_level {n : ℕ} (d : ℤ) {P : HeckePacket n} (hadm : IsLevelAdmissible P) :
    IsLevelAdmissible (quadBaseLift d P) :=
  ⟨hadm.1, hadm.2.1, hadm.2.2.comp hadm.2.2⟩

/-- Any isobarically split packet fails Satake irreducibility. -/
theorem not_irred_of_isobaric {n : ℕ} {P : HeckePacket n} (hiso : IsIsobaric P) :
    ¬ IsSatakeIrred P := fun hirr ↦ by
  obtain ⟨W₁, W₂, hW₁, hW₂, hcompl, hinv⟩ := hiso
  have hW₁_ne_top : W₁ ≠ ⊤ := fun htop ↦ hW₂ (by
    have hbot : W₁ ⊓ W₂ = ⊥ := disjoint_iff.mp hcompl.1
    rwa [htop, top_inf_eq] at hbot)
  exact (hirr W₁ (fun p hp hbad ↦ (hinv p hp hbad).1)).elim hW₁ hW₁_ne_top

private theorem trace_eq_neg_coeff {n : ℕ} [Nonempty (Fin n)] (M : Matrix (Fin n) (Fin n) ℂ) :
    M.trace = -M.charpoly.coeff (n - 1) := by
  simpa [Fintype.card_fin] using Matrix.trace_eq_neg_charpoly_coeff M

/-- At any unramified inert prime, a packet satisfying `IsSelfTwist` has vanishing Satake trace. -/
theorem trace_zero_of_selfTwist {n : ℕ} (hn : 1 ≤ n) {d : ℤ} {P : HeckePacket n}
    (htw : IsSelfTwist d P) {p : ℕ} (hp : p.Prime) (hbad : p ∉ P.badPlaces)
    (hinert : primeSplitSign p d = -1) : (P.satake p).trace = 0 := by
  let ne_fin : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hcp := htw p hp hbad
  rw [quadTwist_satake, hinert, Int.cast_neg, Int.cast_one, neg_one_smul] at hcp
  have htr₁ := @trace_eq_neg_coeff n ne_fin (P.satake p)
  have htr₂ := @trace_eq_neg_coeff n ne_fin (-P.satake p)
  rw [← hcp, Matrix.trace_neg] at htr₂
  have hneg : -(P.satake p).trace = (P.satake p).trace := htr₂.trans htr₁.symm
  have htwo : (2 : ℂ) * (P.satake p).trace = 0 := by linear_combination -hneg
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- Nonvanishing trace at a single unramified inert prime obstructs `IsSelfTwist`. -/
theorem not_selfTwist_of_trace_ne {n : ℕ} (hn : 1 ≤ n) {d : ℤ} {P : HeckePacket n} {p : ℕ}
    (hp : p.Prime) (hbad : p ∉ P.badPlaces) (hinert : primeSplitSign p d = -1)
    (htr : (P.satake p).trace ≠ 0) : ¬ IsSelfTwist d P :=
  fun htw ↦ htr (trace_zero_of_selfTwist hn htw hp hbad hinert)

/-- `quadBaseLift` unconditionally preserves `IsConjDual`. -/
theorem quadBaseLift_conjDual {n : ℕ} (d : ℤ) {P : HeckePacket n} (hcd : IsConjDual P) :
    IsConjDual (quadBaseLift d P) := by
  refine ⟨fun p hp hbad ↦ ?_, hcd.2⟩
  obtain ⟨hunit, hdual⟩ := hcd.1 p hp hbad
  by_cases hsp : primeSplitSign p d = 1
  · exact ⟨by simpa [quadBaseLift_satake, hsp] using hunit.ne_zero, by simp [quadBaseLift, hsp]⟩
  · refine ⟨by
        simp only [quadBaseLift_satake, hsp, ↓reduceIte, Matrix.det_pow]
        exact hunit.pow 2,
      by
        simp only [quadBaseLift, hsp, ↓reduceIte]
        rw [hdual, conjDualSatake_pow hunit 2]⟩

/-- Split-prime and inert-prime local Satake formulas for `quadBaseLift`. -/
theorem quadBaseLift_local_places {n : ℕ} (d : ℤ) (P : HeckePacket n) (p : ℕ) :
    (primeSplitSign p d = 1 → (quadBaseLift d P).satake p = P.satake p ∧
        (quadBaseLift d P).conjSatake p = conjDualSatake (P.satake p)) ∧
    (primeSplitSign p d = -1 → (quadBaseLift d P).satake p = P.satake p ^ 2 ∧
        ((quadBaseLift d P).satake p).trace =
          (P.satake p).trace ^ 2 - 2 * elemSymTwo (P.satake p)) := by
  refine ⟨fun hsp ↦ by simp [quadBaseLift, hsp], fun hinert ↦ ?_⟩
  have hne : primeSplitSign p d ≠ 1 := by omega
  have hsat : (quadBaseLift d P).satake p = P.satake p ^ 2 := by simp [quadBaseLift_satake, hne]
  rw [hsat]
  exact ⟨rfl, trace_sq_satake (P.satake p)⟩

/-- Galois-to-automorphic base-change irreducibility (Arthur-Clozel Chapter 3 Theorem 4.2). -/
theorem arthur_clozel_quad_lift {G : Type*} [Group G] {n : ℕ} (d : ℤ) {P : HeckePacket n}
    {ω : G →* ℂˣ} (hsign : ∀ g : G, ((ω g : ℂˣ) : ℂ) = 1 ∨ ((ω g : ℂˣ) : ℂ) = -1)
    (hτ : ∃ τ : G, ((ω τ : ℂˣ) : ℂ) = -1) {ρ : G →* ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))}
    (hirr : IsGroupIrred ρ) (hnot : ¬ IsTwistEquiv ω ρ) (frob : ℕ → G)
    (hfrob : ∀ p : ℕ, p.Prime → p ∉ P.badPlaces →
      (P.satake p).mulVecLin = (ρ (frob p)).toLinearMap)
    (hsurj : ∀ h : G, ((ω h : ℂˣ) : ℂ) = 1 →
      ∃ p : ℕ, p.Prime ∧ p ∉ P.badPlaces ∧ primeSplitSign p d = 1 ∧ frob p = h) :
    IsSatakeIrred (quadBaseLift d P) ∧ ¬ IsIsobaric (quadBaseLift d P) := by
  have hker : IsKerIrred ω ρ := kerIrred_of_not_twistEquiv hsign hτ hirr hnot
  have hsat_irr : IsSatakeIrred (quadBaseLift d P) := fun W hW ↦ hker W fun h hh1 ↦ by
    obtain ⟨p, hp, hbad, hsp, rfl⟩ := hsurj h hh1
    have hWp := hW p hp hbad
    rwa [quadBaseLift_satake, ite_eq_left_iff.mpr (fun hn ↦ (hn hsp).elim), hfrob p hp hbad] at hWp
  exact ⟨hsat_irr, fun hiso ↦ not_irred_of_isobaric hiso hsat_irr⟩

/-- Chenevier-Harris quadratic CM patching synthesis (Proposition 2.2 and Theorem 3.2.1): given a
regular conjugate-self-dual packet `P` of rank `2 ≤ n` with odd ramified primes `P.badPlaces` and
an auxiliary odd prime `q ∉ P.badPlaces`, there exists a non-square discriminant `d : ℤ` splitting
every bad prime `p ∈ P.badPlaces` while preserving `IsConjDual` and regular weight separation. -/
theorem chenevier_harris_patch {n : ℕ} (hn : 2 ≤ n) {P : HeckePacket n} (hreg : StrictMono P.weight)
    (hcd : IsConjDual P) (hbad_odd : ∀ p ∈ P.badPlaces, p.Prime ∧ p ≠ 2) (q : ℕ) [Fact q.Prime]
    (hq2 : q ≠ 2) (hq_unram : q ∉ P.badPlaces) :
    ∃ d : ℤ, ¬ IsSquare d ∧ (∀ p ∈ P.badPlaces, primeSplitSign p d = 1) ∧
      IsConjDual (quadBaseLift d P) ∧
      (quadBaseLift d P).weight ⟨0, by omega⟩ < (quadBaseLift d P).weight ⟨1, hn⟩ := by
  have h01 : (⟨0, by omega⟩ : Fin n) < ⟨1, hn⟩ := show (0 : ℕ) < 1 from Nat.zero_lt_one
  obtain ⟨d, hnsq, _, hsplit⟩ := exists_nonsquare_disc_patch P.badPlaces hbad_odd q hq2 hq_unram
  refine ⟨d, hnsq, fun p hp ↦ ?_, quadBaseLift_conjDual d hcd, hreg h01⟩
  have hp_prime : p.Prime := (hbad_odd p hp).1
  let fp : Fact p.Prime := ⟨hp_prime⟩
  have hd1 : (d : ZMod p) = 1 := hsplit p hp
  have hd_ne : (d : ZMod p) ≠ 0 := hd1 ▸ zmod_one_ne_zero_of_prime hp_prime
  have hleg1 : @legendreSym p fp d = 1 :=
    (@legendreSym.eq_one_iff p fp d hd_ne).mpr (hd1 ▸ IsSquare.one)
  simpa [primeSplitSign, hp_prime] using hleg1

/-! ### Explicit Rank-Two and Rank-Three Ground Packets and Dihedral Sharpness Counterexample -/

private def diagFilter {n : ℕ} (d : Fin n → ℂ) : List (Fin n) → (Fin n → ℂ) → (Fin n → ℂ)
  | [], u => u
  | k :: ks, u => (Matrix.diagonal d).mulVecLin (diagFilter d ks u) - d k • diagFilter d ks u

private theorem diagFilter_mem {n : ℕ} {d : Fin n → ℂ} {W : Submodule ℂ (Fin n → ℂ)}
    (hD : W.map (Matrix.diagonal d).mulVecLin ≤ W) :
    ∀ (L : List (Fin n)) {u : Fin n → ℂ}, u ∈ W → diagFilter d L u ∈ W
  | [], _, hu => hu
  | k :: ks, _, hu =>
    sub_mem (hD (Submodule.mem_map_of_mem (diagFilter_mem hD ks hu)))
      (W.smul_mem (d k) (diagFilter_mem hD ks hu))

private theorem diagFilter_apply {n : ℕ} (d : Fin n → ℂ) :
    ∀ (L : List (Fin n)) (u : Fin n → ℂ) (i : Fin n),
      diagFilter d L u i = (L.map fun k ↦ d i - d k).prod * u i
  | [], u, i => by simp [diagFilter]
  | k :: ks, u, i => by
    simp only [diagFilter, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, List.map_cons,
      List.prod_cons, Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, diagFilter_apply d ks u i]
    ring

private theorem smul_inv_cancel_mem {V : Type*} [AddCommGroup V] [Module ℂ V] (W : Submodule ℂ V)
    {c : ℂ} (hc : c ≠ 0) {v : V} (hv : c • v ∈ W) : v ∈ W := by
  have h1 : c⁻¹ • (c • v) ∈ W := W.smul_mem c⁻¹ hv
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h1

/-- Irreducibility criterion for a regular diagonal matrix and an off-diagonally nonzero matrix. -/
theorem irred_of_diag_and_offdiag {n : ℕ} {d : Fin n → ℂ} (hd : Function.Injective d)
    (M : Matrix (Fin n) (Fin n) ℂ) (hoff : ∀ i j : Fin n, i ≠ j → M i j ≠ 0)
    (W : Submodule ℂ (Fin n → ℂ)) (hD : W.map (Matrix.diagonal d).mulVecLin ≤ W)
    (hM : W.map M.mulVecLin ≤ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · refine Or.inr (eq_top_iff.mpr ?_)
    have hcoord : ∀ {u : Fin n → ℂ}, u ∈ W → ∀ j : Fin n, u j ≠ 0 →
        (Pi.single j (1 : ℂ) : Fin n → ℂ) ∈ W := fun {u} hu j huj ↦ by
      let L : List (Fin n) := (Finset.univ.erase j).toList
      let cj : ℂ := (L.map fun k ↦ d j - d k).prod
      have hcj_ne : cj ≠ 0 := List.prod_ne_zero (by
        rw [List.mem_map]
        rintro ⟨k, hk, hzero⟩
        exact (Finset.mem_erase.mp (Finset.mem_toList.mp hk)).1 (hd (sub_eq_zero.mp hzero).symm))
      have h_eq : diagFilter d L u = (cj * u j) • Pi.single j (1 : ℂ) := funext fun i ↦ by
        rw [diagFilter_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hij : i = j
        · subst hij
          simp [cj]
        · have hi_mem : (0 : ℂ) ∈ L.map (fun k ↦ d i - d k) := List.mem_map.mpr
            ⟨i, Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩), sub_self _⟩
          rw [List.prod_eq_zero hi_mem, zero_mul, Pi.single_eq_of_ne hij, mul_zero]
      exact smul_inv_cancel_mem W (mul_ne_zero hcj_ne huj) (h_eq ▸ diagFilter_mem hD L hu)
    obtain ⟨w, hwW, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hex_j : ∃ j : Fin n, w j ≠ 0 := by
      by_contra hall
      exact hw_ne (funext fun j ↦ Decidable.not_not.mp fun h ↦ hall ⟨j, h⟩)
    obtain ⟨j₀, hwj₀⟩ := hex_j
    have he_j₀ := hcoord hwW j₀ hwj₀
    have hall_e : ∀ i : Fin n, (Pi.single i (1 : ℂ) : Fin n → ℂ) ∈ W := fun i ↦ by
      by_cases hij : i = j₀
      · exact hij ▸ he_j₀
      · have hcol_mem : M.mulVecLin (Pi.single j₀ 1) ∈ W := hM (Submodule.mem_map_of_mem he_j₀)
        exact hcoord hcol_mem i ((show M.mulVecLin (Pi.single j₀ 1) i = M i j₀ by
          simp [Matrix.mulVec]) ▸ hoff i j₀ hij)
    intro v _
    rw [show v = ∑ i : Fin n, v i • Pi.single i (1 : ℂ) from funext fun i ↦ by
      simp [Finset.sum_apply, Pi.single_apply]]
    exact Submodule.sum_mem W fun i _ ↦ W.smul_mem (v i) (hall_e i)

private theorem isConjDual_of_two_branch {n : ℕ} {P : HeckePacket n}
    {D M : Matrix (Fin n) (Fin n) ℂ}
    (hsat : ∀ p, P.satake p = if primeSplitSign p (-1) = 1 then D else M)
    (hconj : ∀ p, P.conjSatake p = if primeSplitSign p (-1) = 1 then D else M)
    (hD : IsUnit D.det ∧ conjDualSatake D = D) (hM : IsUnit M.det ∧ conjDualSatake M = M)
    (hw : dualWeight n P.weight = P.weight) : IsConjDual P := by
  refine ⟨fun p _ _ ↦ ?_, hw⟩
  rw [hsat p, hconj p]
  by_cases hsp : primeSplitSign p (-1) = 1
  · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hsp).elim)]
    exact ⟨hD.1, hD.2.symm⟩
  · rw [ite_eq_right_iff.mpr (fun hp1 ↦ (hsp hp1).elim)]
    exact ⟨hM.1, hM.2.symm⟩

private theorem irred_of_three_five {n : ℕ} {P : HeckePacket n} {d : Fin n → ℂ}
    (h3 : 3 ∉ P.badPlaces) (h5 : 5 ∉ P.badPlaces) (hd : Function.Injective d)
    (hs5 : P.satake 5 = Matrix.diagonal d)
    (hoff3 : ∀ i j : Fin n, i ≠ j → P.satake 3 i j ≠ 0) : IsSatakeIrred P := fun W hW ↦ by
  have hW5 := hW 5 (by decide) h5
  rw [hs5] at hW5
  exact irred_of_diag_and_offdiag hd (P.satake 3) hoff3 W hW5 (hW 3 Nat.prime_three h3)

/-- Non-diagonal rank-two conjugate-self-dual Satake matrix `[[2, 3i], [-i, 2]]` of unit det. -/
def satakeMatTwo : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, 3 * Complex.I], ![-Complex.I, 2]]

/-- Split diagonal rank-two conjugate-self-dual Satake matrix `diag(2, 1/2)`. -/
noncomputable def splitMatTwo : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, (2 : ℂ)⁻¹]

/-- Ground rank-two non-self-twist cuspidal `HeckePacket` over discriminant `-1`. -/
noncomputable def cuspidalTwo : HeckePacket 2 :=
  ⟨fun p ↦ if primeSplitSign p (-1) = 1 then splitMatTwo else satakeMatTwo,
   fun p ↦ if primeSplitSign p (-1) = 1 then splitMatTwo else satakeMatTwo,
   satakeMatTwo.mulVecLin, ![-2, 2], {2}, 12⟩

/-- Ground verification exercising every field of `cuspidalTwo`. -/
theorem cuspidalTwo_fields :
    cuspidalTwo.weight = ![-2, 2] ∧ cuspidalTwo.badPlaces = {2} ∧ cuspidalTwo.modulus = 12 ∧
      cuspidalTwo.monodromy ![1, 0] 1 = -Complex.I :=
  ⟨rfl, rfl, rfl, by simp [cuspidalTwo, satakeMatTwo, Matrix.mulVec, dotProduct]⟩

private theorem satakeMatTwo_props :
    IsUnit satakeMatTwo.det ∧ conjDualSatake satakeMatTwo = satakeMatTwo := by
  have hdet : satakeMatTwo.det = 1 := by
    norm_num [Matrix.det_fin_two, satakeMatTwo, Complex.ext_iff]
  let invH : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, -Complex.I], ![3 * Complex.I, 2]]
  have hinv_eq : (satakeMatTwoᴴ)⁻¹ = invH :=
    nonsing_inv_eq_of_mul_eq_one (Matrix.ext (Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr
        ⟨by norm_num [Matrix.mul_apply, Fin.sum_univ_two, satakeMatTwo, invH, Complex.ext_iff],
         by simp [Matrix.mul_apply, Fin.sum_univ_two, satakeMatTwo, invH, Complex.ext_iff]⟩,
       Fin.forall_fin_two.mpr
        ⟨by norm_num [Matrix.mul_apply, Fin.sum_univ_two, satakeMatTwo, invH, Complex.ext_iff],
         by norm_num [Matrix.mul_apply, Fin.sum_univ_two, satakeMatTwo, invH, Complex.ext_iff]⟩⟩))
  refine ⟨hdet ▸ isUnit_one, ?_⟩
  rw [conjDualSatake, hinv_eq]
  exact Matrix.ext (Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr
      ⟨by norm_num [Matrix.mul_apply, Fin.sum_univ_two, antiDiagMat_apply, invH, satakeMatTwo,
          revIdx],
       by norm_num [Matrix.mul_apply, Fin.sum_univ_two, antiDiagMat_apply, invH, satakeMatTwo,
          revIdx]⟩,
     Fin.forall_fin_two.mpr
      ⟨by norm_num [Matrix.mul_apply, Fin.sum_univ_two, antiDiagMat_apply, invH, satakeMatTwo,
          revIdx],
       by norm_num [Matrix.mul_apply, Fin.sum_univ_two, antiDiagMat_apply, invH, satakeMatTwo,
          revIdx]⟩⟩)

private theorem splitMatTwo_props :
    (IsUnit splitMatTwo.det ∧ conjDualSatake splitMatTwo = splitMatTwo) ∧
      Function.Injective (![2, (2 : ℂ)⁻¹] : Fin 2 → ℂ) := by
  have hdet : splitMatTwo.det = 1 := by norm_num [splitMatTwo, Matrix.det_fin_two]
  have hnz : ∀ i : Fin 2, (![2, (2 : ℂ)⁻¹] : Fin 2 → ℂ) i ≠ 0 :=
    Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩
  have hsym : ∀ i : Fin 2,
      (star ((![2, (2 : ℂ)⁻¹] : Fin 2 → ℂ) (revIdx 2 i)))⁻¹ = (![2, (2 : ℂ)⁻¹] : Fin 2 → ℂ) i :=
    Fin.forall_fin_two.mpr ⟨by simp [revIdx], by simp [revIdx]⟩
  have hinj : Function.Injective (![2, (2 : ℂ)⁻¹] : Fin 2 → ℂ) :=
    Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨fun _ ↦ rfl, fun h ↦ by norm_num at h⟩,
      Fin.forall_fin_two.mpr ⟨fun h ↦ by norm_num at h, fun _ ↦ rfl⟩⟩
  exact ⟨⟨hdet ▸ isUnit_one,
    (conjDualSatake_diagonal hnz).trans (congrArg Matrix.diagonal (funext hsym))⟩, hinj⟩

private theorem mulVecLin_inj_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsUnit A.det) : Function.Injective A.mulVecLin := fun u v huv ↦ by
  calc
    u = (A⁻¹ * A).mulVec u := by rw [Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec]
    _ = A⁻¹.mulVec (A.mulVecLin u) := by rw [← Matrix.mulVec_mulVec, Matrix.mulVecLin_apply]
    _ = A⁻¹.mulVec (A.mulVecLin v) := by rw [huv]
    _ = v := by
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA,
        Matrix.one_mulVec]

/-- `cuspidalTwo` has regular self-dual weights, is `IsConjDual`/`IsLevelAdmissible`, non-twist. -/
theorem cuspidalTwo_conjDual :
    StrictMono cuspidalTwo.weight ∧ IsConjDual cuspidalTwo ∧ IsLevelAdmissible cuspidalTwo ∧
      ¬ IsSelfTwist (-1) cuspidalTwo := by
  have hcd : IsConjDual cuspidalTwo := isConjDual_of_two_branch (fun _ ↦ rfl) (fun _ ↦ rfl)
    splitMatTwo_props.1 satakeMatTwo_props (by decide)
  have hadm : IsLevelAdmissible cuspidalTwo :=
    ⟨by decide, by decide, mulVecLin_inj_of_isUnit satakeMatTwo_props.1⟩
  have hnot : ¬ IsSelfTwist (-1) cuspidalTwo := by
    refine not_selfTwist_of_trace_ne (by decide) Nat.prime_three (by decide) (by decide) ?_
    have hp3 : primeSplitSign 3 (-1) ≠ 1 := by decide
    rw [show cuspidalTwo.satake 3 = satakeMatTwo by simp [cuspidalTwo, hp3]]
    simp [satakeMatTwo, Matrix.trace, Fin.sum_univ_two]
  exact ⟨by decide, hcd, hadm, hnot⟩

/-- `cuspidalTwo` and `quadBaseLift (-1) cuspidalTwo` are Satake-irreducible and `IsConjDual`. -/
theorem cuspidalTwo_lift_irred :
    IsSatakeIrred cuspidalTwo ∧ IsSatakeIrred (quadBaseLift (-1) cuspidalTwo) ∧
      IsConjDual (quadBaseLift (-1) cuspidalTwo) := by
  have hp5_sp : primeSplitSign 5 (-1) = 1 := by decide
  have hp3_ne : primeSplitSign 3 (-1) ≠ 1 := by decide
  have hirr_orig : IsSatakeIrred cuspidalTwo :=
    irred_of_three_five (by decide) (by decide) splitMatTwo_props.2
      (by simp [cuspidalTwo, hp5_sp, splitMatTwo])
      (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨fun h ↦ (h rfl).elim,
          fun _ ↦ by simp [cuspidalTwo, hp3_ne, satakeMatTwo, Complex.I_ne_zero]⟩,
        Fin.forall_fin_two.mpr ⟨fun _ ↦ by
          simp [cuspidalTwo, hp3_ne, satakeMatTwo, Complex.I_ne_zero], fun h ↦ (h rfl).elim⟩⟩)
  have hirr_lift : IsSatakeIrred (quadBaseLift (-1) cuspidalTwo) :=
    irred_of_three_five (by decide) (by decide) splitMatTwo_props.2
      (by simp [quadBaseLift_satake, cuspidalTwo, hp5_sp, splitMatTwo])
      (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨fun h ↦ (h rfl).elim, fun _ hz ↦ by
          have him := congrArg Complex.im hz
          norm_num [quadBaseLift_satake, cuspidalTwo, hp3_ne, sq, Matrix.mul_apply,
            Fin.sum_univ_two, satakeMatTwo] at him⟩,
        Fin.forall_fin_two.mpr ⟨fun _ hz ↦ by
          have him := congrArg Complex.im hz
          norm_num [quadBaseLift_satake, cuspidalTwo, hp3_ne, sq, Matrix.mul_apply,
            Fin.sum_univ_two, satakeMatTwo] at him, fun h ↦ (h rfl).elim⟩⟩)
  exact ⟨hirr_orig, hirr_lift, quadBaseLift_conjDual (-1) cuspidalTwo_conjDual.2.1⟩

/-- Integer `3 × 3` symmetric unimodular matrix `[[9, 6, -2], [6, 5, -2], [-2, -2, 1]]`. -/
def intMatThree : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![9, 6, -2], ![6, 5, -2], ![-2, -2, 1]]

private def intAntiThree : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦ if j = revIdx 3 i then 1 else 0

/-- Non-diagonal rank-three conjugate-self-dual Satake matrix `intMatThree` over `ℂ`. -/
def satakeMatThree : Matrix (Fin 3) (Fin 3) ℂ := (Int.castRingHom ℂ).mapMatrix intMatThree

/-- Split diagonal rank-three conjugate-self-dual Satake matrix `diag(2, 1, 1/2)`. -/
noncomputable def splitMatThree : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![2, 1, (2 : ℂ)⁻¹]

/-- Ground rank-three non-self-twist cuspidal `HeckePacket` over discriminant `-1`. -/
noncomputable def cuspidalThree : HeckePacket 3 :=
  ⟨fun p ↦ if primeSplitSign p (-1) = 1 then splitMatThree else satakeMatThree,
   fun p ↦ if primeSplitSign p (-1) = 1 then splitMatThree else satakeMatThree,
   satakeMatThree.mulVecLin, ![-3, 0, 3], {2}, 24⟩

/-- Ground verification exercising every field of `cuspidalThree`. -/
theorem cuspidalThree_fields :
    cuspidalThree.weight = ![-3, 0, 3] ∧ cuspidalThree.badPlaces = {2} ∧
      cuspidalThree.modulus = 24 ∧ cuspidalThree.monodromy ![1, 0, 0] 2 = -2 :=
  ⟨rfl, rfl, rfl, by
    simp [cuspidalThree, satakeMatThree, intMatThree, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]⟩

private theorem satakeMatThree_props :
    IsUnit satakeMatThree.det ∧ conjDualSatake satakeMatThree = satakeMatThree := by
  have hdet_int : intMatThree.det = 1 := by decide
  have hdet : satakeMatThree.det = 1 := by rw [satakeMatThree, ← RingHom.map_det, hdet_int, map_one]
  have hsymm_int : intMatThreeᵀ = intMatThree := by decide
  have hH_symm : satakeMatThreeᴴ = satakeMatThree := Matrix.ext fun i j ↦ by
    simpa [satakeMatThree, transpose_apply, conjTranspose_apply] using
      congrArg (Int.castRingHom ℂ) (congrFun (congrFun hsymm_int i) j)
  have hJ_map : (Int.castRingHom ℂ).mapMatrix intAntiThree = antiDiagMat 3 :=
    Matrix.ext fun i j ↦ by
      by_cases h : j = revIdx 3 i
      · simp [intAntiThree, antiDiagMat_apply, h]
      · simp [intAntiThree, antiDiagMat_apply, h]
  have hunit_int : intMatThree * (intAntiThree * intMatThree * intAntiThree) = 1 := by decide
  have hunitary : satakeMatThree * (antiDiagMat 3 * satakeMatThree * antiDiagMat 3) = 1 := by
    rw [satakeMatThree, ← hJ_map, ← map_mul, ← map_mul, ← map_mul, hunit_int, map_one]
  have hinv : (satakeMatThreeᴴ)⁻¹ = antiDiagMat 3 * satakeMatThree * antiDiagMat 3 := by
    rw [hH_symm]
    exact nonsing_inv_eq_of_mul_eq_one hunitary
  refine ⟨hdet ▸ isUnit_one, ?_⟩
  rw [conjDualSatake, hinv, show antiDiagMat 3 * (antiDiagMat 3 * satakeMatThree * antiDiagMat 3) *
      antiDiagMat 3 = (antiDiagMat 3 * antiDiagMat 3) * satakeMatThree *
      (antiDiagMat 3 * antiDiagMat 3) by simp only [Matrix.mul_assoc],
    antiDiagMat_mul_self, Matrix.one_mul, Matrix.mul_one]

private theorem splitMatThree_props :
    (IsUnit splitMatThree.det ∧ conjDualSatake splitMatThree = splitMatThree) ∧
      Function.Injective (![2, 1, (2 : ℂ)⁻¹] : Fin 3 → ℂ) := by
  have hdet : splitMatThree.det = 1 := by norm_num [splitMatThree, Fin.prod_univ_three]
  have hnz : ∀ i : Fin 3, (![2, 1, (2 : ℂ)⁻¹] : Fin 3 → ℂ) i ≠ 0 :=
    Fin.forall_fin_succ.mpr ⟨by norm_num, Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩⟩
  have hsym : ∀ i : Fin 3,
      (star ((![2, 1, (2 : ℂ)⁻¹] : Fin 3 → ℂ) (revIdx 3 i)))⁻¹ =
        (![2, 1, (2 : ℂ)⁻¹] : Fin 3 → ℂ) i :=
    Fin.forall_fin_succ.mpr ⟨by simp [revIdx],
      Fin.forall_fin_two.mpr ⟨by simp [revIdx], by simp [revIdx]⟩⟩
  have hinj : Function.Injective (![2, 1, (2 : ℂ)⁻¹] : Fin 3 → ℂ) :=
    Fin.forall_fin_succ.mpr ⟨Fin.forall_fin_succ.mpr ⟨fun _ ↦ rfl,
      Fin.forall_fin_two.mpr ⟨fun h ↦ by norm_num at h, fun h ↦ by norm_num at h⟩⟩,
      Fin.forall_fin_two.mpr ⟨Fin.forall_fin_succ.mpr ⟨fun h ↦ by norm_num at h,
        Fin.forall_fin_two.mpr ⟨fun _ ↦ rfl, fun h ↦ by norm_num at h⟩⟩,
       Fin.forall_fin_succ.mpr ⟨fun h ↦ by norm_num at h,
        Fin.forall_fin_two.mpr ⟨fun h ↦ by norm_num at h, fun _ ↦ rfl⟩⟩⟩⟩
  exact ⟨⟨hdet ▸ isUnit_one,
    (conjDualSatake_diagonal hnz).trans (congrArg Matrix.diagonal (funext hsym))⟩, hinj⟩

/-- `cuspidalThree` has regular self-dual weights, `IsConjDual`, `IsLevelAdmissible`, non-twist. -/
theorem cuspidalThree_conjDual :
    StrictMono cuspidalThree.weight ∧ IsConjDual cuspidalThree ∧ IsLevelAdmissible cuspidalThree ∧
      ¬ IsSelfTwist (-1) cuspidalThree := by
  have hcd : IsConjDual cuspidalThree := isConjDual_of_two_branch (fun _ ↦ rfl) (fun _ ↦ rfl)
    splitMatThree_props.1 satakeMatThree_props (by decide)
  have hadm : IsLevelAdmissible cuspidalThree :=
    ⟨by decide, by decide, mulVecLin_inj_of_isUnit satakeMatThree_props.1⟩
  have hnot : ¬ IsSelfTwist (-1) cuspidalThree := by
    refine not_selfTwist_of_trace_ne (by decide) Nat.prime_three (by decide) (by decide) ?_
    have hp3 : primeSplitSign 3 (-1) ≠ 1 := by decide
    rw [show cuspidalThree.satake 3 = satakeMatThree by simp [cuspidalThree, hp3]]
    simp [satakeMatThree, intMatThree, Matrix.trace, Fin.sum_univ_three]
    norm_num
  exact ⟨by decide, hcd, hadm, hnot⟩

/-- Both `cuspidalThree` and its `-1`-base lift are Satake-irreducible and `IsConjDual`. -/
theorem cuspidalThree_lift_irred :
    IsSatakeIrred cuspidalThree ∧ IsSatakeIrred (quadBaseLift (-1) cuspidalThree) ∧
      IsConjDual (quadBaseLift (-1) cuspidalThree) := by
  have hp5_sp : primeSplitSign 5 (-1) = 1 := by decide
  have hp3_ne : primeSplitSign 3 (-1) ≠ 1 := by decide
  have h_nz1 : ∀ p : Fin 3 × Fin 3, intMatThree p.1 p.2 ≠ 0 := by decide
  have h_nz2 : ∀ p : Fin 3 × Fin 3, (intMatThree ^ 2) p.1 p.2 ≠ 0 := by decide
  have hirr_orig : IsSatakeIrred cuspidalThree :=
    irred_of_three_five (by decide) (by decide) splitMatThree_props.2
      (by simp [cuspidalThree, hp5_sp, splitMatThree]) fun i j _ ↦ by
        rw [show cuspidalThree.satake 3 = satakeMatThree by simp [cuspidalThree, hp3_ne]]
        simpa [satakeMatThree] using h_nz1 (i, j)
  have hirr_lift : IsSatakeIrred (quadBaseLift (-1) cuspidalThree) :=
    irred_of_three_five (by decide) (by decide) splitMatThree_props.2
      (by simp [quadBaseLift_satake, cuspidalThree, hp5_sp, splitMatThree]) fun i j _ ↦ by
        rw [show (quadBaseLift (-1) cuspidalThree).satake 3 = satakeMatThree ^ 2 by
          simp [quadBaseLift_satake, cuspidalThree, hp3_ne], satakeMatThree, ← map_pow]
        simpa using h_nz2 (i, j)
  exact ⟨hirr_orig, hirr_lift, quadBaseLift_conjDual (-1) cuspidalThree_conjDual.2.1⟩

/-- Dihedral CM-induced rank-two `HeckePacket` showing sharpness of Arthur-Clozel Theorem 4.2. -/
noncomputable def dihedralTwo : HeckePacket 2 :=
  ⟨fun p ↦ if primeSplitSign p (-1) = 1 then splitMatTwo else antiDiagMat 2,
   fun p ↦ if primeSplitSign p (-1) = 1 then splitMatTwo else antiDiagMat 2,
   (antiDiagMat 2).mulVecLin, ![-1, 1], {2}, 4⟩

/-- Ground verification exercising every field of `dihedralTwo`. -/
theorem dihedralTwo_fields :
    dihedralTwo.weight = ![-1, 1] ∧ dihedralTwo.badPlaces = {2} ∧ dihedralTwo.modulus = 4 ∧
      dihedralTwo.monodromy ![0, 1] 0 = 1 :=
  ⟨rfl, rfl, rfl, by simp [dihedralTwo, antiDiagMat_apply, revIdx, Matrix.mulVec, dotProduct]⟩

/-- Sharpness Part 1: `dihedralTwo` is regular, `IsConjDual`, and irreducible, yet self-twist. -/
theorem dihedralTwo_irred_twist :
    StrictMono dihedralTwo.weight ∧ IsConjDual dihedralTwo ∧ IsSatakeIrred dihedralTwo ∧
      IsSelfTwist (-1) dihedralTwo := by
  have hcp : (antiDiagMat 2).charpoly = (-antiDiagMat 2).charpoly := by
    let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
    have hD_det : D.det ≠ 0 := by norm_num [D, Matrix.det_fin_two]
    exact Matrix.charpoly_eq_of_mul_eq_mul hD_det (Matrix.ext (Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr
        ⟨by simp [D, Matrix.mul_apply, Fin.sum_univ_two, antiDiagMat_apply, revIdx],
         by simp [D, Matrix.mul_apply, Fin.sum_univ_two, antiDiagMat_apply, revIdx]⟩,
       Fin.forall_fin_two.mpr
        ⟨by simp [D, Matrix.mul_apply, Fin.sum_univ_two, antiDiagMat_apply, revIdx],
         by simp [D, Matrix.mul_apply, Fin.sum_univ_two, antiDiagMat_apply, revIdx]⟩⟩))
  have hJ_props : IsUnit (antiDiagMat 2).det ∧ conjDualSatake (antiDiagMat 2) = antiDiagMat 2 :=
    ⟨(isUnit_det_antiDiagMat 2).1, by simp [conjDualSatake, (isUnit_det_antiDiagMat 2).2]⟩
  have hcd : IsConjDual dihedralTwo := isConjDual_of_two_branch (fun _ ↦ rfl) (fun _ ↦ rfl)
    splitMatTwo_props.1 hJ_props (by decide)
  have hp5_sp : primeSplitSign 5 (-1) = 1 := by decide
  have hp3_ne : primeSplitSign 3 (-1) ≠ 1 := by decide
  have hirr : IsSatakeIrred dihedralTwo :=
    irred_of_three_five (by decide) (by decide) splitMatTwo_props.2
      (by simp [dihedralTwo, hp5_sp, splitMatTwo])
      (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨fun h ↦ (h rfl).elim,
          fun _ ↦ by norm_num [dihedralTwo, hp3_ne, antiDiagMat_apply, revIdx]⟩,
        Fin.forall_fin_two.mpr
          ⟨fun _ ↦ by norm_num [dihedralTwo, hp3_ne, antiDiagMat_apply, revIdx],
           fun h ↦ (h rfl).elim⟩⟩)
  have htw : IsSelfTwist (-1) dihedralTwo := fun p hp _ ↦ by
    let fp : Fact p.Prime := ⟨hp⟩
    have hm1_ne : ((-1 : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_neg, Int.cast_one, neg_ne_zero]
      exact zmod_one_ne_zero_of_prime hp
    have hps : primeSplitSign p (-1) = @legendreSym p fp (-1) := by simp [primeSplitSign, hp]
    rcases @legendreSym.eq_one_or_neg_one p fp (-1) hm1_ne with h1 | hm1
    · rw [quadTwist_satake, hps.trans h1, Int.cast_one, one_smul]
    · have hpm1 : primeSplitSign p (-1) = -1 := hps.trans hm1
      have hne : primeSplitSign p (-1) ≠ 1 := by omega
      rw [quadTwist_satake, hpm1, Int.cast_neg, Int.cast_one, neg_one_smul,
        show dihedralTwo.satake p = antiDiagMat 2 by simp [dihedralTwo, hne]]
      exact hcp
  exact ⟨by decide, hcd, hirr, htw⟩

/-- Sharpness Part 2: `quadBaseLift (-1) dihedralTwo` is `IsIsobaric` and fails cuspidality. -/
theorem dihedralTwo_lift_splits :
    IsIsobaric (quadBaseLift (-1) dihedralTwo) ∧
      ¬ IsSatakeIrred (quadBaseLift (-1) dihedralTwo) := by
  let e0 : Fin 2 → ℂ := ![1, 0]
  let e1 : Fin 2 → ℂ := ![0, 1]
  let W₁ : Submodule ℂ (Fin 2 → ℂ) := Submodule.span ℂ {e0}
  let W₂ : Submodule ℂ (Fin 2 → ℂ) := Submodule.span ℂ {e1}
  have hW₁_ne : W₁ ≠ ⊥ := fun hb ↦ by
    have hmem : e0 ∈ W₁ := Submodule.subset_span (Set.mem_singleton e0)
    rw [hb, Submodule.mem_bot] at hmem
    simpa [e0] using congrFun hmem 0
  have hW₂_ne : W₂ ≠ ⊥ := fun hb ↦ by
    have hmem : e1 ∈ W₂ := Submodule.subset_span (Set.mem_singleton e1)
    rw [hb, Submodule.mem_bot] at hmem
    simpa [e1] using congrFun hmem 1
  have hcompl : IsCompl W₁ W₂ :=
    ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun v ⟨hv1, hv2⟩ ↦ by
      obtain ⟨c1, rfl⟩ := Submodule.mem_span_singleton.mp hv1
      obtain ⟨c2, heq⟩ := Submodule.mem_span_singleton.mp hv2
      have hc1 : c1 = 0 := by simpa [e0, e1] using (congrFun heq 0).symm
      simp [hc1]),
     codisjoint_iff.mpr (eq_top_iff.mpr fun v _ ↦ by
      rw [show v = v 0 • e0 + v 1 • e1 from funext (Fin.forall_fin_two.mpr
        ⟨by simp [e0, e1], by simp [e0, e1]⟩)]
      exact Submodule.mem_sup.mpr
        ⟨v 0 • e0, W₁.smul_mem (v 0) (Submodule.subset_span (Set.mem_singleton e0)),
          v 1 • e1, W₂.smul_mem (v 1) (Submodule.subset_span (Set.mem_singleton e1)), rfl⟩)⟩
  have hiso : IsIsobaric (quadBaseLift (-1) dihedralTwo) := by
    refine ⟨W₁, W₂, hW₁_ne, hW₂_ne, hcompl, fun p _ _ ↦ ?_⟩
    by_cases hsp : primeSplitSign p (-1) = 1
    · rw [show (quadBaseLift (-1) dihedralTwo).satake p = splitMatTwo by
        simp [quadBaseLift_satake, dihedralTwo, hsp]]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨_, hx, rfl⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        rw [show splitMatTwo.mulVecLin (c • e0) = (2 * c) • e0 from funext (Fin.forall_fin_two.mpr
          ⟨by simp [splitMatTwo, e0, Matrix.mulVec, dotProduct],
           by simp [splitMatTwo, e0, Matrix.mulVec, dotProduct]⟩)]
        exact W₁.smul_mem (2 * c) (Submodule.subset_span (Set.mem_singleton e0))
      · rintro _ ⟨_, hx, rfl⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        rw [show splitMatTwo.mulVecLin (c • e1) = ((2 : ℂ)⁻¹ * c) • e1 from funext
          (Fin.forall_fin_two.mpr ⟨by simp [splitMatTwo, e1, Matrix.mulVec, dotProduct],
            by simp [splitMatTwo, e1, Matrix.mulVec, dotProduct]⟩)]
        exact W₂.smul_mem ((2 : ℂ)⁻¹ * c) (Submodule.subset_span (Set.mem_singleton e1))
    · rw [show (quadBaseLift (-1) dihedralTwo).satake p = 1 by
        simp [quadBaseLift_satake, dihedralTwo, hsp, sq], Matrix.mulVecLin_one]
      exact ⟨by simp [Submodule.map_id], by simp [Submodule.map_id]⟩
  exact ⟨hiso, not_irred_of_isobaric hiso⟩

/-- Standard two-dimensional complex representation of `GL₂(ℂ)` via `Matrix.mulVecLin`. -/
noncomputable def glTwoAct :
    Matrix.GeneralLinearGroup (Fin 2) ℂ →* ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) where
  toFun g := LinearEquiv.ofLinearMap g.1.mulVecLin (g⁻¹).1.mulVecLin
    (LinearMap.ext fun _ ↦ by simp [Matrix.mulVec_mulVec])
    (LinearMap.ext fun _ ↦ by simp [Matrix.mulVec_mulVec])
  map_one' := LinearEquiv.ext fun _ ↦ by simp
  map_mul' _ _ := LinearEquiv.ext fun _ ↦ by simp [Matrix.mulVec_mulVec]

/-- Ground irreducibility witness: `glTwoAct` satisfies `IsGroupIrred`. -/
theorem isGroupIrred_glTwo : IsGroupIrred glTwoAct := fun W hW ↦
  let gD : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
    Matrix.nonsingInvUnit splitMatTwo splitMatTwo_props.1.1
  let gS : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
    Matrix.nonsingInvUnit satakeMatTwo satakeMatTwo_props.1
  irred_of_diag_and_offdiag splitMatTwo_props.2 satakeMatTwo
    (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨fun h ↦ (h rfl).elim,
        fun _ ↦ by simp [satakeMatTwo, Complex.I_ne_zero]⟩,
      Fin.forall_fin_two.mpr ⟨fun _ ↦ by simp [satakeMatTwo, Complex.I_ne_zero],
        fun h ↦ (h rfl).elim⟩⟩)
    W (hW gD) (hW gS)

/-- Coordinate-swap representation of `ℤˣ` on `Fin 2 → ℂ` acting via `antiDiagMat 2` at `-1`. -/
noncomputable def zunitsSwapAct : ℤˣ →* ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) where
  toFun u := if u = 1 then 1 else
    LinearEquiv.ofLinearMap (antiDiagMat 2).mulVecLin (antiDiagMat 2).mulVecLin
      (LinearMap.ext fun _ ↦ by simp [Matrix.mulVec_mulVec, antiDiagMat_mul_self])
      (LinearMap.ext fun _ ↦ by simp [Matrix.mulVec_mulVec, antiDiagMat_mul_self])
  map_one' := by simp
  map_mul' u₁ u₂ := by
    have hm1 : (-1 : ℤˣ) ≠ 1 := by decide
    have hmul : (-1 : ℤˣ) * (-1) = 1 := by decide
    rcases Int.units_eq_one_or u₁ with rfl | rfl
    · simp
    · rcases Int.units_eq_one_or u₂ with rfl | rfl
      · simp
      · rw [hmul]
        exact LinearEquiv.ext fun _ ↦ by simp [hm1, Matrix.mulVec_mulVec, antiDiagMat_mul_self]

/-- Ground twist-equivalence witness: `zunitsSwapAct` satisfies `IsTwistEquiv` and splits on `1`. -/
theorem isTwistEquiv_zunits :
    IsTwistEquiv (Units.map (Int.castRingHom ℂ).toMonoidHom) zunitsSwapAct ∧
      ¬ IsKerIrred (Units.map (Int.castRingHom ℂ).toMonoidHom) zunitsSwapAct := by
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
  have hD2 : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    exact (congrArg Matrix.diagonal
      (funext (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩))).trans Matrix.diagonal_one
  let P : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) := LinearEquiv.ofLinearMap D.mulVecLin D.mulVecLin
    (LinearMap.ext fun _ ↦ by simp [Matrix.mulVec_mulVec, hD2])
    (LinearMap.ext fun _ ↦ by simp [Matrix.mulVec_mulVec, hD2])
  have hm1 : (-1 : ℤˣ) ≠ 1 := by decide
  have htw : IsTwistEquiv (Units.map (Int.castRingHom ℂ).toMonoidHom) zunitsSwapAct :=
    ⟨P, fun u ↦ by
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact LinearMap.ext fun _ ↦ by simp [zunitsSwapAct]
      · exact LinearMap.ext fun _ ↦ funext (Fin.forall_fin_two.mpr
          ⟨by simp [P, D, zunitsSwapAct, hm1, antiDiagMat_apply, revIdx, Matrix.mulVec, dotProduct,
              Fin.sum_univ_two],
           by simp [P, D, zunitsSwapAct, hm1, antiDiagMat_apply, revIdx, Matrix.mulVec, dotProduct,
              Fin.sum_univ_two]⟩)⟩
  exact ⟨htw, not_kerIrred_of_twistEquiv (by decide) ⟨-1, by norm_num⟩ htw⟩

end NumberTheory.GaloisRepresentations.QuadraticBasePatching

end
