module

public import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
public import TauCeti.RingTheory.Polynomial.FactorDegrees

/-!
# Modular Factorization and Root Prime Sets for Integral Polynomials

For an integral polynomial $f \in \mathbb{Z}[X]$ and a height-one prime ideal
$\mathfrak{p} \in \mathrm{Spec}_{\neq 0}(\mathcal{O}_{\mathbb{Q}})$ with rational prime
$p = \mathrm{N}(\mathfrak{p})$, this module defines the modular factorization prime sets
$\mathcal{F}_f(\mu)$, the modular root prime set $\mathcal{R}_f$, and the finite set
$\mathcal{M}_d$ of positive integer partitions of $d$, together with their foundational
partition and root-membership APIs.

## Main declarations

- `Rat.HeightOneSpectrum.instFactPrimeNatGenerator`,
  `Rat.HeightOneSpectrum.instFactPrimeAbsNormAsIdeal`: `Fact` primality instances for the
  rational generator and absolute norm of a height-one prime of `𝓞 ℚ`.
- `Polynomial.factorDegreesPrimeSet`, `Polynomial.factorDegreesPrimeSet_def`,
  `Polynomial.mem_factorDegreesPrimeSet_iff`,
  `Polynomial.mem_factorDegreesPrimeSet_iff_natGenerator`,
  `Polynomial.disjoint_factorDegreesPrimeSet`,
  `Polynomial.pairwise_disjoint_factorDegreesPrimeSet`,
  `Polynomial.factorDegreesPrimeSet_zero_zero`, `Polynomial.factorDegreesPrimeSet_one_zero`,
  `Polynomial.setOf_irreducible_map_zmod_eq_factorDegreesPrimeSet`: the modular factorization
  prime set $\mathcal{F}_f(\mu)$ and its disjointness and irreducibility characterizations.
- `Polynomial.modRootPrimeSet`, `Polynomial.modRootPrimeSet_def`,
  `Polynomial.mem_modRootPrimeSet_iff`, `Polynomial.mem_modRootPrimeSet_iff_eval_eq_zero`,
  `Polynomial.mem_modRootPrimeSet_iff_eval₂_eq_zero`,
  `Polynomial.mem_modRootPrimeSet_iff_natGenerator`,
  `Polynomial.mem_modRootPrimeSet_iff_one_mem_factorDegrees`, `Polynomial.modRootPrimeSet_one`,
  `Polynomial.modRootPrimeSet_X_sub_intCast`,
  `Polynomial.modRootPrimeSet_eq_univ_of_exists_eval_eq_zero`,
  `Polynomial.exists_mem_and_notMem_modRootPrimeSet_X_sq_add_one`: the modular root prime set
  $\mathcal{R}_f$, evaluation characterizations, and the `X ^ 2 + 1` non-vacuity witness.
- `Polynomial.posSumMultisets`, `Polynomial.posSumMultisets_def`,
  `Polynomial.mem_posSumMultisets_iff`, `Polynomial.posSumMultisets_zero`,
  `Polynomial.posSumMultisets_one`, `Polynomial.factorDegrees_mem_posSumMultisets`,
  `Polynomial.factorDegreesPrimeSet_eq_empty_of_notMem_posSumMultisets`,
  `Polynomial.biUnion_factorDegreesPrimeSet_posSumMultisets`,
  `Polynomial.modRootPrimeSet_eq_biUnion_posSumMultisets`: the finite partition set
  $\mathcal{M}_d$ and the covering decompositions of
  $\mathrm{Spec}_{\neq 0}(\mathcal{O}_{\mathbb{Q}})$ and $\mathcal{R}_f$ for monic integral
  polynomials.
-/

public section

open scoped NumberField
open IsDedekindDomain (HeightOneSpectrum)

namespace Rat.HeightOneSpectrum

/-- The natural generator of a height-one prime of `𝓞 ℚ` is prime, packaged as a `Fact`. -/
instance instFactPrimeNatGenerator (𝔭 : HeightOneSpectrum (𝓞 ℚ)) :
    Fact (natGenerator 𝔭).Prime := ⟨prime_natGenerator 𝔭⟩

/-- The absolute norm of a height-one prime of `𝓞 ℚ` is prime, packaged as a `Fact`. -/
instance instFactPrimeAbsNormAsIdeal (𝔭 : HeightOneSpectrum (𝓞 ℚ)) :
    Fact (Ideal.absNorm 𝔭.asIdeal).Prime := ⟨(absNorm_asIdeal 𝔭).symm ▸ prime_natGenerator 𝔭⟩

end Rat.HeightOneSpectrum

namespace Polynomial

/-! ### Modular factorization prime sets -/

private theorem factorDegrees_congr_prime {f : ℤ[X]} {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (h : p = q) : f.factorDegrees p = f.factorDegrees q := by subst h; rfl

private theorem exists_isRoot_map_zmod_congr {f : ℤ[X]} {p q : ℕ} (h : p = q) :
    (∃ x : ZMod p, (f.map (Int.castRingHom (ZMod p))).IsRoot x) ↔
      ∃ x : ZMod q, (f.map (Int.castRingHom (ZMod q))).IsRoot x := by subst h; rfl

/-- The *modular factorization prime set* $\mathcal{F}_f(\mu)$ of an integral polynomial `f` at a
multiset `μ` of natural numbers: the set of nonzero prime ideals `𝔭` of `𝓞 ℚ` at whose rational
prime `p = N(𝔭)` the multiset of degrees of the normalized irreducible factors of `f mod p` in
`(ZMod p)[X]` equals `μ`. -/
def factorDegreesPrimeSet (f : ℤ[X]) (μ : Multiset ℕ) : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {𝔭 | f.factorDegrees (Ideal.absNorm 𝔭.asIdeal) = μ}

/-- Definitional unfolding of `Polynomial.factorDegreesPrimeSet`. -/
theorem factorDegreesPrimeSet_def (f : ℤ[X]) (μ : Multiset ℕ) :
    f.factorDegreesPrimeSet μ = {𝔭 | f.factorDegrees (Ideal.absNorm 𝔭.asIdeal) = μ} := by
  rw [factorDegreesPrimeSet]

/-- Membership criterion for `Polynomial.factorDegreesPrimeSet`. -/
@[simp, grind =]
theorem mem_factorDegreesPrimeSet_iff {f : ℤ[X]} {μ : Multiset ℕ} {𝔭 : HeightOneSpectrum (𝓞 ℚ)} :
    𝔭 ∈ f.factorDegreesPrimeSet μ ↔ f.factorDegrees (Ideal.absNorm 𝔭.asIdeal) = μ := by
  rw [factorDegreesPrimeSet_def, Set.mem_ofPred_eq]

/-- Characterization of `Polynomial.factorDegreesPrimeSet` via
`Rat.HeightOneSpectrum.natGenerator`. -/
theorem mem_factorDegreesPrimeSet_iff_natGenerator {f : ℤ[X]} {μ : Multiset ℕ}
    {𝔭 : HeightOneSpectrum (𝓞 ℚ)} :
    𝔭 ∈ f.factorDegreesPrimeSet μ ↔
      f.factorDegrees (Rat.HeightOneSpectrum.natGenerator 𝔭) = μ := by
  rw [mem_factorDegreesPrimeSet_iff,
    factorDegrees_congr_prime (Rat.HeightOneSpectrum.absNorm_asIdeal 𝔭)]

/-- Distinct factor-degree multisets cut out disjoint prime sets. -/
theorem disjoint_factorDegreesPrimeSet {f : ℤ[X]} {μ₁ μ₂ : Multiset ℕ} (h : μ₁ ≠ μ₂) :
    Disjoint (f.factorDegreesPrimeSet μ₁) (f.factorDegreesPrimeSet μ₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    h ((mem_factorDegreesPrimeSet_iff.mp h₁).symm.trans (mem_factorDegreesPrimeSet_iff.mp h₂))

/-- The modular factorization prime sets `f.factorDegreesPrimeSet μ` are pairwise disjoint in
`μ`. -/
theorem pairwise_disjoint_factorDegreesPrimeSet (f : ℤ[X]) :
    Pairwise (Function.onFun Disjoint f.factorDegreesPrimeSet) :=
  fun _ _ h ↦ disjoint_factorDegreesPrimeSet h

/-- The zero polynomial has empty factor-degree multiset modulo every prime. -/
@[simp]
theorem factorDegreesPrimeSet_zero_zero : (0 : ℤ[X]).factorDegreesPrimeSet 0 = Set.univ :=
  Set.eq_univ_of_forall fun 𝔭 ↦ by simp

/-- The constant polynomial `1` has empty factor-degree multiset modulo every prime. -/
@[simp]
theorem factorDegreesPrimeSet_one_zero : (1 : ℤ[X]).factorDegreesPrimeSet 0 = Set.univ :=
  Set.eq_univ_of_forall fun 𝔭 ↦ by simp

/-- For a monic integral polynomial `f`, the prime ideals where `f mod N(𝔭)` is irreducible are
precisely `f.factorDegreesPrimeSet {f.natDegree}`. -/
theorem setOf_irreducible_map_zmod_eq_factorDegreesPrimeSet {f : ℤ[X]} (hf : f.Monic) :
    {𝔭 : HeightOneSpectrum (𝓞 ℚ) |
      Irreducible (f.map (Int.castRingHom (ZMod (Ideal.absNorm 𝔭.asIdeal))))} =
      f.factorDegreesPrimeSet {f.natDegree} :=
  Set.ext fun 𝔭 ↦ (hf.factorDegrees_eq_singleton_iff_irreducible (Ideal.absNorm 𝔭.asIdeal)).symm

/-! ### Modular root prime sets -/

/-- The *modular root prime set* $\mathcal{R}_f$ of an integral polynomial `f`: the set of nonzero
prime ideals `𝔭` of `𝓞 ℚ` such that `f mod p` has at least one root in `ZMod p`, where
`p = N(𝔭)`. -/
def modRootPrimeSet (f : ℤ[X]) : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {𝔭 | ∃ x : ZMod (Ideal.absNorm 𝔭.asIdeal),
    (f.map (Int.castRingHom (ZMod (Ideal.absNorm 𝔭.asIdeal)))).IsRoot x}

/-- Definitional unfolding of `Polynomial.modRootPrimeSet`. -/
theorem modRootPrimeSet_def (f : ℤ[X]) :
    f.modRootPrimeSet = {𝔭 | ∃ x : ZMod (Ideal.absNorm 𝔭.asIdeal),
      (f.map (Int.castRingHom (ZMod (Ideal.absNorm 𝔭.asIdeal)))).IsRoot x} := by
  rw [modRootPrimeSet]

/-- Membership criterion for `Polynomial.modRootPrimeSet`. -/
@[simp, grind =]
theorem mem_modRootPrimeSet_iff {f : ℤ[X]} {𝔭 : HeightOneSpectrum (𝓞 ℚ)} :
    𝔭 ∈ f.modRootPrimeSet ↔ ∃ x : ZMod (Ideal.absNorm 𝔭.asIdeal),
      (f.map (Int.castRingHom (ZMod (Ideal.absNorm 𝔭.asIdeal)))).IsRoot x := by
  rw [modRootPrimeSet_def, Set.mem_ofPred_eq]

/-- Membership in `Polynomial.modRootPrimeSet` via polynomial evaluation over `ZMod N(𝔭)`. -/
theorem mem_modRootPrimeSet_iff_eval_eq_zero {f : ℤ[X]} {𝔭 : HeightOneSpectrum (𝓞 ℚ)} :
    𝔭 ∈ f.modRootPrimeSet ↔ ∃ x : ZMod (Ideal.absNorm 𝔭.asIdeal),
      (f.map (Int.castRingHom (ZMod (Ideal.absNorm 𝔭.asIdeal)))).eval x = 0 := by
  simp only [mem_modRootPrimeSet_iff, IsRoot.def]

/-- Membership in `Polynomial.modRootPrimeSet` via `Polynomial.eval₂`. -/
theorem mem_modRootPrimeSet_iff_eval₂_eq_zero {f : ℤ[X]} {𝔭 : HeightOneSpectrum (𝓞 ℚ)} :
    𝔭 ∈ f.modRootPrimeSet ↔ ∃ x : ZMod (Ideal.absNorm 𝔭.asIdeal),
      f.eval₂ (Int.castRingHom (ZMod (Ideal.absNorm 𝔭.asIdeal))) x = 0 := by
  simp only [mem_modRootPrimeSet_iff_eval_eq_zero, eval_map]

/-- Characterization of `Polynomial.modRootPrimeSet` via `Rat.HeightOneSpectrum.natGenerator`. -/
theorem mem_modRootPrimeSet_iff_natGenerator {f : ℤ[X]} {𝔭 : HeightOneSpectrum (𝓞 ℚ)} :
    𝔭 ∈ f.modRootPrimeSet ↔ ∃ x : ZMod (Rat.HeightOneSpectrum.natGenerator 𝔭),
      (f.map (Int.castRingHom (ZMod (Rat.HeightOneSpectrum.natGenerator 𝔭)))).IsRoot x :=
  mem_modRootPrimeSet_iff.trans
    (exists_isRoot_map_zmod_congr (Rat.HeightOneSpectrum.absNorm_asIdeal 𝔭))

/-- For a monic integral polynomial `f`, a prime `𝔭` lies in `f.modRootPrimeSet` if and only if
`1` occurs in `f.factorDegrees (Ideal.absNorm 𝔭.asIdeal)`. -/
theorem mem_modRootPrimeSet_iff_one_mem_factorDegrees {f : ℤ[X]} (hf : f.Monic)
    {𝔭 : HeightOneSpectrum (𝓞 ℚ)} :
    𝔭 ∈ f.modRootPrimeSet ↔ 1 ∈ f.factorDegrees (Ideal.absNorm 𝔭.asIdeal) := by
  set p := Ideal.absNorm 𝔭.asIdeal
  have hfₚ : f.map (Int.castRingHom (ZMod p)) ≠ 0 := (hf.map (Int.castRingHom (ZMod p))).ne_zero
  rw [mem_modRootPrimeSet_iff, mem_factorDegrees_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨X - C x, (Polynomial.mem_normalizedFactors_iff hfₚ).mpr
    ⟨irreducible_X_sub_C x, monic_X_sub_C x, dvd_iff_isRoot.mpr hx⟩, natDegree_X_sub_C x⟩, ?_⟩
  rintro ⟨q, hq, hdeg⟩
  obtain ⟨-, hqmon, hqdvd⟩ := (Polynomial.mem_normalizedFactors_iff hfₚ).mp hq
  refine ⟨-q.coeff 0, IsRoot.def.mpr <| eval_eq_zero_of_dvd_of_eval_eq_zero hqdvd ?_⟩
  conv_lhs => rw [hqmon.eq_X_add_C hdeg]
  simp

/-- The constant polynomial `1` has no modular root at any prime. -/
@[simp]
theorem modRootPrimeSet_one : (1 : ℤ[X]).modRootPrimeSet = ∅ := by ext; simp

/-- Every monic linear integral polynomial `X - a` has a modular root at every prime. -/
@[simp]
theorem modRootPrimeSet_X_sub_intCast (a : ℤ) :
    (X - (a : ℤ[X])).modRootPrimeSet = Set.univ := by
  ext 𝔭
  simp only [mem_modRootPrimeSet_iff, IsRoot.def, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_intCast, eval_sub, eval_X, eval_intCast, Set.mem_univ, iff_true]
  exact ⟨(a : ZMod (Ideal.absNorm 𝔭.asIdeal)), sub_self _⟩

/-- Every integral polynomial possessing an integer root has a modular root at every prime. -/
theorem modRootPrimeSet_eq_univ_of_exists_eval_eq_zero {f : ℤ[X]} (h : ∃ n : ℤ, f.eval n = 0) :
    f.modRootPrimeSet = Set.univ := by
  obtain ⟨n, hn⟩ := h
  refine Set.eq_univ_of_forall fun 𝔭 ↦ mem_modRootPrimeSet_iff_eval₂_eq_zero.mpr ?_
  exact ⟨Int.castRingHom (ZMod (Ideal.absNorm 𝔭.asIdeal)) n, by rw [eval₂_at_apply, hn, map_zero]⟩

/-- Non-vacuity and non-tautology witness on `X ^ 2 + 1 : ℤ[X]`: the prime above `2` belongs to
`modRootPrimeSet (X ^ 2 + 1)`, whereas the prime above `3` does not. -/
theorem exists_mem_and_notMem_modRootPrimeSet_X_sq_add_one :
    (∃ 𝔭, 𝔭 ∈ (X ^ 2 + 1 : ℤ[X]).modRootPrimeSet) ∧
      (∃ 𝔭, 𝔭 ∉ (X ^ 2 + 1 : ℤ[X]).modRootPrimeSet) := by
  obtain ⟨𝔭₂, h₂⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq Nat.prime_two
  obtain ⟨𝔭₃, h₃⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq Nat.prime_three
  refine ⟨⟨𝔭₂, ?_⟩, ⟨𝔭₃, ?_⟩⟩
  · rw [mem_modRootPrimeSet_iff, exists_isRoot_map_zmod_congr h₂]
    refine ⟨1, ?_⟩
    simp only [IsRoot.def, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_one,
      eval_add, eval_pow, eval_X, one_pow, eval_one]
    decide
  · rw [mem_modRootPrimeSet_iff, exists_isRoot_map_zmod_congr h₃]
    rintro ⟨x, hx⟩
    simp only [IsRoot.def, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one, eval_add, eval_pow, eval_X, eval_one] at hx
    revert x hx; decide

/-! ### Degree partitions and covering decompositions -/

/-- The finite set $\mathcal{M}_d$ of multisets of positive natural numbers whose sum equals
`d`. -/
def posSumMultisets (d : ℕ) : Finset (Multiset ℕ) :=
  (Finset.univ : Finset d.Partition).image Nat.Partition.parts

/-- Definitional unfolding of `Polynomial.posSumMultisets`. -/
theorem posSumMultisets_def (d : ℕ) :
    posSumMultisets d = (Finset.univ : Finset d.Partition).image Nat.Partition.parts := by
  rw [posSumMultisets]

/-- Membership criterion for `Polynomial.posSumMultisets`. -/
@[simp, grind =]
theorem mem_posSumMultisets_iff {d : ℕ} {μ : Multiset ℕ} :
    μ ∈ posSumMultisets d ↔ (∀ x ∈ μ, 0 < x) ∧ μ.sum = d := by
  rw [posSumMultisets_def, Finset.mem_image]
  exact ⟨fun ⟨p, _, hp⟩ ↦ hp ▸ ⟨fun _ hx ↦ p.parts_pos hx, p.parts_sum⟩,
    fun ⟨hpos, hsum⟩ ↦ ⟨⟨μ, fun hx ↦ hpos _ hx, hsum⟩, Finset.mem_univ _, rfl⟩⟩

/-- The unique partition of `0` into positive parts is the empty multiset. -/
@[simp]
theorem posSumMultisets_zero : posSumMultisets 0 = {0} := by
  ext μ; rw [mem_posSumMultisets_iff, Finset.mem_singleton]
  exact ⟨fun ⟨hpos, hsum⟩ ↦ Multiset.eq_zero_of_forall_notMem fun x hx ↦
    (hpos x hx).ne' (Multiset.sum_eq_zero_iff.mp hsum x hx), fun h ↦ h ▸ by simp⟩

/-- The unique partition of `1` into positive parts is `{1}`. -/
@[simp]
theorem posSumMultisets_one : posSumMultisets 1 = {{1}} := by
  ext μ; rw [mem_posSumMultisets_iff, Finset.mem_singleton]
  exact ⟨fun ⟨hpos, hsum⟩ ↦ (Nat.Partition.mk μ (fun hx ↦ hpos _ hx) hsum).partition_one_parts,
    fun h ↦ h ▸ by simp⟩

/-- For a monic integral polynomial `f`, its factor-degree multiset modulo any prime `p` belongs
to `posSumMultisets f.natDegree`. -/
theorem factorDegrees_mem_posSumMultisets {f : ℤ[X]} (hf : f.Monic) (p : ℕ) [Fact p.Prime] :
    f.factorDegrees p ∈ posSumMultisets f.natDegree :=
  mem_posSumMultisets_iff.mpr ⟨fun _ hx ↦ pos_of_mem_factorDegrees hx, hf.sum_factorDegrees p⟩

/-- For a monic integral polynomial `f`, `f.factorDegreesPrimeSet μ` is empty whenever
`μ ∉ posSumMultisets f.natDegree`. -/
theorem factorDegreesPrimeSet_eq_empty_of_notMem_posSumMultisets {f : ℤ[X]} (hf : f.Monic)
    {μ : Multiset ℕ} (hμ : μ ∉ posSumMultisets f.natDegree) : f.factorDegreesPrimeSet μ = ∅ :=
  Set.eq_empty_of_forall_notMem fun 𝔭 h𝔭 ↦ hμ <|
    mem_factorDegreesPrimeSet_iff.mp h𝔭 ▸
      factorDegrees_mem_posSumMultisets hf (Ideal.absNorm 𝔭.asIdeal)

/-- For a monic integral polynomial `f`, the sets `f.factorDegreesPrimeSet μ` for
`μ ∈ posSumMultisets f.natDegree` cover the entire prime spectrum of `𝓞 ℚ`. -/
theorem biUnion_factorDegreesPrimeSet_posSumMultisets {f : ℤ[X]} (hf : f.Monic) :
    (⋃ μ ∈ posSumMultisets f.natDegree, f.factorDegreesPrimeSet μ) = Set.univ :=
  Set.eq_univ_of_forall fun 𝔭 ↦ Set.mem_iUnion₂.mpr
    ⟨_, factorDegrees_mem_posSumMultisets hf (Ideal.absNorm 𝔭.asIdeal), by simp⟩

/-- For a monic integral polynomial `f`, `f.modRootPrimeSet` is the finite disjoint union of
`f.factorDegreesPrimeSet μ` over `μ ∈ posSumMultisets f.natDegree` containing `1`. -/
theorem modRootPrimeSet_eq_biUnion_posSumMultisets {f : ℤ[X]} (hf : f.Monic) :
    f.modRootPrimeSet =
      ⋃ μ ∈ (posSumMultisets f.natDegree).filter (1 ∈ ·), f.factorDegreesPrimeSet μ := by
  ext 𝔭
  simp only [mem_modRootPrimeSet_iff_one_mem_factorDegrees hf, Set.mem_iUnion, Finset.mem_filter,
    mem_factorDegreesPrimeSet_iff]
  exact ⟨fun h1 ↦ ⟨_, ⟨factorDegrees_mem_posSumMultisets hf _, h1⟩, rfl⟩,
    fun ⟨_, ⟨_, h1⟩, hμ⟩ ↦ hμ ▸ h1⟩

end Polynomial
