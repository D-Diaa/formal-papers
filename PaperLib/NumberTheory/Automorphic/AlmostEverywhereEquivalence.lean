module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.NumberField.DirichletDensity
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.NaturalDensity
public import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev

/-!
# Almost-Everywhere Satake Equivalence and Isobaric Strong Multiplicity One

Following H. Jacquet and J. A. Shalika (1981), Theorem 4.4, D. Ramakrishnan (2015), and L. Clozel
(1990), we formalize over any number field `E`:
1. **Local Satake multiset and Euler-polynomial rigidity** (`SatakeAssignment`, `isobaricAdd`,
   `isobaricSum`, `dualConjugate`, `charPoly`, `eulerPoly`, `IsWellFormedSatake`,
   `IsTemperedUnitarySatake`, `exists_global_satakeTrace_bound`).
2. **Rankin–Selberg Dirichlet sums and density-zero excision** (`rankinSelbergPrimeSumOutside`,
   `rankinSelbergPoleRatioOutside`, `tendsto_rankinSelbergPoleRatioOutside_sub_empty`).
3. **Jacquet–Shalika strong multiplicity one**
   (`jacquet_shalika_strong_mult_one_of_dirichletDensity_zero`,
   `jacquet_shalika_strong_mult_one_of_naturalDensity_zero`,
   `global_satake_and_eulerPoly_eq_of_traceEquivalentOutside`).
4. **Unconditional ground families and sharpness over `ℚ`** (`quadraticArtinFamily`,
   `hexagonalRankTwoFamily`, `unitaryRankThreeFamily`, `positive_density_non_uniqueness`,
   `single_prime_first_trace_non_identifiability_rank_two`).
-/

@[expose] public section

open Filter IsDedekindDomain
open scoped NumberField Topology

namespace Automorphic.IsobaricRigidity

/-- Pure-data unramified Satake parameter assignment of nominal rank `rank` over a number field `E`,
recording a finite ramified locus `ramifiedSet` and the unramified Satake multiset at each prime
ideal of `𝓞 E`. -/
structure SatakeAssignment (E : Type*) [Field E] [NumberField E] where
  /-- Nominal general-linear rank `n` of the automorphic Satake family. -/
  rank : ℕ
  /-- Finite set of height-one prime ideals at which the representation may ramify. -/
  ramifiedSet : Finset (HeightOneSpectrum (𝓞 E))
  /-- Multiset of complex Satake parameters attached to each prime ideal of `𝓞 E`. -/
  satakeMultiset : HeightOneSpectrum (𝓞 E) → Multiset ℂ
/-- Closed ground producer of general rank `2` over `ℚ` with distinct unitary Satake parameters
`{1, -1}` at every prime ideal. -/
noncomputable def rankTwoDihedralAssignment : SatakeAssignment ℚ where
  rank := 2
  ramifiedSet := ∅
  satakeMultiset := fun _ ↦ {(1 : ℂ), (-1 : ℂ)}
/-- Closed ground producer of general rank `3` over `ℚ` with distinct unitary conjugate-self-dual
Satake parameters `{1, i, -i}` at every prime ideal. -/
noncomputable def rankThreeUnitaryAssignment : SatakeAssignment ℚ where
  rank := 3
  ramifiedSet := ∅
  satakeMultiset := fun _ ↦ {(1 : ℂ), Complex.I, -Complex.I}

namespace SatakeAssignment

/-- Empty rank-zero identity element for finite isobaric direct sums. -/
def zeroRank (E : Type*) [Field E] [NumberField E] : SatakeAssignment E where
  rank := 0
  ramifiedSet := ∅
  satakeMultiset := fun _ ↦ 0

variable {E : Type*} [Field E] [NumberField E]

/-- Binary isobaric direct sum `π₁ ⊞ π₂`, adding ranks, taking the union of ramified prime sets,
and adding Satake parameter multisets prime by prime. -/
noncomputable def isobaricAdd (π₁ π₂ : SatakeAssignment E) : SatakeAssignment E where
  rank := π₁.rank + π₂.rank
  ramifiedSet := by
    classical
    exact π₁.ramifiedSet ∪ π₂.ramifiedSet
  satakeMultiset := fun 𝔭 ↦ π₁.satakeMultiset 𝔭 + π₂.satakeMultiset 𝔭
/-- General-length isobaric direct sum `⊞_{a ∈ L} π_a` of a finite list of Satake assignments. -/
noncomputable def isobaricSum (L : List (SatakeAssignment E)) : SatakeAssignment E :=
  L.foldr isobaricAdd (zeroRank E)
/-- Unitary dual-conjugate Satake assignment applying complex conjugation `star` to each Satake
eigenvalue. -/
noncomputable def dualConjugate (π : SatakeAssignment E) : SatakeAssignment E where
  rank := π.rank
  ramifiedSet := π.ramifiedSet
  satakeMultiset := fun 𝔭 ↦ (π.satakeMultiset 𝔭).map star
/-- The `k`-th Adams power-sum Satake trace `∑_{α ∈ A_𝔭} α^k` at a prime ideal `𝔭`. -/
noncomputable def powerTrace (π : SatakeAssignment E) (k : ℕ)
    (𝔭 : HeightOneSpectrum (𝓞 E)) : ℂ :=
  ((π.satakeMultiset 𝔭).map (· ^ k)).sum
/-- First-power unramified Satake trace `∑_{α ∈ A_𝔭} α` at a prime ideal `𝔭`. -/
noncomputable def satakeTrace (π : SatakeAssignment E) (𝔭 : HeightOneSpectrum (𝓞 E)) : ℂ :=
  π.powerTrace 1 𝔭
/-- Monic Frobenius-Satake characteristic polynomial `∏_{α ∈ A_𝔭} (X - α)` at `𝔭`. -/
noncomputable def charPoly (π : SatakeAssignment E) (𝔭 : HeightOneSpectrum (𝓞 E)) :
    Polynomial ℂ :=
  ((π.satakeMultiset 𝔭).map (fun α ↦ Polynomial.X - Polynomial.C α)).prod
/-- Local reciprocal Euler polynomial `∏_{α ∈ A_𝔭} (1 - α X)` at `𝔭`. -/
noncomputable def eulerPoly (π : SatakeAssignment E) (𝔭 : HeightOneSpectrum (𝓞 E)) :
    Polynomial ℂ :=
  ((π.satakeMultiset 𝔭).map (fun α ↦ 1 - Polynomial.C α * Polynomial.X)).prod

end SatakeAssignment

/-- Unbundled well-formedness predicate asserting positive rank and nonvanishing Satake parameters
of cardinality `rank` outside `ramifiedSet`. -/
def IsWellFormedSatake {E : Type*} [Field E] [NumberField E] (π : SatakeAssignment E) : Prop :=
  1 ≤ π.rank ∧
    (∀ 𝔭, 𝔭 ∉ π.ramifiedSet → (π.satakeMultiset 𝔭).card = π.rank) ∧
    (∀ 𝔭, 𝔭 ∉ π.ramifiedSet → ∀ α ∈ π.satakeMultiset 𝔭, α ≠ 0)
/-- Unbundled Ramanujan-tempered unitarity predicate requiring unit-modulus Satake parameters
outside `ramifiedSet`. -/
def IsTemperedUnitarySatake {E : Type*} [Field E] [NumberField E]
    (π : SatakeAssignment E) : Prop :=
  IsWellFormedSatake π ∧ ∀ 𝔭, 𝔭 ∉ π.ramifiedSet → ∀ α ∈ π.satakeMultiset 𝔭, ‖α‖ = 1
/-- Prime-level Rankin-Selberg Dirichlet series `∑_{𝔭 ∉ S} τ_{π₁}(𝔭) conj(τ_{π₂}(𝔭)) N(𝔭)^{-s}`
away from an exceptional prime set `S`. -/
noncomputable def rankinSelbergPrimeSumOutside {E : Type*} [Field E] [NumberField E]
    (π₁ π₂ : SatakeAssignment E) (S : Set (HeightOneSpectrum (𝓞 E))) (s : ℝ) : ℂ := by
  classical
  exact ∑' 𝔭 : HeightOneSpectrum (𝓞 E),
    if 𝔭 ∈ S then 0
    else π₁.satakeTrace 𝔭 * star (π₂.satakeTrace 𝔭) *
      (((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s) : ℝ) : ℂ)
/-- Normalized Rankin-Selberg pole-residue ratio at `s > 1` relative to `P_E(s) = ∑_𝔭 N(𝔭)^{-s}`. -/
noncomputable def rankinSelbergPoleRatioOutside {E : Type*} [Field E] [NumberField E]
    (π₁ π₂ : SatakeAssignment E) (S : Set (HeightOneSpectrum (𝓞 E))) (s : ℝ) : ℂ :=
  rankinSelbergPrimeSumOutside π₁ π₂ S s /
    ((NumberField.Set.primeIdealZetaSum (K := E) Set.univ s : ℝ) : ℂ)
/-- Unbundled Jacquet-Shalika cuspidal Rankin-Selberg hypothesis on an indexed family of unitary
cuspidal constituents over `E`. -/
def IsJacquetShalikaCuspidalFamily {E : Type*} [Field E] [NumberField E] {ι : Type*}
    (π : ι → SatakeAssignment E) : Prop := by
  classical
  exact (∀ i, IsWellFormedSatake (π i)) ∧
    (∀ i, ∃ B : ℝ, 0 ≤ B ∧ ∀ 𝔭, 𝔭 ∉ (π i).ramifiedSet → ‖(π i).satakeTrace 𝔭‖ ≤ B) ∧
    (∀ i j, Tendsto (rankinSelbergPoleRatioOutside (π i) (π j) ∅)
      (𝓝[>] (1 : ℝ)) (𝓝 (if i = j then (1 : ℂ) else 0)))
/-- Almost-everywhere Satake equivalence outside `S` and the finite ramified loci. -/
def SatakeEquivalentOutside {E : Type*} [Field E] [NumberField E]
    (π₁ π₂ : SatakeAssignment E) (S : Set (HeightOneSpectrum (𝓞 E))) : Prop :=
  ∀ 𝔭, 𝔭 ∉ S → 𝔭 ∉ π₁.ramifiedSet → 𝔭 ∉ π₂.ramifiedSet →
    π₁.satakeMultiset 𝔭 = π₂.satakeMultiset 𝔭
/-- Almost-everywhere first-power Satake trace equality outside `S` and ramified loci. -/
def TraceEquivalentOutside {E : Type*} [Field E] [NumberField E]
    (π₁ π₂ : SatakeAssignment E) (S : Set (HeightOneSpectrum (𝓞 E))) : Prop :=
  ∀ 𝔭, 𝔭 ∉ S → 𝔭 ∉ π₁.ramifiedSet → 𝔭 ∉ π₂.ramifiedSet →
    π₁.satakeTrace 𝔭 = π₂.satakeTrace 𝔭

/-! ### Part 1: Local Satake Multisets, Isobaric Direct Sums, and Euler Polynomial Rigidity -/

/-- Unfolding Satake multiset of `rankTwoDihedralAssignment` (`n = 2`, `{1, -1}`). -/
@[scoped simp] theorem rankTwoDihedralAssignment_satakeMultiset (𝔭 : HeightOneSpectrum (𝓞 ℚ)) :
    rankTwoDihedralAssignment.satakeMultiset 𝔭 = {(1 : ℂ), (-1 : ℂ)} := rfl
/-- Unfolding Satake multiset of `rankThreeUnitaryAssignment` (`n = 3`, `{1, i, -i}`). -/
@[scoped simp] theorem rankThreeUnitaryAssignment_satakeMultiset (𝔭 : HeightOneSpectrum (𝓞 ℚ)) :
    rankThreeUnitaryAssignment.satakeMultiset 𝔭 = {(1 : ℂ), Complex.I, -Complex.I} := rfl

namespace SatakeAssignment

variable {E : Type*} [Field E] [NumberField E]

/-- Extensionality for `SatakeAssignment` via rank, ramified locus, and primewise multiset. -/
theorem ext {π₁ π₂ : SatakeAssignment E} (hr : π₁.rank = π₂.rank)
    (hram : π₁.ramifiedSet = π₂.ramifiedSet)
    (hm : π₁.satakeMultiset = π₂.satakeMultiset) : π₁ = π₂ :=
  match π₁, π₂, hr, hram, hm with
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl
/-- Rank of `π₁.isobaricAdd π₂` is the sum of ranks. -/
@[scoped simp] theorem isobaricAdd_rank (π₁ π₂ : SatakeAssignment E) :
    (π₁.isobaricAdd π₂).rank = π₁.rank + π₂.rank := rfl
/-- Membership in `(π₁.isobaricAdd π₂).ramifiedSet` is the disjunction of memberships. -/
@[scoped simp] theorem mem_isobaricAdd_ramifiedSet_iff (π₁ π₂ : SatakeAssignment E)
    (𝔭 : HeightOneSpectrum (𝓞 E)) :
    𝔭 ∈ (π₁.isobaricAdd π₂).ramifiedSet ↔ 𝔭 ∈ π₁.ramifiedSet ∨ 𝔭 ∈ π₂.ramifiedSet := by
  classical
  simp [isobaricAdd]
/-- Satake multiset of `π₁.isobaricAdd π₂` is the multiset sum at `𝔭`. -/
@[scoped simp] theorem isobaricAdd_satakeMultiset (π₁ π₂ : SatakeAssignment E)
    (𝔭 : HeightOneSpectrum (𝓞 E)) :
    (π₁.isobaricAdd π₂).satakeMultiset 𝔭 = π₁.satakeMultiset 𝔭 + π₂.satakeMultiset 𝔭 := rfl
/-- Right identity law for `isobaricAdd` with `zeroRank`. -/
@[scoped simp] theorem isobaricAdd_zeroRank (π : SatakeAssignment E) :
    π.isobaricAdd (zeroRank E) = π := by
  refine ext (Nat.add_zero π.rank) ?_ (funext fun 𝔭 ↦ add_zero (π.satakeMultiset 𝔭))
  ext 𝔭
  simp [zeroRank]
/-- Left identity law for `isobaricAdd` with `zeroRank`. -/
@[scoped simp] theorem zeroRank_isobaricAdd (π : SatakeAssignment E) :
    (zeroRank E).isobaricAdd π = π := by
  refine ext (Nat.zero_add π.rank) ?_ (funext fun 𝔭 ↦ zero_add (π.satakeMultiset 𝔭))
  ext 𝔭
  simp [zeroRank]
/-- Commutativity of binary isobaric direct sum. -/
theorem isobaricAdd_comm (π₁ π₂ : SatakeAssignment E) :
    π₁.isobaricAdd π₂ = π₂.isobaricAdd π₁ := by
  refine ext (Nat.add_comm π₁.rank π₂.rank) ?_
    (funext fun 𝔭 ↦ add_comm (π₁.satakeMultiset 𝔭) (π₂.satakeMultiset 𝔭))
  ext 𝔭
  simp [or_comm]
/-- Associativity of binary isobaric direct sum. -/
theorem isobaricAdd_assoc (π₁ π₂ π₃ : SatakeAssignment E) :
    (π₁.isobaricAdd π₂).isobaricAdd π₃ = π₁.isobaricAdd (π₂.isobaricAdd π₃) := by
  refine ext (Nat.add_assoc π₁.rank π₂.rank π₃.rank) ?_
    (funext fun 𝔭 ↦
      add_assoc (π₁.satakeMultiset 𝔭) (π₂.satakeMultiset 𝔭) (π₃.satakeMultiset 𝔭))
  ext 𝔭
  simp [or_assoc]
/-- Left-commutativity of binary isobaric direct sum. -/
theorem isobaricAdd_left_comm (π₁ π₂ π₃ : SatakeAssignment E) :
    π₁.isobaricAdd (π₂.isobaricAdd π₃) = π₂.isobaricAdd (π₁.isobaricAdd π₃) := by
  rw [← isobaricAdd_assoc, isobaricAdd_comm π₁ π₂, isobaricAdd_assoc]
/-- Isobaric sum of the empty list is `zeroRank`. -/
@[scoped simp] theorem isobaricSum_nil :
    isobaricSum ([] : List (SatakeAssignment E)) = zeroRank E := rfl
/-- Isobaric sum of a cons list splits via `isobaricAdd`. -/
@[scoped simp] theorem isobaricSum_cons (π : SatakeAssignment E) (L : List (SatakeAssignment E)) :
    isobaricSum (π :: L) = π.isobaricAdd (isobaricSum L) := rfl
/-- Isobaric sum of a singleton list `[π]` equals `π`. -/
@[scoped simp] theorem isobaricSum_singleton (π : SatakeAssignment E) : isobaricSum [π] = π := by
  rw [isobaricSum_cons, isobaricSum_nil, isobaricAdd_zeroRank]
/-- Isobaric sum distributes over list concatenation `++`. -/
@[scoped simp] theorem isobaricSum_append (L₁ L₂ : List (SatakeAssignment E)) :
    isobaricSum (L₁ ++ L₂) = (isobaricSum L₁).isobaricAdd (isobaricSum L₂) := by
  induction L₁ with
  | nil => rw [List.nil_append, isobaricSum_nil, zeroRank_isobaricAdd]
  | cons _ _ ih => rw [List.cons_append, isobaricSum_cons, isobaricSum_cons, ih, isobaricAdd_assoc]
/-- Rank of `isobaricSum L` is the sum of constituent ranks. -/
@[scoped simp] theorem isobaricSum_rank (L : List (SatakeAssignment E)) :
    (isobaricSum L).rank = (L.map rank).sum := by
  induction L with
  | nil => rfl
  | cons _ _ ih => rw [isobaricSum_cons, isobaricAdd_rank, List.map_cons, List.sum_cons, ih]
/-- Satake multiset of `isobaricSum L` at `𝔭` is the sum of constituent Satake multisets. -/
@[scoped simp] theorem isobaricSum_satakeMultiset (L : List (SatakeAssignment E))
    (𝔭 : HeightOneSpectrum (𝓞 E)) :
    (isobaricSum L).satakeMultiset 𝔭 = (L.map fun π ↦ π.satakeMultiset 𝔭).sum := by
  induction L with
  | nil => rfl
  | cons _ _ ih =>
      rw [isobaricSum_cons, isobaricAdd_satakeMultiset, List.map_cons, List.sum_cons, ih]
/-- Satake multiset of `π.dualConjugate` applies complex conjugation `star`. -/
@[scoped simp] theorem dualConjugate_satakeMultiset (π : SatakeAssignment E)
    (𝔭 : HeightOneSpectrum (𝓞 E)) :
    π.dualConjugate.satakeMultiset 𝔭 = (π.satakeMultiset 𝔭).map star := rfl
/-- Unitary dual conjugation is an involution. -/
@[scoped simp] theorem dualConjugate_dualConjugate (π : SatakeAssignment E) :
    π.dualConjugate.dualConjugate = π :=
  ext rfl rfl (funext fun 𝔭 ↦ by simp [Multiset.map_map])
/-- Dual conjugation distributes over binary isobaric direct sum. -/
@[scoped simp] theorem dualConjugate_isobaricAdd (π₁ π₂ : SatakeAssignment E) :
    (π₁.isobaricAdd π₂).dualConjugate = π₁.dualConjugate.isobaricAdd π₂.dualConjugate :=
  ext rfl rfl (funext fun 𝔭 ↦ Multiset.map_add star (π₁.satakeMultiset 𝔭) (π₂.satakeMultiset 𝔭))
/-- Dual conjugation distributes over finite list isobaric direct sums. -/
@[scoped simp] theorem dualConjugate_isobaricSum (L : List (SatakeAssignment E)) :
    (isobaricSum L).dualConjugate = isobaricSum (L.map dualConjugate) := by
  induction L with
  | nil => exact ext rfl rfl rfl
  | cons _ _ ih =>
      rw [List.map_cons, isobaricSum_cons, isobaricSum_cons, dualConjugate_isobaricAdd, ih]
/-- First-power Satake trace equals the sum of the Satake multiset at `𝔭`. -/
theorem satakeTrace_eq_sum (π : SatakeAssignment E) (𝔭 : HeightOneSpectrum (𝓞 E)) :
    π.satakeTrace 𝔭 = (π.satakeMultiset 𝔭).sum := by simp [satakeTrace, powerTrace]
/-- First-power Satake trace of `zeroRank` vanishes at every prime ideal. -/
@[scoped simp] theorem satakeTrace_zeroRank (𝔭 : HeightOneSpectrum (𝓞 E)) :
    (zeroRank E).satakeTrace 𝔭 = 0 := rfl
/-- Adams `k`-th power trace is additive across `isobaricAdd`. -/
@[scoped simp] theorem powerTrace_isobaricAdd (π₁ π₂ : SatakeAssignment E) (k : ℕ)
    (𝔭 : HeightOneSpectrum (𝓞 E)) :
    (π₁.isobaricAdd π₂).powerTrace k 𝔭 = π₁.powerTrace k 𝔭 + π₂.powerTrace k 𝔭 := by
  simp [powerTrace, Multiset.map_add, Multiset.sum_add]
/-- First-power Satake trace is additive across `isobaricAdd`. -/
@[scoped simp] theorem satakeTrace_isobaricAdd (π₁ π₂ : SatakeAssignment E)
    (𝔭 : HeightOneSpectrum (𝓞 E)) :
    (π₁.isobaricAdd π₂).satakeTrace 𝔭 = π₁.satakeTrace 𝔭 + π₂.satakeTrace 𝔭 :=
  powerTrace_isobaricAdd π₁ π₂ 1 𝔭
/-- Adams `k`-th power trace of `isobaricSum L` is the sum of constituent power traces. -/
@[scoped simp] theorem powerTrace_isobaricSum (L : List (SatakeAssignment E)) (k : ℕ)
    (𝔭 : HeightOneSpectrum (𝓞 E)) :
    (isobaricSum L).powerTrace k 𝔭 = (L.map fun π ↦ π.powerTrace k 𝔭).sum := by
  induction L with
  | nil => rfl
  | cons _ _ ih =>
      rw [isobaricSum_cons, powerTrace_isobaricAdd, List.map_cons, List.sum_cons, ih]
/-- First-power Satake trace of `isobaricSum L` is the sum of constituent Satake traces. -/
@[scoped simp] theorem satakeTrace_isobaricSum (L : List (SatakeAssignment E))
    (𝔭 : HeightOneSpectrum (𝓞 E)) :
    (isobaricSum L).satakeTrace 𝔭 = (L.map fun π ↦ π.satakeTrace 𝔭).sum :=
  powerTrace_isobaricSum L 1 𝔭
/-- Adams `k`-th power trace of `π.dualConjugate` is `star (π.powerTrace k 𝔭)`. -/
@[scoped simp] theorem powerTrace_dualConjugate (π : SatakeAssignment E) (k : ℕ)
    (𝔭 : HeightOneSpectrum (𝓞 E)) :
    π.dualConjugate.powerTrace k 𝔭 = star (π.powerTrace k 𝔭) := by
  unfold powerTrace dualConjugate
  dsimp only
  induction π.satakeMultiset 𝔭 using Multiset.induction_on with
  | empty => simp
  | cons _ _ ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih, star_add, star_pow]
/-- First-power Satake trace of `π.dualConjugate` is `star (π.satakeTrace 𝔭)`. -/
@[scoped simp] theorem satakeTrace_dualConjugate (π : SatakeAssignment E)
    (𝔭 : HeightOneSpectrum (𝓞 E)) :
    π.dualConjugate.satakeTrace 𝔭 = star (π.satakeTrace 𝔭) :=
  powerTrace_dualConjugate π 1 𝔭
/-- Characteristic polynomial is multiplicative across `isobaricAdd`. -/
@[scoped simp] theorem charPoly_isobaricAdd (π₁ π₂ : SatakeAssignment E)
    (𝔭 : HeightOneSpectrum (𝓞 E)) :
    (π₁.isobaricAdd π₂).charPoly 𝔭 = π₁.charPoly 𝔭 * π₂.charPoly 𝔭 := by
  simp [charPoly, Multiset.map_add, Multiset.prod_add]
/-- Characteristic polynomial of `isobaricSum L` is the product of constituent polynomials. -/
@[scoped simp] theorem charPoly_isobaricSum (L : List (SatakeAssignment E))
    (𝔭 : HeightOneSpectrum (𝓞 E)) :
    (isobaricSum L).charPoly 𝔭 = (L.map fun π ↦ π.charPoly 𝔭).prod := by
  induction L with
  | nil => rfl
  | cons _ _ ih => rw [isobaricSum_cons, charPoly_isobaricAdd, List.map_cons, List.prod_cons, ih]
/-- Local reciprocal Euler polynomial is multiplicative across `isobaricAdd`. -/
@[scoped simp] theorem eulerPoly_isobaricAdd (π₁ π₂ : SatakeAssignment E)
    (𝔭 : HeightOneSpectrum (𝓞 E)) :
    (π₁.isobaricAdd π₂).eulerPoly 𝔭 = π₁.eulerPoly 𝔭 * π₂.eulerPoly 𝔭 := by
  simp [eulerPoly, Multiset.map_add, Multiset.prod_add]
/-- Local reciprocal Euler polynomial of `isobaricSum L` is the product of constituent factors. -/
@[scoped simp] theorem eulerPoly_isobaricSum (L : List (SatakeAssignment E))
    (𝔭 : HeightOneSpectrum (𝓞 E)) :
    (isobaricSum L).eulerPoly 𝔭 = (L.map fun π ↦ π.eulerPoly 𝔭).prod := by
  induction L with
  | nil => rfl
  | cons _ _ ih => rw [isobaricSum_cons, eulerPoly_isobaricAdd, List.map_cons, List.prod_cons, ih]
/-- Constant term `(π.eulerPoly 𝔭).eval 0` of any local Euler polynomial equals `1`. -/
@[scoped simp] theorem eval_zero_eulerPoly (π : SatakeAssignment E) (𝔭 : HeightOneSpectrum (𝓞 E)) :
    (π.eulerPoly 𝔭).eval 0 = 1 := by
  unfold eulerPoly
  induction π.satakeMultiset 𝔭 using Multiset.induction_on with
  | empty => simp
  | cons _ _ ih => simp [ih]
/-- Roots of `π.charPoly 𝔭` recover `π.satakeMultiset 𝔭` with multiplicities. -/
@[scoped simp] theorem roots_charPoly (π : SatakeAssignment E) (𝔭 : HeightOneSpectrum (𝓞 E)) :
    (π.charPoly 𝔭).roots = π.satakeMultiset 𝔭 :=
  Polynomial.roots_multiset_prod_X_sub_C (π.satakeMultiset 𝔭)
/-- Equality of `charPoly` at `𝔭` is equivalent to equality of `satakeMultiset` at `𝔭`. -/
theorem charPoly_eq_iff_satakeMultiset_eq (π₁ π₂ : SatakeAssignment E)
    (𝔭 : HeightOneSpectrum (𝓞 E)) :
    π₁.charPoly 𝔭 = π₂.charPoly 𝔭 ↔ π₁.satakeMultiset 𝔭 = π₂.satakeMultiset 𝔭 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp only [charPoly, h]⟩
  rw [← roots_charPoly π₁ 𝔭, ← roots_charPoly π₂ 𝔭, h]
private theorem multiset_prod_eulerFactor_ne_zero (M : Multiset ℂ) :
    ((M.map fun α ↦ (1 : Polynomial ℂ) - Polynomial.C α * Polynomial.X).prod) ≠ 0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons α _ ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      refine mul_ne_zero (fun hlin ↦ ?_) ih
      have heval := congrArg (Polynomial.eval 0) hlin
      simp at heval
private theorem roots_multiset_prod_eulerFactor {M : Multiset ℂ} (hM : ∀ α ∈ M, α ≠ 0) :
    ((M.map fun α ↦ (1 : Polynomial ℂ) - Polynomial.C α * Polynomial.X).prod).roots =
      M.map Inv.inv := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons α s ih =>
      have hα : α ≠ 0 := hM α (Multiset.mem_cons_self α s)
      have hlin_ne : ((1 : Polynomial ℂ) - Polynomial.C α * Polynomial.X) ≠ 0 := fun hzero ↦ by
        have heval := congrArg (Polynomial.eval 0) hzero
        simp at heval
      have hprod : Polynomial.C (-α) * Polynomial.C α⁻¹ = -1 := by
        rw [← Polynomial.C_mul, neg_mul, mul_inv_cancel₀ hα, map_neg, map_one]
      have hfac : (1 : Polynomial ℂ) - Polynomial.C α * Polynomial.X =
          Polynomial.C (-α) * (Polynomial.X - Polynomial.C α⁻¹) := by
        rw [mul_sub, hprod, map_neg]
        ring
      rw [Multiset.map_cons, Multiset.prod_cons,
        Polynomial.roots_mul (mul_ne_zero hlin_ne (multiset_prod_eulerFactor_ne_zero s)),
        ih (fun β hβ ↦ hM β (Multiset.mem_cons_of_mem hβ)), hfac,
        Polynomial.roots_C_mul _ (neg_ne_zero.mpr hα), Polynomial.roots_X_sub_C,
        Multiset.map_cons, Multiset.singleton_add]
/-- Roots of `π.eulerPoly 𝔭` equal `(π.satakeMultiset 𝔭).map Inv.inv` for nonzero parameters. -/
theorem roots_eulerPoly_of_forall_ne_zero {π : SatakeAssignment E}
    {𝔭 : HeightOneSpectrum (𝓞 E)} (h : ∀ α ∈ π.satakeMultiset 𝔭, α ≠ 0) :
    (π.eulerPoly 𝔭).roots = (π.satakeMultiset 𝔭).map Inv.inv :=
  roots_multiset_prod_eulerFactor h
/-- Local Euler polynomial rigidity: for nonvanishing Satake multisets, `eulerPoly` determines
`satakeMultiset` with multiplicities. -/
theorem eulerPoly_eq_iff_satakeMultiset_eq {π₁ π₂ : SatakeAssignment E}
    {𝔭 : HeightOneSpectrum (𝓞 E)}
    (h₁ : ∀ α ∈ π₁.satakeMultiset 𝔭, α ≠ 0) (h₂ : ∀ α ∈ π₂.satakeMultiset 𝔭, α ≠ 0) :
    π₁.eulerPoly 𝔭 = π₂.eulerPoly 𝔭 ↔ π₁.satakeMultiset 𝔭 = π₂.satakeMultiset 𝔭 := by
  refine ⟨fun heq ↦ ?_, fun hm ↦ by simp only [eulerPoly, hm]⟩
  have hroots : (π₁.eulerPoly 𝔭).roots = (π₂.eulerPoly 𝔭).roots := congrArg Polynomial.roots heq
  rw [roots_eulerPoly_of_forall_ne_zero h₁, roots_eulerPoly_of_forall_ne_zero h₂] at hroots
  exact Multiset.map_injective inv_injective hroots

end SatakeAssignment

open scoped SatakeAssignment

/-! ### Permutation Invariance, Ramified-Set Characterization, and Well-Formedness Closure -/

/-- Permuting a list of Satake assignments leaves `SatakeAssignment.isobaricSum` unchanged. -/
theorem isobaricSum_eq_of_perm {E : Type*} [Field E] [NumberField E]
    {L₁ L₂ : List (SatakeAssignment E)} (hp : L₁.Perm L₂) :
    SatakeAssignment.isobaricSum L₁ = SatakeAssignment.isobaricSum L₂ := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp only [SatakeAssignment.isobaricSum_cons, ih]
  | swap _ _ _ =>
      simp only [SatakeAssignment.isobaricSum_cons, SatakeAssignment.isobaricAdd_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
/-- Permuting `L₁` preserves `(SatakeAssignment.isobaricSum L₁).satakeMultiset 𝔭`. -/
theorem satakeMultiset_isobaricSum_eq_of_perm {E : Type*} [Field E] [NumberField E]
    {L₁ L₂ : List (SatakeAssignment E)} (hp : L₁.Perm L₂) (𝔭 : HeightOneSpectrum (𝓞 E)) :
    (SatakeAssignment.isobaricSum L₁).satakeMultiset 𝔭 =
      (SatakeAssignment.isobaricSum L₂).satakeMultiset 𝔭 := by rw [isobaricSum_eq_of_perm hp]
/-- Permuting `L₁` preserves `(SatakeAssignment.isobaricSum L₁).powerTrace k 𝔭`. -/
theorem powerTrace_isobaricSum_eq_of_perm {E : Type*} [Field E] [NumberField E]
    {L₁ L₂ : List (SatakeAssignment E)} (hp : L₁.Perm L₂) (k : ℕ) (𝔭 : HeightOneSpectrum (𝓞 E)) :
    (SatakeAssignment.isobaricSum L₁).powerTrace k 𝔭 =
      (SatakeAssignment.isobaricSum L₂).powerTrace k 𝔭 := by rw [isobaricSum_eq_of_perm hp]
/-- Membership in `(SatakeAssignment.isobaricSum L).ramifiedSet` iff ramified in a constituent. -/
@[scoped simp] theorem mem_ramifiedSet_isobaricSum_iff {E : Type*} [Field E] [NumberField E]
    (L : List (SatakeAssignment E)) (𝔭 : HeightOneSpectrum (𝓞 E)) :
    𝔭 ∈ (SatakeAssignment.isobaricSum L).ramifiedSet ↔ ∃ π ∈ L, 𝔭 ∈ π.ramifiedSet := by
  induction L with
  | nil => simp [SatakeAssignment.zeroRank]
  | cons _ _ ih =>
      rw [SatakeAssignment.isobaricSum_cons, SatakeAssignment.mem_isobaricAdd_ramifiedSet_iff,
        ih, List.exists_mem_cons_iff]
/-- Almost-everywhere Satake multiset agreement implies first-power Satake trace agreement. -/
theorem satakeEquivalentOutside_to_traceEquivalentOutside {E : Type*} [Field E] [NumberField E]
    {π₁ π₂ : SatakeAssignment E} {S : Set (HeightOneSpectrum (𝓞 E))}
    (h : SatakeEquivalentOutside π₁ π₂ S) : TraceEquivalentOutside π₁ π₂ S := fun 𝔭 hS h₁ h₂ ↦ by
  rw [SatakeAssignment.satakeTrace_eq_sum, SatakeAssignment.satakeTrace_eq_sum, h 𝔭 hS h₁ h₂]

section GeneralField

variable {E : Type*} [Field E] [NumberField E]

/-- Compatibility of `SatakeEquivalentOutside` with `dualConjugate`. -/
theorem SatakeEquivalentOutside.dualConjugate {π₁ π₂ : SatakeAssignment E}
    {S : Set (HeightOneSpectrum (𝓞 E))} (h : SatakeEquivalentOutside π₁ π₂ S) :
    SatakeEquivalentOutside π₁.dualConjugate π₂.dualConjugate S := fun 𝔭 hS h₁ h₂ ↦ by
  simp only [SatakeAssignment.dualConjugate_satakeMultiset, h 𝔭 hS h₁ h₂]
/-- Closure of `IsWellFormedSatake` under `isobaricAdd`. -/
theorem IsWellFormedSatake.isobaricAdd {π₁ π₂ : SatakeAssignment E}
    (h₁ : IsWellFormedSatake π₁) (h₂ : IsWellFormedSatake π₂) :
    IsWellFormedSatake (π₁.isobaricAdd π₂) := by
  refine ⟨le_trans h₁.1 (Nat.le_add_right π₁.rank π₂.rank), fun 𝔭 h𝔭 ↦ ?_, fun 𝔭 h𝔭 α hα ↦ ?_⟩
  · rw [SatakeAssignment.mem_isobaricAdd_ramifiedSet_iff, not_or] at h𝔭
    rw [SatakeAssignment.isobaricAdd_satakeMultiset, Multiset.card_add,
      h₁.2.1 𝔭 h𝔭.1, h₂.2.1 𝔭 h𝔭.2, SatakeAssignment.isobaricAdd_rank]
  · rw [SatakeAssignment.mem_isobaricAdd_ramifiedSet_iff, not_or] at h𝔭
    rw [SatakeAssignment.isobaricAdd_satakeMultiset, Multiset.mem_add] at hα
    exact hα.elim (h₁.2.2 𝔭 h𝔭.1 α) (h₂.2.2 𝔭 h𝔭.2 α)
/-- Closure of `IsWellFormedSatake` under nonempty `isobaricSum`. -/
theorem IsWellFormedSatake.isobaricSum {L : List (SatakeAssignment E)} (hL : L ≠ [])
    (h : ∀ π ∈ L, IsWellFormedSatake π) :
    IsWellFormedSatake (SatakeAssignment.isobaricSum L) := by
  induction L with
  | nil => exact absurd rfl hL
  | cons π L ih =>
      cases L with
      | nil => simpa using h π List.mem_cons_self
      | cons π' L' =>
          exact (h π List.mem_cons_self).isobaricAdd
            (ih (List.cons_ne_nil π' L') fun σ hσ ↦ h σ (List.mem_cons_of_mem π hσ))
/-- Closure of `IsWellFormedSatake` under `dualConjugate`. -/
theorem IsWellFormedSatake.dualConjugate {π : SatakeAssignment E} (h : IsWellFormedSatake π) :
    IsWellFormedSatake π.dualConjugate := by
  refine ⟨h.1, fun 𝔭 h𝔭 ↦ by simpa [SatakeAssignment.dualConjugate] using h.2.1 𝔭 h𝔭,
    fun 𝔭 h𝔭 α hα ↦ ?_⟩
  rw [SatakeAssignment.dualConjugate_satakeMultiset, Multiset.mem_map] at hα
  obtain ⟨β, hβ, rfl⟩ := hα
  exact star_ne_zero.mpr (h.2.2 𝔭 h𝔭 β hβ)
/-- Closure of `IsTemperedUnitarySatake` under `isobaricAdd`. -/
theorem IsTemperedUnitarySatake.isobaricAdd {π₁ π₂ : SatakeAssignment E}
    (h₁ : IsTemperedUnitarySatake π₁) (h₂ : IsTemperedUnitarySatake π₂) :
    IsTemperedUnitarySatake (π₁.isobaricAdd π₂) := by
  refine ⟨h₁.1.isobaricAdd h₂.1, fun 𝔭 h𝔭 α hα ↦ ?_⟩
  rw [SatakeAssignment.mem_isobaricAdd_ramifiedSet_iff, not_or] at h𝔭
  rw [SatakeAssignment.isobaricAdd_satakeMultiset, Multiset.mem_add] at hα
  exact hα.elim (h₁.2 𝔭 h𝔭.1 α) (h₂.2 𝔭 h𝔭.2 α)
/-- Closure of `IsTemperedUnitarySatake` under nonempty `isobaricSum`. -/
theorem IsTemperedUnitarySatake.isobaricSum {L : List (SatakeAssignment E)} (hL : L ≠ [])
    (h : ∀ π ∈ L, IsTemperedUnitarySatake π) :
    IsTemperedUnitarySatake (SatakeAssignment.isobaricSum L) := by
  induction L with
  | nil => exact absurd rfl hL
  | cons π L ih =>
      cases L with
      | nil => simpa using h π List.mem_cons_self
      | cons π' L' =>
          exact (h π List.mem_cons_self).isobaricAdd
            (ih (List.cons_ne_nil π' L') fun σ hσ ↦ h σ (List.mem_cons_of_mem π hσ))
/-- Closure of `IsTemperedUnitarySatake` under `dualConjugate`. -/
theorem IsTemperedUnitarySatake.dualConjugate {π : SatakeAssignment E}
    (h : IsTemperedUnitarySatake π) : IsTemperedUnitarySatake π.dualConjugate := by
  refine ⟨h.1.dualConjugate, fun 𝔭 h𝔭 α hα ↦ ?_⟩
  rw [SatakeAssignment.dualConjugate_satakeMultiset, Multiset.mem_map] at hα
  obtain ⟨β, hβ, rfl⟩ := hα
  rw [norm_star]
  exact h.2 𝔭 h𝔭 β hβ
private theorem norm_multiset_power_sum_le_card {M : Multiset ℂ} (k : ℕ)
    (hM : ∀ α ∈ M, ‖α‖ = 1) : ‖(M.map (· ^ k)).sum‖ ≤ (M.card : ℝ) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons α s ih =>
      have hpow : ‖α ^ k‖ = 1 := by rw [norm_pow, hM α (Multiset.mem_cons_self α s), one_pow]
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
      linarith [norm_add_le (α ^ k) (s.map (· ^ k)).sum,
        ih (fun β hβ ↦ hM β (Multiset.mem_cons_of_mem hβ))]
/-- Ramanujan bound on `powerTrace k 𝔭` at unramified primes: `‖π.powerTrace k 𝔭‖ ≤ π.rank`. -/
theorem IsTemperedUnitarySatake.norm_powerTrace_le {π : SatakeAssignment E}
    (h : IsTemperedUnitarySatake π) (k : ℕ) {𝔭 : HeightOneSpectrum (𝓞 E)}
    (h𝔭 : 𝔭 ∉ π.ramifiedSet) : ‖π.powerTrace k 𝔭‖ ≤ (π.rank : ℝ) := by
  rw [← h.1.2.1 𝔭 h𝔭]
  exact norm_multiset_power_sum_le_card k (h.2 𝔭 h𝔭)
/-- Ramanujan bound on unramified first-power Satake traces: `‖π.satakeTrace 𝔭‖ ≤ π.rank`. -/
theorem IsTemperedUnitarySatake.norm_satakeTrace_le {π : SatakeAssignment E}
    (h : IsTemperedUnitarySatake π) {𝔭 : HeightOneSpectrum (𝓞 E)}
    (h𝔭 : 𝔭 ∉ π.ramifiedSet) : ‖π.satakeTrace 𝔭‖ ≤ (π.rank : ℝ) :=
  h.norm_powerTrace_le 1 h𝔭
/-- Unbundled uniform trace bound hypothesis outside the finite ramified locus of `π`. -/
def HasBoundedUnramifiedTrace (π : SatakeAssignment E) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ 𝔭, 𝔭 ∉ π.ramifiedSet → ‖π.satakeTrace 𝔭‖ ≤ B
/-- Global uniform Satake trace bound across all prime ideals of `𝓞 E` from an unramified bound. -/
theorem exists_global_satakeTrace_bound {π : SatakeAssignment E}
    (h : HasBoundedUnramifiedTrace π) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ 𝔭 : HeightOneSpectrum (𝓞 E), ‖π.satakeTrace 𝔭‖ ≤ C := by
  obtain ⟨B, hB0, hB⟩ := h
  have hs0 : 0 ≤ ∑ 𝔮 ∈ π.ramifiedSet, ‖π.satakeTrace 𝔮‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨B + ∑ 𝔮 ∈ π.ramifiedSet, ‖π.satakeTrace 𝔮‖, add_nonneg hB0 hs0, fun 𝔭 ↦ ?_⟩
  by_cases h𝔭 : 𝔭 ∈ π.ramifiedSet
  · linarith [Finset.single_le_sum (f := fun 𝔮 ↦ ‖π.satakeTrace 𝔮‖) (fun _ _ ↦ norm_nonneg _) h𝔭]
  · linarith [hB 𝔭 h𝔭]

/-! ### Part 2: Rankin–Selberg Prime Sums, Bilinearity, and Density-Zero Excision -/

/-- Individual prime summand of `rankinSelbergPrimeSumOutside π₁ π₂ S s` at a prime ideal `𝔭`. -/
noncomputable def rankinSelbergPrimeTerm (π₁ π₂ : SatakeAssignment E)
    (S : Set (HeightOneSpectrum (𝓞 E))) (s : ℝ) (𝔭 : HeightOneSpectrum (𝓞 E)) : ℂ := by
  classical
  exact if 𝔭 ∈ S then 0
    else π₁.satakeTrace 𝔭 * star (π₂.satakeTrace 𝔭) *
      (((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s) : ℝ) : ℂ)
/-- Pointwise norm estimate for `rankinSelbergPrimeTerm` under global trace bounds `C₁` and `C₂`. -/
theorem norm_rankinSelbergPrimeTerm_le {π₁ π₂ : SatakeAssignment E} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hb₁ : ∀ 𝔭, ‖π₁.satakeTrace 𝔭‖ ≤ C₁) (hb₂ : ∀ 𝔭, ‖π₂.satakeTrace 𝔭‖ ≤ C₂)
    (S : Set (HeightOneSpectrum (𝓞 E))) (s : ℝ) (𝔭 : HeightOneSpectrum (𝓞 E)) :
    ‖rankinSelbergPrimeTerm π₁ π₂ S s 𝔭‖ ≤
      (C₁ * C₂) * (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s) := by
  classical
  have hr : 0 ≤ (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) (-s)
  unfold rankinSelbergPrimeTerm
  split_ifs
  · rw [norm_zero]
    exact mul_nonneg (mul_nonneg hC₁ (le_trans (norm_nonneg _) (hb₂ 𝔭))) hr
  · rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hr]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hb₁ 𝔭) (hb₂ 𝔭) (norm_nonneg _) hC₁) hr
/-- Absolute summability of `rankinSelbergPrimeTerm π₁ π₂ S s` for `1 < s`. -/
theorem summable_rankinSelbergPrimeTerm {π₁ π₂ : SatakeAssignment E}
    (h₁ : HasBoundedUnramifiedTrace π₁) (h₂ : HasBoundedUnramifiedTrace π₂)
    (S : Set (HeightOneSpectrum (𝓞 E))) {s : ℝ} (hs : 1 < s) :
    Summable (rankinSelbergPrimeTerm π₁ π₂ S s) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_global_satakeTrace_bound h₁
  obtain ⟨C₂, _, hb₂⟩ := exists_global_satakeTrace_bound h₂
  exact ((TauCeti.summable_absNorm_rpow_primes_of_one_lt (K := E) hs).mul_left
    (C₁ * C₂)).of_norm_bounded fun 𝔭 ↦ norm_rankinSelbergPrimeTerm_le hC₁ hb₁ hb₂ S s 𝔭
/-- Left-vanishing of `rankinSelbergPoleRatioOutside` at `zeroRank`. -/
@[scoped simp] theorem rankinSelbergPoleRatioOutside_zeroRank_left (π₂ : SatakeAssignment E)
    (S : Set (HeightOneSpectrum (𝓞 E))) (s : ℝ) :
    rankinSelbergPoleRatioOutside (SatakeAssignment.zeroRank E) π₂ S s = 0 := by
  classical
  simp [rankinSelbergPoleRatioOutside, rankinSelbergPrimeSumOutside]
/-- Right-vanishing of `rankinSelbergPoleRatioOutside` at `zeroRank`. -/
@[scoped simp] theorem rankinSelbergPoleRatioOutside_zeroRank_right (π₁ : SatakeAssignment E)
    (S : Set (HeightOneSpectrum (𝓞 E))) (s : ℝ) :
    rankinSelbergPoleRatioOutside π₁ (SatakeAssignment.zeroRank E) S s = 0 := by
  classical
  simp [rankinSelbergPoleRatioOutside, rankinSelbergPrimeSumOutside]
/-- Unramified trace bounds are preserved under finite `isobaricSum`. -/
theorem HasBoundedUnramifiedTrace.isobaricSum {L : List (SatakeAssignment E)}
    (hL : ∀ π ∈ L, HasBoundedUnramifiedTrace π) :
    HasBoundedUnramifiedTrace (SatakeAssignment.isobaricSum L) := by
  induction L with
  | nil => exact ⟨0, le_rfl, fun _ _ ↦ by simp⟩
  | cons π L ih =>
      obtain ⟨B₁, hB₁, hb₁⟩ := hL π List.mem_cons_self
      obtain ⟨B₂, hB₂, hb₂⟩ := ih fun σ hσ ↦ hL σ (List.mem_cons_of_mem π hσ)
      refine ⟨B₁ + B₂, add_nonneg hB₁ hB₂, fun 𝔭 h𝔭 ↦ ?_⟩
      rw [SatakeAssignment.isobaricSum_cons, SatakeAssignment.mem_isobaricAdd_ramifiedSet_iff,
        not_or] at h𝔭
      rw [SatakeAssignment.isobaricSum_cons, SatakeAssignment.satakeTrace_isobaricAdd]
      exact (norm_add_le _ _).trans (add_le_add (hb₁ 𝔭 h𝔭.1) (hb₂ 𝔭 h𝔭.2))
/-- Left additivity of `rankinSelbergPrimeSumOutside` across `isobaricAdd` for `1 < s`. -/
theorem rankinSelbergPrimeSumOutside_isobaricAdd_left {π₁ π₂ σ : SatakeAssignment E}
    (h₁ : HasBoundedUnramifiedTrace π₁) (h₂ : HasBoundedUnramifiedTrace π₂)
    (hσ : HasBoundedUnramifiedTrace σ) (S : Set (HeightOneSpectrum (𝓞 E))) {s : ℝ} (hs : 1 < s) :
    rankinSelbergPrimeSumOutside (π₁.isobaricAdd π₂) σ S s =
      rankinSelbergPrimeSumOutside π₁ σ S s + rankinSelbergPrimeSumOutside π₂ σ S s := by
  classical
  change (∑' 𝔭, rankinSelbergPrimeTerm (π₁.isobaricAdd π₂) σ S s 𝔭) =
    (∑' 𝔭, rankinSelbergPrimeTerm π₁ σ S s 𝔭) + ∑' 𝔭, rankinSelbergPrimeTerm π₂ σ S s 𝔭
  rw [← (summable_rankinSelbergPrimeTerm h₁ hσ S hs).tsum_add
    (summable_rankinSelbergPrimeTerm h₂ hσ S hs)]
  refine tsum_congr fun 𝔭 ↦ ?_
  unfold rankinSelbergPrimeTerm
  split_ifs
  · simp
  · rw [SatakeAssignment.satakeTrace_isobaricAdd]
    ring
/-- Right additivity of `rankinSelbergPrimeSumOutside` across `isobaricAdd` for `1 < s`. -/
theorem rankinSelbergPrimeSumOutside_isobaricAdd_right {σ π₁ π₂ : SatakeAssignment E}
    (hσ : HasBoundedUnramifiedTrace σ) (h₁ : HasBoundedUnramifiedTrace π₁)
    (h₂ : HasBoundedUnramifiedTrace π₂) (S : Set (HeightOneSpectrum (𝓞 E))) {s : ℝ} (hs : 1 < s) :
    rankinSelbergPrimeSumOutside σ (π₁.isobaricAdd π₂) S s =
      rankinSelbergPrimeSumOutside σ π₁ S s + rankinSelbergPrimeSumOutside σ π₂ S s := by
  classical
  change (∑' 𝔭, rankinSelbergPrimeTerm σ (π₁.isobaricAdd π₂) S s 𝔭) =
    (∑' 𝔭, rankinSelbergPrimeTerm σ π₁ S s 𝔭) + ∑' 𝔭, rankinSelbergPrimeTerm σ π₂ S s 𝔭
  rw [← (summable_rankinSelbergPrimeTerm hσ h₁ S hs).tsum_add
    (summable_rankinSelbergPrimeTerm hσ h₂ S hs)]
  refine tsum_congr fun 𝔭 ↦ ?_
  unfold rankinSelbergPrimeTerm
  split_ifs
  · simp
  · rw [SatakeAssignment.satakeTrace_isobaricAdd, star_add]
    ring
/-- Left additivity of `rankinSelbergPoleRatioOutside` across `isobaricAdd` for `1 < s`. -/
theorem rankinSelbergPoleRatioOutside_isobaricAdd_left {π₁ π₂ σ : SatakeAssignment E}
    (h₁ : HasBoundedUnramifiedTrace π₁) (h₂ : HasBoundedUnramifiedTrace π₂)
    (hσ : HasBoundedUnramifiedTrace σ) (S : Set (HeightOneSpectrum (𝓞 E))) {s : ℝ} (hs : 1 < s) :
    rankinSelbergPoleRatioOutside (π₁.isobaricAdd π₂) σ S s =
      rankinSelbergPoleRatioOutside π₁ σ S s + rankinSelbergPoleRatioOutside π₂ σ S s := by
  rw [rankinSelbergPoleRatioOutside, rankinSelbergPrimeSumOutside_isobaricAdd_left h₁ h₂ hσ S hs,
    add_div]
  rfl
/-- Right additivity of `rankinSelbergPoleRatioOutside` across `isobaricAdd` for `1 < s`. -/
theorem rankinSelbergPoleRatioOutside_isobaricAdd_right {σ π₁ π₂ : SatakeAssignment E}
    (hσ : HasBoundedUnramifiedTrace σ) (h₁ : HasBoundedUnramifiedTrace π₁)
    (h₂ : HasBoundedUnramifiedTrace π₂) (S : Set (HeightOneSpectrum (𝓞 E))) {s : ℝ} (hs : 1 < s) :
    rankinSelbergPoleRatioOutside σ (π₁.isobaricAdd π₂) S s =
      rankinSelbergPoleRatioOutside σ π₁ S s + rankinSelbergPoleRatioOutside σ π₂ S s := by
  rw [rankinSelbergPoleRatioOutside, rankinSelbergPrimeSumOutside_isobaricAdd_right hσ h₁ h₂ S hs,
    add_div]
  rfl
/-- Left linearity of `rankinSelbergPoleRatioOutside` across `isobaricSum` for `1 < s`. -/
theorem rankinSelbergPoleRatioOutside_isobaricSum_left {L : List (SatakeAssignment E)}
    {σ : SatakeAssignment E} (hL : ∀ π ∈ L, HasBoundedUnramifiedTrace π)
    (hσ : HasBoundedUnramifiedTrace σ) (S : Set (HeightOneSpectrum (𝓞 E))) {s : ℝ} (hs : 1 < s) :
    rankinSelbergPoleRatioOutside (SatakeAssignment.isobaricSum L) σ S s =
      (L.map fun π ↦ rankinSelbergPoleRatioOutside π σ S s).sum := by
  induction L with
  | nil => simp
  | cons π L ih =>
      have htail := fun τ hτ ↦ hL τ (List.mem_cons_of_mem π hτ)
      rw [SatakeAssignment.isobaricSum_cons, List.map_cons, List.sum_cons,
        rankinSelbergPoleRatioOutside_isobaricAdd_left (hL π List.mem_cons_self)
          (HasBoundedUnramifiedTrace.isobaricSum htail) hσ S hs, ih htail]
/-- Right linearity of `rankinSelbergPoleRatioOutside` across `isobaricSum` for `1 < s`. -/
theorem rankinSelbergPoleRatioOutside_isobaricSum_right {σ : SatakeAssignment E}
    {L : List (SatakeAssignment E)} (hσ : HasBoundedUnramifiedTrace σ)
    (hL : ∀ π ∈ L, HasBoundedUnramifiedTrace π)
    (S : Set (HeightOneSpectrum (𝓞 E))) {s : ℝ} (hs : 1 < s) :
    rankinSelbergPoleRatioOutside σ (SatakeAssignment.isobaricSum L) S s =
      (L.map fun π ↦ rankinSelbergPoleRatioOutside σ π S s).sum := by
  induction L with
  | nil => simp
  | cons π L ih =>
      have htail := fun τ hτ ↦ hL τ (List.mem_cons_of_mem π hτ)
      rw [SatakeAssignment.isobaricSum_cons, List.map_cons, List.sum_cons,
        rankinSelbergPoleRatioOutside_isobaricAdd_right hσ (hL π List.mem_cons_self)
          (HasBoundedUnramifiedTrace.isobaricSum htail) S hs, ih htail]
/-- **Density-Zero Excision Theorem**: excising a prime set `S` of Dirichlet density `0` changes
`rankinSelbergPoleRatioOutside π₁ π₂` by `o(1)` as `s → 1⁺`. -/
theorem tendsto_rankinSelbergPoleRatioOutside_sub_empty
    {π₁ π₂ : SatakeAssignment E} (h₁ : HasBoundedUnramifiedTrace π₁)
    (h₂ : HasBoundedUnramifiedTrace π₂) {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : NumberField.Set.HasDirichletDensity S 0) :
    Tendsto (fun s ↦
        rankinSelbergPoleRatioOutside π₁ π₂ S s - rankinSelbergPoleRatioOutside π₁ π₂ ∅ s)
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
  classical
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_global_satakeTrace_bound h₁
  obtain ⟨C₂, _, hb₂⟩ := exists_global_satakeTrace_bound h₂
  refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using
    (NumberField.Set.hasDirichletDensity_iff.mp hS).const_mul (C₁ * C₂))
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  have hPpos : 0 < NumberField.Set.primeIdealZetaSum (K := E) Set.univ s :=
    NumberField.Set.primeIdealZetaSum_univ_pos_of_one_lt hs
  have hsS := summable_rankinSelbergPrimeTerm h₁ h₂ S hs
  have hsE := summable_rankinSelbergPrimeTerm h₁ h₂ ∅ hs
  have hdom := ((TauCeti.summable_absNorm_rpow_primes_of_one_lt (K := E) hs).mul_left
    (C₁ * C₂)).indicator S
  have hdiff_le : ‖rankinSelbergPrimeSumOutside π₁ π₂ S s -
      rankinSelbergPrimeSumOutside π₁ π₂ ∅ s‖ ≤
      (C₁ * C₂) * NumberField.Set.primeIdealZetaSum S s := by
    change ‖(∑' 𝔭, rankinSelbergPrimeTerm π₁ π₂ S s 𝔭) -
        ∑' 𝔭, rankinSelbergPrimeTerm π₁ π₂ ∅ s 𝔭‖ ≤ _
    rw [← hsS.tsum_sub hsE]
    have hpt : ∀ 𝔭 : HeightOneSpectrum (𝓞 E),
        ‖rankinSelbergPrimeTerm π₁ π₂ S s 𝔭 - rankinSelbergPrimeTerm π₁ π₂ ∅ s 𝔭‖ ≤
          S.indicator (fun 𝔮 ↦ (C₁ * C₂) * (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-s)) 𝔭 := fun 𝔭 ↦ by
      by_cases h𝔭 : 𝔭 ∈ S
      · have h0 : rankinSelbergPrimeTerm π₁ π₂ S s 𝔭 = 0 := by simp [rankinSelbergPrimeTerm, h𝔭]
        rw [h0, zero_sub, norm_neg, Set.indicator_of_mem h𝔭]
        exact norm_rankinSelbergPrimeTerm_le hC₁ hb₁ hb₂ ∅ s 𝔭
      · have he : rankinSelbergPrimeTerm π₁ π₂ S s 𝔭 = rankinSelbergPrimeTerm π₁ π₂ ∅ s 𝔭 := by
          simp [rankinSelbergPrimeTerm, h𝔭]
        rw [he, sub_self, norm_zero, Set.indicator_of_notMem h𝔭]
    have hind_eq : (∑' 𝔭 : HeightOneSpectrum (𝓞 E),
        S.indicator (fun 𝔮 ↦ (C₁ * C₂) * (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-s)) 𝔭) =
        (C₁ * C₂) * NumberField.Set.primeIdealZetaSum S s := by
      rw [NumberField.Set.primeIdealZetaSum_def,
        tsum_subtype S (fun 𝔮 : HeightOneSpectrum (𝓞 E) ↦ (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-s)),
        ← tsum_mul_left]
      refine tsum_congr fun 𝔭 ↦ ?_
      by_cases h𝔭 : 𝔭 ∈ S
      · simp [h𝔭]
      · simp [h𝔭]
    exact ((norm_tsum_le_tsum_norm (hsS.sub hsE).norm).trans
      ((hsS.sub hsE).norm.tsum_le_tsum hpt hdom)).trans_eq hind_eq
  unfold rankinSelbergPoleRatioOutside
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hPpos.le, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hdiff_le hPpos.le
/-- Under `TraceEquivalentOutside π₁ π₂ S`, Rankin–Selberg pole ratios against `σ` coincide away
from `S ∪ ↑π₁.ramifiedSet ∪ ↑π₂.ramifiedSet`. -/
theorem rankinSelbergPoleRatioOutside_eq_of_traceEquivalentOutside
    {π₁ π₂ : SatakeAssignment E} (σ : SatakeAssignment E) {S : Set (HeightOneSpectrum (𝓞 E))}
    (heq : TraceEquivalentOutside π₁ π₂ S) (s : ℝ) :
    rankinSelbergPoleRatioOutside π₁ σ (S ∪ ↑π₁.ramifiedSet ∪ ↑π₂.ramifiedSet) s =
      rankinSelbergPoleRatioOutside π₂ σ (S ∪ ↑π₁.ramifiedSet ∪ ↑π₂.ramifiedSet) s := by
  classical
  unfold rankinSelbergPoleRatioOutside rankinSelbergPrimeSumOutside
  congr 1
  refine tsum_congr fun 𝔭 ↦ ?_
  split_ifs with h𝔭
  · rfl
  · simp only [Set.mem_union, Finset.mem_coe, not_or] at h𝔭
    rw [heq 𝔭 h𝔭.1.1 h𝔭.1.2 h𝔭.2]
/-- Enlarging a set of Dirichlet density zero by any finite set preserves Dirichlet density zero. -/
theorem hasDirichletDensity_zero_union_finite {S T : Set (HeightOneSpectrum (𝓞 E))}
    (hS : NumberField.Set.HasDirichletDensity S 0) (hT : T.Finite) :
    NumberField.Set.HasDirichletDensity (S ∪ T) 0 := by
  refine hS.of_finite_symmDiff (hT.subset fun 𝔭 h𝔭 ↦ ?_)
  rcases h𝔭 with ⟨hST, hnS⟩ | ⟨hS', hnST⟩
  · exact hST.elim (fun hS' ↦ absurd hS' hnS) id
  · exact absurd (Or.inl hS') hnST
/-- Sequential pole-residue multiplicity extraction (Jacquet–Shalika Theorem 4.4): the normalized
Rankin–Selberg pole ratio of `isobaricSum (L.map π)` against `π i₀` outside a density-zero set `S`
converges to `(L.count i₀ : ℂ)` as `s → 1⁺`. -/
theorem tendsto_rankinSelbergPoleRatioOutside_isobaricSum_eq_count
    {ι : Type*} [DecidableEq ι] {π : ι → SatakeAssignment E}
    (hfam : IsJacquetShalikaCuspidalFamily π) (L : List ι) (i₀ : ι)
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : NumberField.Set.HasDirichletDensity S 0) :
    Tendsto
      (rankinSelbergPoleRatioOutside (SatakeAssignment.isobaricSum (L.map π)) (π i₀) S)
      (𝓝[>] (1 : ℝ)) (𝓝 (L.count i₀ : ℂ)) := by
  have hL_bound : ∀ τ ∈ L.map π, HasBoundedUnramifiedTrace τ := fun τ hτ ↦ by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hτ
    exact hfam.2.1 j
  have hempty : Tendsto
      (rankinSelbergPoleRatioOutside (SatakeAssignment.isobaricSum (L.map π)) (π i₀) ∅)
      (𝓝[>] (1 : ℝ)) (𝓝 (L.count i₀ : ℂ)) := by
    induction L with
    | nil =>
        simp only [List.map_nil, SatakeAssignment.isobaricSum_nil, List.count_nil, Nat.cast_zero]
        rw [funext fun s ↦ rankinSelbergPoleRatioOutside_zeroRank_left (π i₀) ∅ s]
        exact tendsto_const_nhds
    | cons i L ih =>
        have htail_bound : ∀ τ ∈ L.map π, HasBoundedUnramifiedTrace τ := fun τ hτ ↦
          hL_bound τ (List.mem_cons_of_mem (π i) hτ)
        have hhead : Tendsto (rankinSelbergPoleRatioOutside (π i) (π i₀) ∅)
            (𝓝[>] (1 : ℝ)) (𝓝 (if i = i₀ then (1 : ℂ) else 0)) := by
          have hraw := hfam.2.2 i i₀
          by_cases heq : i = i₀
          · simpa [heq] using hraw
          · simpa [heq] using hraw
        have hsum := hhead.add (ih htail_bound)
        have hcnt : (if i = i₀ then (1 : ℂ) else 0) + (L.count i₀ : ℂ) =
            ((i :: L).count i₀ : ℂ) := by
          by_cases heq : i = i₀
          · subst heq
            simp [List.count_cons_self, add_comm]
          · simp [heq]
        rw [hcnt] at hsum
        refine hsum.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
        rw [List.map_cons, SatakeAssignment.isobaricSum_cons,
          rankinSelbergPoleRatioOutside_isobaricAdd_left (hfam.2.1 i)
            (HasBoundedUnramifiedTrace.isobaricSum htail_bound) (hfam.2.1 i₀) ∅ hs]
  have hexc := tendsto_rankinSelbergPoleRatioOutside_sub_empty
    (HasBoundedUnramifiedTrace.isobaricSum hL_bound) (hfam.2.1 i₀) hS
  have hcomb := hempty.add hexc
  rw [add_zero] at hcomb
  exact hcomb.congr fun _ ↦ add_sub_cancel _ _

end GeneralField

/-! ### Part 3: Jacquet–Shalika Strong Multiplicity One and Global Local-Factor Restoration -/

/-- **Jacquet–Shalika Strong Multiplicity One under Dirichlet Density Zero**: if two finite isobaric
sums from a cuspidal family `π` have equal first-power Satake traces outside a set `S` of Dirichlet
density `0`, then their constituent index lists are permutations (`L₁.Perm L₂`). -/
theorem jacquet_shalika_strong_mult_one_of_dirichletDensity_zero
    {E : Type*} [Field E] [NumberField E] {ι : Type*} {π : ι → SatakeAssignment E}
    (hfam : IsJacquetShalikaCuspidalFamily π) {L₁ L₂ : List ι}
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : NumberField.Set.HasDirichletDensity S 0)
    (heq : TraceEquivalentOutside (SatakeAssignment.isobaricSum (L₁.map π))
      (SatakeAssignment.isobaricSum (L₂.map π)) S) : L₁.Perm L₂ := by
  classical
  rw [List.perm_iff_count]
  intro i₀
  let P₁ := SatakeAssignment.isobaricSum (L₁.map π)
  let P₂ := SatakeAssignment.isobaricSum (L₂.map π)
  have hS' : NumberField.Set.HasDirichletDensity (S ∪ ↑P₁.ramifiedSet ∪ ↑P₂.ramifiedSet) 0 :=
    hasDirichletDensity_zero_union_finite
      (hasDirichletDensity_zero_union_finite hS P₁.ramifiedSet.finite_toSet)
      P₂.ramifiedSet.finite_toSet
  have hlim₁ := tendsto_rankinSelbergPoleRatioOutside_isobaricSum_eq_count hfam L₁ i₀ hS'
  have hlim₂ := tendsto_rankinSelbergPoleRatioOutside_isobaricSum_eq_count hfam L₂ i₀ hS'
  rw [funext (rankinSelbergPoleRatioOutside_eq_of_traceEquivalentOutside (π i₀) heq)] at hlim₁
  exact Nat.cast_injective (tendsto_nhds_unique hlim₁ hlim₂)
/-- **Jacquet–Shalika Strong Multiplicity One under Natural Density Zero**: almost-everywhere
Satake equivalence outside a prime set `S` of natural density `0` forces `L₁.Perm L₂`. -/
theorem jacquet_shalika_strong_mult_one_of_naturalDensity_zero
    {E : Type*} [Field E] [NumberField E] {ι : Type*} {π : ι → SatakeAssignment E}
    (hfam : IsJacquetShalikaCuspidalFamily π) {L₁ L₂ : List ι}
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : NumberField.Set.HasNaturalDensity S 0)
    (heq : SatakeEquivalentOutside (SatakeAssignment.isobaricSum (L₁.map π))
      (SatakeAssignment.isobaricSum (L₂.map π)) S) : L₁.Perm L₂ :=
  jacquet_shalika_strong_mult_one_of_dirichletDensity_zero hfam
    (NumberField.Set.hasDirichletDensity_of_hasNaturalDensity hS)
    (satakeEquivalentOutside_to_traceEquivalentOutside heq)
/-- **Jacquet–Shalika Strong Multiplicity One outside Finite Prime Sets**: almost-everywhere Satake
equivalence outside any finite set of primes `S` forces `L₁.Perm L₂`. -/
theorem jacquet_shalika_strong_multiplicity_one_of_finite
    {E : Type*} [Field E] [NumberField E] {ι : Type*} {π : ι → SatakeAssignment E}
    (hfam : IsJacquetShalikaCuspidalFamily π) {L₁ L₂ : List ι}
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : S.Finite)
    (heq : SatakeEquivalentOutside (SatakeAssignment.isobaricSum (L₁.map π))
      (SatakeAssignment.isobaricSum (L₂.map π)) S) : L₁.Perm L₂ :=
  jacquet_shalika_strong_mult_one_of_dirichletDensity_zero hfam
    (NumberField.Set.hasDirichletDensity_of_finite hS)
    (satakeEquivalentOutside_to_traceEquivalentOutside heq)
/-- Every list permutation `L₁.Perm L₂` induces an explicit index bijection
`Fin L₁.length ≃ Fin L₂.length` preserving list entries. -/
theorem exists_finEquiv_of_perm {α : Type*} {L₁ L₂ : List α} (hp : L₁.Perm L₂) :
    ∃ σ : Fin L₁.length ≃ Fin L₂.length, ∀ k : Fin L₁.length, L₁.get k = L₂.get (σ k) := by
  induction hp with
  | nil => exact ⟨Equiv.refl (Fin 0), fun k ↦ Fin.elim0 k⟩
  | cons _ _ ih =>
      obtain ⟨σ, hσ⟩ := ih
      exact ⟨{
        toFun := Fin.cases 0 (fun j ↦ (σ j).succ)
        invFun := Fin.cases 0 (fun j ↦ (σ.symm j).succ)
        left_inv := fun k ↦ Fin.cases rfl (fun j ↦ by simp) k
        right_inv := fun k ↦ Fin.cases rfl (fun j ↦ by simp) k
      }, fun k ↦ Fin.cases rfl (fun j ↦ by simpa using hσ j) k⟩
  | swap _ _ l =>
      refine ⟨Equiv.swap (0 : Fin (l.length + 2)) 1,
        fun k ↦ Fin.cases (by simp) (fun j ↦ Fin.cases (by simp) (fun m ↦ ?_) j) k⟩
      have hm1 : m.succ.succ ≠ (1 : Fin (l.length + 2)) :=
        fun h ↦ Fin.succ_ne_zero m (Fin.succ_inj.mp h)
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hm1]
      rfl
  | trans _ _ ih₁ ih₂ =>
      obtain ⟨σ₁, h₁⟩ := ih₁
      obtain ⟨σ₂, h₂⟩ := ih₂
      exact ⟨σ₁.trans σ₂, fun k ↦ (h₁ k).trans (h₂ (σ₁ k))⟩

section StrongMultiplicityCorollaries

variable {E : Type*} [Field E] [NumberField E] {ι : Type*} {π : ι → SatakeAssignment E}

/-- Cuspidal strong multiplicity one for individual constituents (`i₁ = i₂`). -/
theorem cuspidal_eq_of_traceEquivalentOutside_hasDirichletDensity_zero
    (hfam : IsJacquetShalikaCuspidalFamily π) {i₁ i₂ : ι}
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : NumberField.Set.HasDirichletDensity S 0)
    (heq : TraceEquivalentOutside (π i₁) (π i₂) S) : i₁ = i₂ := by
  have heq' : TraceEquivalentOutside (SatakeAssignment.isobaricSum ([i₁].map π))
      (SatakeAssignment.isobaricSum ([i₂].map π)) S := by
    simpa only [List.map_singleton, SatakeAssignment.isobaricSum_singleton] using heq
  simpa using jacquet_shalika_strong_mult_one_of_dirichletDensity_zero hfam hS heq'
/-- Global equality of `SatakeAssignment.isobaricSum` from trace agreement outside density `0`. -/
theorem isobaricSum_eq_of_traceEquivalentOutside
    (hfam : IsJacquetShalikaCuspidalFamily π) {L₁ L₂ : List ι}
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : NumberField.Set.HasDirichletDensity S 0)
    (heq : TraceEquivalentOutside (SatakeAssignment.isobaricSum (L₁.map π))
      (SatakeAssignment.isobaricSum (L₂.map π)) S) :
    SatakeAssignment.isobaricSum (L₁.map π) = SatakeAssignment.isobaricSum (L₂.map π) :=
  isobaricSum_eq_of_perm
    ((jacquet_shalika_strong_mult_one_of_dirichletDensity_zero hfam hS heq).map π)
/-- Equal constituent count `L₁.length = L₂.length`, equal total rank, and explicit index bijection
`Fin L₁.length ≃ Fin L₂.length` under `TraceEquivalentOutside` outside a density-zero set. -/
theorem exists_finEquiv_and_rank_eq_of_traceEquivalentOutside
    (hfam : IsJacquetShalikaCuspidalFamily π) {L₁ L₂ : List ι}
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : NumberField.Set.HasDirichletDensity S 0)
    (heq : TraceEquivalentOutside (SatakeAssignment.isobaricSum (L₁.map π))
      (SatakeAssignment.isobaricSum (L₂.map π)) S) :
    L₁.length = L₂.length ∧
      (SatakeAssignment.isobaricSum (L₁.map π)).rank =
        (SatakeAssignment.isobaricSum (L₂.map π)).rank ∧
      ∃ σ : Fin L₁.length ≃ Fin L₂.length, ∀ k : Fin L₁.length, L₁.get k = L₂.get (σ k) := by
  have hp := jacquet_shalika_strong_mult_one_of_dirichletDensity_zero hfam hS heq
  exact ⟨hp.length_eq, congrArg SatakeAssignment.rank (isobaricSum_eq_of_perm (hp.map π)),
    exists_finEquiv_of_perm hp⟩
/-- **Global Restoration of Unramified Satake Multisets and Euler Factors across `S`**: trace
agreement outside a set `S` of Dirichlet density `0` restores equality of Satake multisets, Adams
power traces, characteristic polynomials, and local Euler polynomials at *every* prime ideal `𝔭`. -/
theorem global_satake_and_eulerPoly_eq_of_traceEquivalentOutside
    (hfam : IsJacquetShalikaCuspidalFamily π) {L₁ L₂ : List ι}
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : NumberField.Set.HasDirichletDensity S 0)
    (heq : TraceEquivalentOutside (SatakeAssignment.isobaricSum (L₁.map π))
      (SatakeAssignment.isobaricSum (L₂.map π)) S)
    (𝔭 : HeightOneSpectrum (𝓞 E)) (k : ℕ) :
    (SatakeAssignment.isobaricSum (L₁.map π)).satakeMultiset 𝔭 =
        (SatakeAssignment.isobaricSum (L₂.map π)).satakeMultiset 𝔭 ∧
      (SatakeAssignment.isobaricSum (L₁.map π)).powerTrace k 𝔭 =
        (SatakeAssignment.isobaricSum (L₂.map π)).powerTrace k 𝔭 ∧
      (SatakeAssignment.isobaricSum (L₁.map π)).charPoly 𝔭 =
        (SatakeAssignment.isobaricSum (L₂.map π)).charPoly 𝔭 ∧
      (SatakeAssignment.isobaricSum (L₁.map π)).eulerPoly 𝔭 =
        (SatakeAssignment.isobaricSum (L₂.map π)).eulerPoly 𝔭 := by
  rw [isobaricSum_eq_of_traceEquivalentOutside hfam hS heq]
  exact ⟨rfl, rfl, rfl, rfl⟩

end StrongMultiplicityCorollaries

/-! ### Part 4: Unconditional Ground Families over `ℚ` and Sharpness Constructions -/

/-- Ramanujan-tempered unitarity of `rankTwoDihedralAssignment` (`n = 2`). -/
theorem isTemperedUnitarySatake_rankTwoDihedralAssignment :
    IsTemperedUnitarySatake rankTwoDihedralAssignment := by
  have hmem : ∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)) {α : ℂ},
      α ∈ rankTwoDihedralAssignment.satakeMultiset 𝔭 → α = 1 ∨ α = -1 := fun _ _ hα ↦ by
    simpa [Multiset.insert_eq_cons] using hα
  refine ⟨⟨by decide, fun _ _ ↦ rfl, fun 𝔭 _ _ hα ↦ ?_⟩, fun 𝔭 _ _ hα ↦ ?_⟩
  · exact (hmem 𝔭 hα).elim (fun h ↦ h ▸ one_ne_zero) (fun h ↦ h ▸ neg_ne_zero.mpr one_ne_zero)
  · exact (hmem 𝔭 hα).elim (fun h ↦ by rw [h, norm_one]) (fun h ↦ by rw [h, norm_neg, norm_one])
/-- Self-conjugacy of `rankTwoDihedralAssignment` under `dualConjugate`. -/
@[scoped simp] theorem dualConjugate_rankTwoDihedralAssignment :
    rankTwoDihedralAssignment.dualConjugate = rankTwoDihedralAssignment :=
  SatakeAssignment.ext rfl rfl (funext fun _ ↦ by simp [rankTwoDihedralAssignment])
/-- Ramanujan-tempered unitarity of `rankThreeUnitaryAssignment` (`n = 3`). -/
theorem isTemperedUnitarySatake_rankThreeUnitaryAssignment :
    IsTemperedUnitarySatake rankThreeUnitaryAssignment := by
  refine ⟨⟨by decide, fun _ _ ↦ rfl, fun _ _ α hα ↦ ?_⟩, fun _ _ α hα ↦ ?_⟩
  · simp only [rankThreeUnitaryAssignment_satakeMultiset, Multiset.insert_eq_cons,
      Multiset.mem_cons, Multiset.mem_singleton] at hα
    rcases hα with rfl | rfl | rfl
    · exact one_ne_zero
    · exact Complex.I_ne_zero
    · exact neg_ne_zero.mpr Complex.I_ne_zero
  · simp only [rankThreeUnitaryAssignment_satakeMultiset, Multiset.insert_eq_cons,
      Multiset.mem_cons, Multiset.mem_singleton] at hα
    rcases hα with rfl | rfl | rfl
    · exact norm_one
    · exact Complex.norm_I
    · rw [norm_neg, Complex.norm_I]
/-- Conjugate-self-duality of `rankThreeUnitaryAssignment` (`{1, -i, i} = {1, i, -i}`). -/
@[scoped simp] theorem dualConjugate_rankThreeUnitaryAssignment :
    rankThreeUnitaryAssignment.dualConjugate = rankThreeUnitaryAssignment := by
  refine SatakeAssignment.ext rfl rfl (funext fun _ ↦ ?_)
  simp only [SatakeAssignment.dualConjugate_satakeMultiset,
    rankThreeUnitaryAssignment_satakeMultiset, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Complex.star_def, Complex.conj_I, map_one, map_neg, neg_neg]
  exact congrArg (1 ::ₘ ·) (Multiset.pair_comm (-Complex.I) Complex.I)
/-- Closed rank-`2` Satake assignment over `ℚ` with imaginary unitary parameters `{i, -i}`. -/
noncomputable def rankTwoImaginaryAssignment : SatakeAssignment ℚ where
  rank := 2
  ramifiedSet := ∅
  satakeMultiset := fun _ ↦ {Complex.I, -Complex.I}
/-- Satake multiset of `rankTwoImaginaryAssignment` at any prime ideal is `{i, -i}`. -/
@[scoped simp] theorem rankTwoImaginaryAssignment_satakeMultiset (𝔭 : HeightOneSpectrum (𝓞 ℚ)) :
    rankTwoImaginaryAssignment.satakeMultiset 𝔭 = {Complex.I, -Complex.I} := rfl
/-- Ramanujan-tempered unitarity of `rankTwoImaginaryAssignment`. -/
theorem isTemperedUnitarySatake_rankTwoImaginaryAssignment :
    IsTemperedUnitarySatake rankTwoImaginaryAssignment := by
  have hmem : ∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)) {α : ℂ},
      α ∈ rankTwoImaginaryAssignment.satakeMultiset 𝔭 → α = Complex.I ∨ α = -Complex.I :=
    fun _ _ hα ↦ by simpa [Multiset.insert_eq_cons] using hα
  refine ⟨⟨by decide, fun _ _ ↦ rfl, fun 𝔭 _ _ hα ↦ ?_⟩, fun 𝔭 _ _ hα ↦ ?_⟩
  · exact (hmem 𝔭 hα).elim (fun h ↦ h ▸ Complex.I_ne_zero)
      (fun h ↦ h ▸ neg_ne_zero.mpr Complex.I_ne_zero)
  · exact (hmem 𝔭 hα).elim (fun h ↦ by rw [h, Complex.norm_I])
      (fun h ↦ by rw [h, norm_neg, Complex.norm_I])
/-- Unconditional ground realization of `IsWellFormedSatake` for `rankTwoImaginaryAssignment`. -/
theorem isWellFormedSatake_rankTwoImaginaryAssignment :
    IsWellFormedSatake rankTwoImaginaryAssignment :=
  isTemperedUnitarySatake_rankTwoImaginaryAssignment.1
/-- Unconditional rank-`4` ground realization of `IsWellFormedSatake`. -/
theorem isWellFormedSatake_dihedralAddImaginary :
    IsWellFormedSatake (rankTwoDihedralAssignment.isobaricAdd rankTwoImaginaryAssignment) :=
  isTemperedUnitarySatake_rankTwoDihedralAssignment.1.isobaricAdd
    isWellFormedSatake_rankTwoImaginaryAssignment
/-- Unconditional ground realization of `HasBoundedUnramifiedTrace` in rank `2`. -/
theorem hasBoundedUnramifiedTrace_rankTwoDihedralAssignment :
    HasBoundedUnramifiedTrace rankTwoDihedralAssignment :=
  ⟨2, by norm_num, fun _ h𝔭 ↦
    isTemperedUnitarySatake_rankTwoDihedralAssignment.norm_satakeTrace_le h𝔭⟩
/-- Unconditional ground realization of `HasBoundedUnramifiedTrace` in rank `3`. -/
theorem hasBoundedUnramifiedTrace_rankThreeUnitaryAssignment :
    HasBoundedUnramifiedTrace rankThreeUnitaryAssignment :=
  ⟨3, by norm_num, fun _ h𝔭 ↦
    isTemperedUnitarySatake_rankThreeUnitaryAssignment.norm_satakeTrace_le h𝔭⟩
/-- Closed rank-`2` ground realization of `TraceEquivalentOutside` for `{1, -1}` and `{i, -i}`. -/
theorem traceEquivalentOutside_dihedral_imaginary :
    TraceEquivalentOutside rankTwoDihedralAssignment rankTwoImaginaryAssignment ∅ :=
  fun _ _ _ _ ↦ by simp [SatakeAssignment.satakeTrace, SatakeAssignment.powerTrace]
/-- Local Euler polynomial of `rankTwoDihedralAssignment` is `1 - X ^ 2`. -/
theorem eulerPoly_rankTwoDihedralAssignment (𝔭 : HeightOneSpectrum (𝓞 ℚ)) :
    rankTwoDihedralAssignment.eulerPoly 𝔭 = 1 - Polynomial.X ^ 2 := by
  simp only [SatakeAssignment.eulerPoly, rankTwoDihedralAssignment_satakeMultiset,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton, map_one, map_neg]
  ring
/-- Local Euler polynomial of `rankTwoImaginaryAssignment` is `1 + X ^ 2`. -/
theorem eulerPoly_rankTwoImaginaryAssignment (𝔭 : HeightOneSpectrum (𝓞 ℚ)) :
    rankTwoImaginaryAssignment.eulerPoly 𝔭 = 1 + Polynomial.X ^ 2 := by
  simp only [SatakeAssignment.eulerPoly, rankTwoImaginaryAssignment_satakeMultiset,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton, map_neg]
  have hcalc : ((1 : Polynomial ℂ) - Polynomial.C Complex.I * Polynomial.X) *
      (1 - -Polynomial.C Complex.I * Polynomial.X) =
      1 - Polynomial.C (Complex.I ^ 2) * Polynomial.X ^ 2 := by
    rw [map_pow]
    ring
  rw [hcalc, Complex.I_sq, map_neg, map_one]
  ring
/-- **Single-Prime First-Trace (`k = 1`) Non-Identifiability in Rank `2`**: `{1, -1}` and `{i, -i}`
share first-power trace `0` everywhere yet differ in `powerTrace 2` (`2 ≠ -2`), `eulerPoly`
(`1 - X^2 ≠ 1 + X^2`), and `satakeMultiset`. -/
theorem single_prime_first_trace_non_identifiability_rank_two (𝔭 : HeightOneSpectrum (𝓞 ℚ)) :
    TraceEquivalentOutside rankTwoDihedralAssignment rankTwoImaginaryAssignment ∅ ∧
      rankTwoDihedralAssignment.rank = 2 ∧
      rankTwoImaginaryAssignment.rank = 2 ∧
      rankTwoDihedralAssignment.powerTrace 2 𝔭 ≠ rankTwoImaginaryAssignment.powerTrace 2 𝔭 ∧
      rankTwoDihedralAssignment.eulerPoly 𝔭 ≠ rankTwoImaginaryAssignment.eulerPoly 𝔭 ∧
      rankTwoDihedralAssignment.satakeMultiset 𝔭 ≠ rankTwoImaginaryAssignment.satakeMultiset 𝔭 := by
  have heuler_ne : rankTwoDihedralAssignment.eulerPoly 𝔭 ≠
      rankTwoImaginaryAssignment.eulerPoly 𝔭 := fun heq ↦ by
    have heval := congrArg (Polynomial.eval 1) heq
    rw [eulerPoly_rankTwoDihedralAssignment, eulerPoly_rankTwoImaginaryAssignment] at heval
    simp at heval
    norm_num at heval
  refine ⟨fun _ _ _ _ ↦ by simp [SatakeAssignment.satakeTrace, SatakeAssignment.powerTrace],
    rfl, rfl, ?_, heuler_ne, fun hm ↦ heuler_ne (by simp only [SatakeAssignment.eulerPoly, hm])⟩
  have h₁ : rankTwoDihedralAssignment.powerTrace 2 𝔭 = 2 := by
    simp [SatakeAssignment.powerTrace]
    norm_num
  have h₂ : rankTwoImaginaryAssignment.powerTrace 2 𝔭 = -2 := by
    simp [SatakeAssignment.powerTrace]
    norm_num
  rw [h₁, h₂]
  norm_num
/-- `CyclotomicField 4 ℚ` is a Galois extension of `ℚ`. -/
theorem isGalois_cyclotomicFour_rat : IsGalois ℚ (CyclotomicField 4 ℚ) :=
  @IsCyclotomicExtension.isGalois {4} ℚ (CyclotomicField 4 ℚ) _ _ _
    (CyclotomicField.isCyclotomicExtension 4 ℚ)
/-- The Galois group `Gal(CyclotomicField 4 ℚ / ℚ)` has cardinality `φ(4) = 2`. -/
theorem card_gal_cyclotomicFour_rat :
    Nat.card ((CyclotomicField 4 ℚ) ≃ₐ[ℚ] (CyclotomicField 4 ℚ)) = 2 := by
  have hcyc := CyclotomicField.isCyclotomicExtension 4 ℚ
  have hirr := Polynomial.cyclotomic.irreducible_rat (n := 4) (by decide)
  have heq := Nat.card_congr
    (@IsCyclotomicExtension.autEquivPow 4 _ ℚ _ (CyclotomicField 4 ℚ) _ _ _ hcyc hirr).toEquiv
  have hcard : Nat.card (ZMod 4)ˣ = 2 := by
    rw [Nat.card_eq_fintype_card]
    decide
  exact heq.trans hcard
/-- Rational primes splitting completely in the Gaussian cyclotomic field `CyclotomicField 4 ℚ`. -/
noncomputable def quadraticSplitPrimes : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  @NumberField.Chebotarev.frobeniusPrimeSet ℚ (CyclotomicField 4 ℚ) _ _ _ _ _
    isGalois_cyclotomicFour_rat 1
/-- Unramified rational primes that remain inert in `CyclotomicField 4 ℚ`. -/
noncomputable def quadraticInertUnramifiedPrimes : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  quadraticSplitPrimesᶜ \ ↑(NumberField.Chebotarev.ramifiedPrimes ℚ (CyclotomicField 4 ℚ))
/-- Exceptional set of rational primes ramified or inert in `CyclotomicField 4 ℚ`. -/
noncomputable def quadraticNonSplitExceptionalSet : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  quadraticSplitPrimesᶜ
/-- By Chebotarev's density theorem, `quadraticSplitPrimes` has Dirichlet density `1 / 2`. -/
theorem hasDirichletDensity_quadraticSplitPrimes :
    NumberField.Set.HasDirichletDensity quadraticSplitPrimes (1 / 2) := by
  have hsplit :=
    @NumberField.Chebotarev.hasDirichletDensity_splitCompletely ℚ (CyclotomicField 4 ℚ) _ _ _ _ _
      isGalois_cyclotomicFour_rat
  rwa [card_gal_cyclotomicFour_rat, Nat.cast_ofNat] at hsplit
/-- Infinitely many rational primes split completely in `CyclotomicField 4 ℚ`. -/
theorem infinite_quadraticSplitPrimes : quadraticSplitPrimes.Infinite :=
  hasDirichletDensity_quadraticSplitPrimes.infinite (by norm_num)
/-- The non-split prime set `quadraticNonSplitExceptionalSet` has Dirichlet density `1 / 2`. -/
theorem hasDirichletDensity_quadraticNonSplitExceptionalSet :
    NumberField.Set.HasDirichletDensity quadraticNonSplitExceptionalSet (1 / 2) := by
  have hcompl := hasDirichletDensity_quadraticSplitPrimes.compl
  have hnum : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rwa [hnum] at hcompl
/-- Unramified inert prime set `quadraticInertUnramifiedPrimes` has Dirichlet density `1 / 2`. -/
theorem hasDirichletDensity_quadraticInertUnramifiedPrimes :
    NumberField.Set.HasDirichletDensity quadraticInertUnramifiedPrimes (1 / 2) := by
  refine hasDirichletDensity_quadraticNonSplitExceptionalSet.of_finite_symmDiff ?_
  refine (NumberField.Chebotarev.ramifiedPrimes ℚ (CyclotomicField 4 ℚ)).finite_toSet.subset ?_
  rintro 𝔭 (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
  · exact absurd h₁.1 h₂
  · by_contra hnr
    exact h₂ ⟨h₁, hnr⟩
/-- Explicit `Fin 2`-indexed rank-`1` Artin family over `ℚ` attached to `CyclotomicField 4 ℚ`:
index `0` is `{1}` and index `1` takes `{1}` on `quadraticSplitPrimes` and `{-1}` outside. -/
noncomputable def quadraticArtinFamily (i : Fin 2) : SatakeAssignment ℚ where
  rank := 1
  ramifiedSet := NumberField.Chebotarev.ramifiedPrimes ℚ (CyclotomicField 4 ℚ)
  satakeMultiset := fun 𝔭 ↦ by
    classical
    exact if i = 0 then {(1 : ℂ)}
      else if 𝔭 ∈ quadraticSplitPrimes then {(1 : ℂ)} else {(-1 : ℂ)}
/-- Satake multiset of `quadraticArtinFamily 0` is `{1}` at every prime ideal. -/
@[scoped simp] theorem quadraticArtinFamily_zero_satakeMultiset (𝔭 : HeightOneSpectrum (𝓞 ℚ)) :
    (quadraticArtinFamily 0).satakeMultiset 𝔭 = {(1 : ℂ)} := by
  classical
  simp [quadraticArtinFamily]
/-- Satake trace of `quadraticArtinFamily 0` is `1` at every prime ideal. -/
@[scoped simp] theorem satakeTrace_quadraticArtinFamily_zero (𝔭 : HeightOneSpectrum (𝓞 ℚ)) :
    (quadraticArtinFamily 0).satakeTrace 𝔭 = 1 := by
  classical
  simp [quadraticArtinFamily, SatakeAssignment.satakeTrace, SatakeAssignment.powerTrace]
/-- Satake trace of `quadraticArtinFamily 1` is `1` on `quadraticSplitPrimes` and `-1` outside. -/
theorem satakeTrace_quadraticArtinFamily_one (𝔭 : HeightOneSpectrum (𝓞 ℚ)) :
    (quadraticArtinFamily 1).satakeTrace 𝔭 =
      by classical exact if 𝔭 ∈ quadraticSplitPrimes then (1 : ℂ) else -1 := by
  classical
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  by_cases h𝔭 : 𝔭 ∈ quadraticSplitPrimes
  · simp [quadraticArtinFamily, h10, h𝔭, SatakeAssignment.satakeTrace, SatakeAssignment.powerTrace]
  · simp [quadraticArtinFamily, h10, h𝔭, SatakeAssignment.satakeTrace, SatakeAssignment.powerTrace]
/-- Every member of `quadraticArtinFamily` satisfies `IsTemperedUnitarySatake`. -/
theorem isTemperedUnitarySatake_quadraticArtinFamily (i : Fin 2) :
    IsTemperedUnitarySatake (quadraticArtinFamily i) := by
  classical
  have hmem : ∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)) {α : ℂ},
      α ∈ (quadraticArtinFamily i).satakeMultiset 𝔭 → α = 1 ∨ α = -1 := fun _ _ hα ↦ by
    unfold quadraticArtinFamily at hα
    dsimp only at hα
    split_ifs at hα
    · exact Or.inl (Multiset.mem_singleton.mp hα)
    · exact Or.inl (Multiset.mem_singleton.mp hα)
    · exact Or.inr (Multiset.mem_singleton.mp hα)
  refine ⟨⟨le_rfl, fun _ _ ↦ ?_, fun 𝔭 _ _ hα ↦ ?_⟩, fun 𝔭 _ _ hα ↦ ?_⟩
  · unfold quadraticArtinFamily
    dsimp only
    split_ifs
    · rfl
    · rfl
    · rfl
  · exact (hmem 𝔭 hα).elim (fun h ↦ h ▸ one_ne_zero) (fun h ↦ h ▸ neg_ne_zero.mpr one_ne_zero)
  · exact (hmem 𝔭 hα).elim (fun h ↦ by rw [h, norm_one]) (fun h ↦ by rw [h, norm_neg, norm_one])
private theorem tendsto_rankinSelbergPoleRatio_quadraticArtinFamily_diag (i : Fin 2) :
    Tendsto (rankinSelbergPoleRatioOutside (quadraticArtinFamily i) (quadraticArtinFamily i) ∅)
      (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
  classical
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  have hPne : ((NumberField.Set.primeIdealZetaSum (K := ℚ) Set.univ s : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (NumberField.Set.primeIdealZetaSum_univ_pos_of_one_lt hs).ne'
  have hsum : rankinSelbergPrimeSumOutside (quadraticArtinFamily i) (quadraticArtinFamily i) ∅ s =
      ((NumberField.Set.primeIdealZetaSum (K := ℚ) Set.univ s : ℝ) : ℂ) := by
    unfold rankinSelbergPrimeSumOutside
    rw [NumberField.Set.primeIdealZetaSum_univ, Complex.ofReal_tsum]
    refine tsum_congr fun 𝔭 ↦ ?_
    simp only [Set.notMem_empty, ↓reduceIte]
    have hprod : (quadraticArtinFamily i).satakeTrace 𝔭 *
        star ((quadraticArtinFamily i).satakeTrace 𝔭) = 1 := by
      match i with
      | 0 => simp
      | 1 =>
          rw [satakeTrace_quadraticArtinFamily_one]
          by_cases h𝔭 : 𝔭 ∈ quadraticSplitPrimes
          · simp [h𝔭]
          · simp [h𝔭]
    rw [hprod, one_mul]
  rw [rankinSelbergPoleRatioOutside, hsum, div_self hPne]
private theorem tendsto_rankinSelbergPoleRatio_quadraticArtinFamily_offDiag
    {i j : Fin 2} (hij : i ≠ j) :
    Tendsto (rankinSelbergPoleRatioOutside (quadraticArtinFamily i) (quadraticArtinFamily j) ∅)
      (𝓝[>] (1 : ℝ)) (𝓝 (0 : ℂ)) := by
  classical
  have hdiff_real : Tendsto (fun s : ℝ ↦
      NumberField.Set.primeIdealZetaSum quadraticSplitPrimes s /
        NumberField.Set.primeIdealZetaSum (K := ℚ) Set.univ s -
      NumberField.Set.primeIdealZetaSum quadraticNonSplitExceptionalSet s /
        NumberField.Set.primeIdealZetaSum (K := ℚ) Set.univ s)
      (𝓝[>] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hsub := (NumberField.Set.hasDirichletDensity_iff.mp
      hasDirichletDensity_quadraticSplitPrimes).sub
      (NumberField.Set.hasDirichletDensity_iff.mp
        hasDirichletDensity_quadraticNonSplitExceptionalSet)
    rwa [sub_self] at hsub
  have hdiff_cpx : Tendsto (fun s : ℝ ↦
      ((NumberField.Set.primeIdealZetaSum quadraticSplitPrimes s /
          NumberField.Set.primeIdealZetaSum (K := ℚ) Set.univ s -
        NumberField.Set.primeIdealZetaSum quadraticNonSplitExceptionalSet s /
          NumberField.Set.primeIdealZetaSum (K := ℚ) Set.univ s : ℝ) : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 (0 : ℂ)) := by
    rw [← Complex.ofReal_zero]
    exact (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hdiff_real
  refine hdiff_cpx.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  have hf := TauCeti.summable_absNorm_rpow_primes_of_one_lt (K := ℚ) hs
  have hsum : rankinSelbergPrimeSumOutside (quadraticArtinFamily i) (quadraticArtinFamily j) ∅ s =
      ((NumberField.Set.primeIdealZetaSum quadraticSplitPrimes s -
        NumberField.Set.primeIdealZetaSum quadraticNonSplitExceptionalSet s : ℝ) : ℂ) := by
    unfold rankinSelbergPrimeSumOutside quadraticNonSplitExceptionalSet
    rw [NumberField.Set.primeIdealZetaSum_def, NumberField.Set.primeIdealZetaSum_def,
      tsum_subtype quadraticSplitPrimes
        (fun 𝔭 : HeightOneSpectrum (𝓞 ℚ) ↦ (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)),
      tsum_subtype quadraticSplitPrimesᶜ
        (fun 𝔭 : HeightOneSpectrum (𝓞 ℚ) ↦ (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)),
      ← (hf.indicator quadraticSplitPrimes).tsum_sub (hf.indicator quadraticSplitPrimesᶜ),
      Complex.ofReal_tsum]
    refine (tsum_congr fun 𝔭 ↦ ?_).symm
    simp only [Set.notMem_empty, ↓reduceIte]
    have hcoeff : (quadraticArtinFamily i).satakeTrace 𝔭 *
        star ((quadraticArtinFamily j).satakeTrace 𝔭) =
        if 𝔭 ∈ quadraticSplitPrimes then (1 : ℂ) else -1 := by
      match i, j with
      | 0, 0 => exact absurd rfl hij
      | 0, 1 =>
          rw [satakeTrace_quadraticArtinFamily_zero, satakeTrace_quadraticArtinFamily_one, one_mul]
          by_cases h𝔭 : 𝔭 ∈ quadraticSplitPrimes
          · simp [h𝔭]
          · simp [h𝔭]
      | 1, 0 =>
          rw [satakeTrace_quadraticArtinFamily_one, satakeTrace_quadraticArtinFamily_zero,
            star_one, mul_one]
      | 1, 1 => exact absurd rfl hij
    rw [hcoeff]
    by_cases h𝔭 : 𝔭 ∈ quadraticSplitPrimes
    · simp [h𝔭]
    · simp [h𝔭]
  rw [rankinSelbergPoleRatioOutside, hsum, ← Complex.ofReal_div, sub_div]
/-- **Unconditional Ground Verification of `IsJacquetShalikaCuspidalFamily`**: the `Fin 2`-indexed
family `quadraticArtinFamily` over `ℚ` satisfies `IsJacquetShalikaCuspidalFamily`. -/
theorem isJacquetShalikaCuspidalFamily_quadraticArtinFamily :
    IsJacquetShalikaCuspidalFamily quadraticArtinFamily := by
  classical
  refine ⟨fun i ↦ (isTemperedUnitarySatake_quadraticArtinFamily i).1,
    fun i ↦ ⟨1, zero_le_one, fun _ h𝔭 ↦ ?_⟩, fun i j ↦ ?_⟩
  · simpa [quadraticArtinFamily] using
      (isTemperedUnitarySatake_quadraticArtinFamily i).norm_satakeTrace_le h𝔭
  · by_cases hij : i = j
    · subst hij
      simpa using tendsto_rankinSelbergPoleRatio_quadraticArtinFamily_diag i
    · simpa [hij] using tendsto_rankinSelbergPoleRatio_quadraticArtinFamily_offDiag hij
/-- On `quadraticSplitPrimes`, the rank-`2` isobaric sums `1 ⊞ 1` and `1 ⊞ χ` agree. -/
theorem satakeEquivalentOutside_quadraticArtinFamily_nonSplit :
    SatakeEquivalentOutside
      (SatakeAssignment.isobaricSum ([0, 0].map quadraticArtinFamily))
      (SatakeAssignment.isobaricSum ([0, 1].map quadraticArtinFamily))
      quadraticNonSplitExceptionalSet := by
  classical
  intro 𝔭 h𝔭 _ _
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp [quadraticArtinFamily, h10, Set.notMem_compl_iff.mp h𝔭]
/-- Closed rank-`2` realization of `TraceEquivalentOutside` on `quadraticArtinFamily`. -/
theorem traceEquivalentOutside_quadraticArtin_nonSplit :
    TraceEquivalentOutside
      (SatakeAssignment.isobaricSum ([0, 0].map quadraticArtinFamily))
      (SatakeAssignment.isobaricSum ([0, 1].map quadraticArtinFamily))
      quadraticNonSplitExceptionalSet :=
  satakeEquivalentOutside_to_traceEquivalentOutside
    satakeEquivalentOutside_quadraticArtinFamily_nonSplit
/-- Primitive sixth root of unity `ζ₆ = 1 / 2 + i √3 / 2` on the complex unit circle. -/
noncomputable def sixthRootUnit : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩
private theorem norm_sixthRootUnit : ‖sixthRootUnit‖ = 1 := by
  unfold sixthRootUnit
  rw [Complex.norm_def, Complex.normSq_mk]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h1 : (1 / 2 : ℝ) * (1 / 2) + Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 1 := by linarith
  rw [h1, Real.sqrt_one]

private theorem sixthRootUnit_add_star : sixthRootUnit + star sixthRootUnit = 1 := by
  apply Complex.ext
  · simp [sixthRootUnit]
    norm_num
  · simp [sixthRootUnit]

/-- Higher-rank (`rank = 2`) `Fin 2`-indexed hexagonal unitary family over `ℚ` taking `{ζ₆, ζ₆⁻¹}`
(trace `+1`) and `{-ζ₆, -ζ₆⁻¹}` (trace `-1`) along `CyclotomicField 4 ℚ` splitting. -/
noncomputable def hexagonalRankTwoFamily (i : Fin 2) : SatakeAssignment ℚ where
  rank := 2
  ramifiedSet := NumberField.Chebotarev.ramifiedPrimes ℚ (CyclotomicField 4 ℚ)
  satakeMultiset := fun 𝔭 ↦ by
    classical
    exact if i = 0 ∨ 𝔭 ∈ quadraticSplitPrimes then {sixthRootUnit, star sixthRootUnit}
      else {-sixthRootUnit, -star sixthRootUnit}

private theorem satakeTrace_hexagonalRankTwoFamily_eq (i : Fin 2) (𝔭 : HeightOneSpectrum (𝓞 ℚ)) :
    (hexagonalRankTwoFamily i).satakeTrace 𝔭 = (quadraticArtinFamily i).satakeTrace 𝔭 := by
  classical
  have hpos : sixthRootUnit + (starRingEnd ℂ) sixthRootUnit = 1 := sixthRootUnit_add_star
  have hneg : -sixthRootUnit + -(starRingEnd ℂ) sixthRootUnit = -1 := by rw [← neg_add, hpos]
  unfold hexagonalRankTwoFamily quadraticArtinFamily
  by_cases hi : i = 0
  · simp [hi, SatakeAssignment.satakeTrace, SatakeAssignment.powerTrace, hpos]
  · by_cases h𝔭 : 𝔭 ∈ quadraticSplitPrimes
    · simp [hi, h𝔭, SatakeAssignment.satakeTrace, SatakeAssignment.powerTrace, hpos]
    · simp [hi, h𝔭, SatakeAssignment.satakeTrace, SatakeAssignment.powerTrace, hneg]

/-- Closed rank-`2` ground realization of `IsJacquetShalikaCuspidalFamily`. -/
theorem isJacquetShalikaCuspidalFamily_hexagonalRankTwoFamily :
    IsJacquetShalikaCuspidalFamily hexagonalRankTwoFamily := by
  classical
  have hne : sixthRootUnit ≠ 0 := norm_ne_zero_iff.mp (norm_sixthRootUnit.symm ▸ one_ne_zero)
  have hwf : ∀ i, IsWellFormedSatake (hexagonalRankTwoFamily i) := fun _ ↦
    ⟨Nat.le_add_left 1 1,
    fun _ _ ↦ by
      unfold hexagonalRankTwoFamily
      dsimp only
      split_ifs
      · rfl
      · rfl,
    fun _ _ α hα ↦ by
      unfold hexagonalRankTwoFamily at hα
      dsimp only at hα
      split_ifs at hα
      · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hα
        exact hα.elim (fun h ↦ h ▸ hne) (fun h ↦ h ▸ star_ne_zero.mpr hne)
      · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hα
        exact hα.elim (fun h ↦ h ▸ neg_ne_zero.mpr hne)
          (fun h ↦ h ▸ neg_ne_zero.mpr (star_ne_zero.mpr hne))⟩
  refine ⟨hwf, fun i ↦ ⟨1, zero_le_one, fun 𝔭 h𝔭 ↦ ?_⟩, fun i j ↦ ?_⟩
  · rw [satakeTrace_hexagonalRankTwoFamily_eq]
    simpa [quadraticArtinFamily] using
      (isTemperedUnitarySatake_quadraticArtinFamily i).norm_satakeTrace_le h𝔭
  · have hfun : rankinSelbergPoleRatioOutside (hexagonalRankTwoFamily i)
        (hexagonalRankTwoFamily j) ∅ =
        rankinSelbergPoleRatioOutside (quadraticArtinFamily i) (quadraticArtinFamily j) ∅ := by
      ext s
      unfold rankinSelbergPoleRatioOutside rankinSelbergPrimeSumOutside
      congr 1
      refine tsum_congr fun 𝔭 ↦ ?_
      simp [satakeTrace_hexagonalRankTwoFamily_eq]
    rw [hfun]
    exact isJacquetShalikaCuspidalFamily_quadraticArtinFamily.2.2 i j

/-- Higher-rank (`rank = 3`) `Fin 2`-indexed unitary family over `ℚ` taking `{1, i, -i}` (trace
`+1`) and `{-1, i, -i}` (trace `-1`) along `CyclotomicField 4 ℚ` splitting. -/
noncomputable def unitaryRankThreeFamily (i : Fin 2) : SatakeAssignment ℚ where
  rank := 3
  ramifiedSet := NumberField.Chebotarev.ramifiedPrimes ℚ (CyclotomicField 4 ℚ)
  satakeMultiset := fun 𝔭 ↦ by
    classical
    exact if i = 0 ∨ 𝔭 ∈ quadraticSplitPrimes then {(1 : ℂ), Complex.I, -Complex.I}
      else {(-1 : ℂ), Complex.I, -Complex.I}

private theorem satakeTrace_unitaryRankThreeFamily_eq (i : Fin 2) (𝔭 : HeightOneSpectrum (𝓞 ℚ)) :
    (unitaryRankThreeFamily i).satakeTrace 𝔭 = (quadraticArtinFamily i).satakeTrace 𝔭 := by
  classical
  unfold unitaryRankThreeFamily quadraticArtinFamily
  by_cases hi : i = 0
  · simp [hi, SatakeAssignment.satakeTrace, SatakeAssignment.powerTrace]
  · by_cases h𝔭 : 𝔭 ∈ quadraticSplitPrimes
    · simp [hi, h𝔭, SatakeAssignment.satakeTrace, SatakeAssignment.powerTrace]
    · simp [hi, h𝔭, SatakeAssignment.satakeTrace, SatakeAssignment.powerTrace]

/-- Closed rank-`3` ground realization of `IsJacquetShalikaCuspidalFamily`. -/
theorem isJacquetShalikaCuspidalFamily_unitaryRankThreeFamily :
    IsJacquetShalikaCuspidalFamily unitaryRankThreeFamily := by
  classical
  have hwf : ∀ i, IsWellFormedSatake (unitaryRankThreeFamily i) := fun _ ↦
    ⟨Nat.le_add_left 1 2,
    fun _ _ ↦ by
      unfold unitaryRankThreeFamily
      dsimp only
      split_ifs
      · rfl
      · rfl,
    fun _ _ α hα ↦ by
      unfold unitaryRankThreeFamily at hα
      dsimp only at hα
      split_ifs at hα
      · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hα
        rcases hα with rfl | rfl | rfl
        · exact one_ne_zero
        · exact Complex.I_ne_zero
        · exact neg_ne_zero.mpr Complex.I_ne_zero
      · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hα
        rcases hα with rfl | rfl | rfl
        · exact neg_ne_zero.mpr one_ne_zero
        · exact Complex.I_ne_zero
        · exact neg_ne_zero.mpr Complex.I_ne_zero⟩
  refine ⟨hwf, fun i ↦ ⟨1, zero_le_one, fun 𝔭 h𝔭 ↦ ?_⟩, fun i j ↦ ?_⟩
  · rw [satakeTrace_unitaryRankThreeFamily_eq]
    simpa [quadraticArtinFamily] using
      (isTemperedUnitarySatake_quadraticArtinFamily i).norm_satakeTrace_le h𝔭
  · have hfun : rankinSelbergPoleRatioOutside (unitaryRankThreeFamily i)
        (unitaryRankThreeFamily j) ∅ =
        rankinSelbergPoleRatioOutside (quadraticArtinFamily i) (quadraticArtinFamily j) ∅ := by
      ext s
      unfold rankinSelbergPoleRatioOutside rankinSelbergPrimeSumOutside
      congr 1
      refine tsum_congr fun 𝔭 ↦ ?_
      simp [satakeTrace_unitaryRankThreeFamily_eq]
    rw [hfun]
    exact isJacquetShalikaCuspidalFamily_quadraticArtinFamily.2.2 i j

/-- Closed rank-`4` ground realization of `SatakeEquivalentOutside` on `hexagonalRankTwoFamily`. -/
theorem satakeEquivalentOutside_hexagonalRankTwo_nonSplit :
    SatakeEquivalentOutside
      (SatakeAssignment.isobaricSum ([0, 0].map hexagonalRankTwoFamily))
      (SatakeAssignment.isobaricSum ([0, 1].map hexagonalRankTwoFamily))
      quadraticNonSplitExceptionalSet := by
  classical
  intro 𝔭 h𝔭 _ _
  simp [hexagonalRankTwoFamily, Set.notMem_compl_iff.mp h𝔭]

/-- The index lists `[0, 0]` and `[0, 1]` in `List (Fin 2)` are not permutations of one another. -/
theorem not_perm_two_zero_zero_one : ¬ ([0, 0] : List (Fin 2)).Perm [0, 1] := fun hp ↦ by
  have hcnt := hp.count_eq (1 : Fin 2)
  simp at hcnt

/-- **Positive-Density (`1 / 2`) Sharpness of Isobaric Strong Multiplicity One**:
outside `quadraticNonSplitExceptionalSet` (Dirichlet density `1 / 2 > 0`, infinite complement), the
rank-`2` sums `1 ⊞ 1` and `1 ⊞ χ` satisfy `SatakeEquivalentOutside` yet `¬ [0, 0].Perm [0, 1]`. -/
theorem positive_density_non_uniqueness :
    IsJacquetShalikaCuspidalFamily quadraticArtinFamily ∧
      NumberField.Set.HasDirichletDensity quadraticNonSplitExceptionalSet (1 / 2) ∧
      quadraticNonSplitExceptionalSetᶜ.Infinite ∧
      SatakeEquivalentOutside
        (SatakeAssignment.isobaricSum ([0, 0].map quadraticArtinFamily))
        (SatakeAssignment.isobaricSum ([0, 1].map quadraticArtinFamily))
        quadraticNonSplitExceptionalSet ∧
      ¬ ([0, 0] : List (Fin 2)).Perm [0, 1] := by
  refine ⟨isJacquetShalikaCuspidalFamily_quadraticArtinFamily,
    hasDirichletDensity_quadraticNonSplitExceptionalSet, ?_,
    satakeEquivalentOutside_quadraticArtinFamily_nonSplit,
    not_perm_two_zero_zero_one⟩
  simpa [quadraticNonSplitExceptionalSet] using infinite_quadraticSplitPrimes

end Automorphic.IsobaricRigidity
