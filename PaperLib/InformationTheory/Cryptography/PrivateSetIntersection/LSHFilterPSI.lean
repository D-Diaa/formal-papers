module

public import CslibFrontier.Probability.LocalitySensitiveHash
public import CslibFrontier.Probability.LocalitySensitiveHash.BitSampling
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.StatisticalDistance
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Fin

import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Union

/-!
# Unbalanced Fuzzy PSI via Locality-Sensitive Hashing and Compact Filters

Formalization of the locality-sensitive hashing (LSH) and compact-filter framework for unbalanced
fuzzy Private Set Intersection (PSI), following Falzon, Athanasiou, Hetz, Koster, and Markatou
(IACR ePrint 2026/2953), together with the exact false-positive analysis of partitioned Bloom
filters and the Bose et al. (2008) counterexample showing why the classical textbook formula is
not an upper bound for unpartitioned Bloom filters, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions and results

1. **Amplified `(k, L)` banded LSH**:
   * `bandedCollisionProb`, `bandedCollisionProb_eq_sCurve`: direct wrapper around
     `Cslib.Probability.orCollisionProb`, `andHash`, and `sCurve`.
   * `bandedLSH_isLocalitySensitive`, `bandedLSH_near_ge`, `bandedLSH_near_miss_le`,
     `bandedLSH_far_le`, `bandedLSH_far_le_mul`: amplification of any `(p₁, p₂)`-sensitive family
     to `(sCurve k L p₁, sCurve k L p₂)` with far-pair union bound `L * p₂ ^ k`.
   * `bandedLSH_bitSampling`, `bandedLSH_bitSampling_far_le_mul`: instantiation for Hamming
     distance via `Cslib.Probability.isLocalitySensitive_bitSampling`.
2. **Partitioned compact Bloom filter and Bose et al. (2008) counterexample**:
   * `PartBloomFilter`, `partBloomInsert`, `partBloomQuery`: `h` disjoint bit slices of length
     `m'`, each addressed by an independent hash function `Bucket → Fin m'`.
   * `partBloomQuery_insert_true`: zero false negatives (`∀ b ∈ S, query (insert S) b = true`).
   * `partBloom_fp_prob_eq`, `partBloom_fp_prob_le`: exact false-positive probability
     `(1 - (1 - 1 / m') ^ |S|) ^ h` and Bernoulli upper bound `(|S| / m') ^ h` for `b ∉ S`.
   * `UnpartBloomFilter`, `unpartBloomInsert`, `unpartBloomQuery`,
     `bose_unpartitioned_bloom_counterexample`: exact probabilistic counterexample for `m = 2`,
     `h = 2`, `N = 1` proving that the true unpartitioned Bloom filter false-positive probability
     is `5 / 8`, strictly exceeding the textbook expression `(1 - (1 - 1 / 2) ^ 2) ^ 2 = 9 / 16`.
3. **Composed LSH + partitioned Bloom filter unbalanced fuzzy PSI (`lshFilterFPSI`)**:
   * `FPSIServerView`, `FPSIExecution`, `lshFilterFPSI`, `lshFilterFPSIServerSim`: one unified
     execution distribution over `(k, L)` banded LSH seeds, per-band bijective ideal OPRF keys,
     independent partitioned Bloom filter hashes, and uniformly blinded online OPRF queries.
   * `lshFilterFPSI_fnmr_le`: for `x ∈ X` with `near x (Y i)`, false-negative match rate at most
     `(1 - p₁ ^ k) ^ L` (unchanged by the zero-false-negative filter).
   * `lshFilterFPSI_fpr_le`, `lshFilterFPSI_fpr_le_pow`: for `Y i` with `∀ x ∈ X, far x (Y i)`,
     false-positive rate at most `L * (|X| * p₂ ^ k + (1 - (1 - 1 / m') ^ |X|) ^ h)`.
   * `lshFilterFPSI_comm_eq`: offline filter size `L * h * m'` bits (independent of client set
     size `n`) and online query count `n * L` OPRF-bucket queries (independent of server set
     size `|X|`).
   * `lshFilterFPSI_serverView_eq_sim`, `lshFilterFPSI_client_private`,
     `lshFilterFPSI_client_private_dist`: exact client query hiding (zero statistical distance)
     in the ideal blinded-OPRF hybrid model.
4. **Non-vacuity witness**:
   * `witness_fahkm26_hamming_n8`: concrete Hamming instantiation (`n = 8`, `r₁ = 1`, `r₂ = 4`,
     `p₁ = 7 / 8`, `p₂ = 1 / 2`, `k = 3`, `L = 2`, `N = 2`, `m' = 8`, `h = 2`) verifying
     `FNMR ≤ (1 - (7 / 8) ^ 3) ^ 2 < 1`, `FPR ≤ 1249 / 2048 < 1`, communication `(32, 4)`,
     exact client privacy, and the Bose et al. counterexample `5 / 8 > 9 / 16`.

## Formalization notes and assumption boundaries

* **Bloom filter model**: The filter hash functions are modeled as independent uniformly random
  functions `Fin h → Bucket → Fin m'` (the standard random-oracle model for Bloom filters).
  Partitioning into `h` disjoint slices eliminates cross-hash dependence and makes the
  closed-form false-positive rate `(1 - (1 - 1 / m') ^ |S|) ^ h` exact.
* **Ideal OPRF hybrid and privacy scope**: The OPRF layer is modeled information-theoretically as
  an ideal per-band bijective OPRF (`Equiv.Perm Bucket`) paired with uniformly blinded online
  queries `encode(bucket) + r` in a finite additive group `G`. `lshFilterFPSI_client_private`
  establishes exact information-theoretic client query hiding (the server learns only the client
  set size `n`). Computational realizations of the OPRF (e.g., DH-OPRF / 2HashDH in the ROM),
  PIR retrieval over filter buckets, and server-side privacy against a malicious or semi-honest
  client (including leakage from the offline filter bit array) are outside the scope of this
  information-theoretic hybrid model.

## References

* F. Falzon, A. Athanasiou, L. Hetz, T. O. Koster, and E. A. Markatou, *Fuzzy Private Set
  Intersection with Large Databases via Locality-Sensitive Hashing*, IACR ePrint 2026/2953 (2026).
* P. Indyk and R. Motwani, *Approximate nearest neighbors: towards removing the curse of
  dimensionality*, STOC 1998, pp. 604–613, doi:10.1145/276698.276876, OpenAlex:W2147717514.
* B. H. Bloom, *Space/time trade-offs in hash coding with allowable errors*, Communications of
  the ACM 13(7) (1970), pp. 422–426, doi:10.1145/362686.362692, OpenAlex:W2123845384.
* P. Bose, H. Guo, E. Kranakis, A. Maheshwari, P. Morin, J. Morrison, M. Smid, and Y. Tang,
  *On the false-positive rate of Bloom filters*, Information Processing Letters 108(4) (2008),
  pp. 210–213, doi:10.1016/j.ipl.2008.05.018, OpenAlex:W2167538128.
* G. Garimella, M. Rosulek, and J. Singh, *Structure-Aware Private Set Intersection, with
  Applications to Fuzzy Matching*, CRYPTO 2022, LNCS, Springer, pp. 323–352,
  doi:10.1007/978-3-031-15802-5_12, OpenAlex:W4312944809.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.PrivateSetIntersection.LSHFilterPSI

open scoped ENNReal Cslib.Probability.PMF
open Cslib.Probability

/-! ### Section 1: Amplified `(k, L)` banded locality-sensitive hashing -/

section BandedLSH

variable {ι Point β : Type*}

/-- Collision probability of `(k, L)` banded LSH: `L` independent OR-bands, each concatenating
`k` independent AND-rows drawn from `(seed, hash)`. -/
@[expose] noncomputable def bandedCollisionProb (seed : PMF ι) (hash : ι → Point → β)
    (k L : ℕ) (x y : Point) : ℝ :=
  orCollisionProb (Cslib.Probability.PMF.iid seed k) (andHash hash k) L x y

/-- Exact S-curve formula for `(k, L)` banded LSH collision probability. -/
theorem bandedCollisionProb_eq_sCurve (seed : PMF ι) (hash : ι → Point → β)
    (k L : ℕ) (x y : Point) :
    bandedCollisionProb seed hash k L x y = sCurve k L (collisionProb seed hash x y) :=
  orCollisionProb_andHash seed hash k L x y

/-- Banded `(k, L)` LSH amplifies a `(near, far, p₁, p₂)`-sensitive family to
`(near, far, sCurve k L p₁, sCurve k L p₂)`. -/
theorem bandedLSH_isLocalitySensitive {seed : PMF ι} {hash : ι → Point → β}
    {near far : Point → Point → Prop} {p₁ p₂ : ℝ}
    (h : IsLocalitySensitive (collisionProb seed hash) near far p₁ p₂)
    (hp₁ : 0 ≤ p₁) (hp₂ : p₂ ≤ 1) (k L : ℕ) :
    IsLocalitySensitive (bandedCollisionProb seed hash k L) near far
      (sCurve k L p₁) (sCurve k L p₂) :=
  h.banded hp₁ hp₂ k L

/-- Near pairs collide in at least one of the `L` bands with probability at least
`sCurve k L p₁`. -/
theorem bandedLSH_near_ge {seed : PMF ι} {hash : ι → Point → β}
    {near far : Point → Point → Prop} {p₁ p₂ : ℝ}
    (h : IsLocalitySensitive (collisionProb seed hash) near far p₁ p₂)
    (hp₁ : 0 ≤ p₁) (k L : ℕ) {x y : Point} (hxy : near x y) :
    sCurve k L p₁ ≤ bandedCollisionProb seed hash k L x y := by
  rw [bandedCollisionProb_eq_sCurve]
  exact sCurve_mono hp₁ (h.le_of_near x y hxy) (collisionProb_le_one _ _ _ _)

/-- Near pairs miss all `L` bands with probability at most `(1 - p₁ ^ k) ^ L`. -/
theorem bandedLSH_near_miss_le {seed : PMF ι} {hash : ι → Point → β}
    {near far : Point → Point → Prop} {p₁ p₂ : ℝ}
    (h : IsLocalitySensitive (collisionProb seed hash) near far p₁ p₂)
    (hp₁ : 0 ≤ p₁) (k L : ℕ) {x y : Point} (hxy : near x y) :
    1 - bandedCollisionProb seed hash k L x y ≤ (1 - p₁ ^ k) ^ L := by
  have hge := bandedLSH_near_ge h hp₁ k L hxy
  rw [sCurve] at hge
  linarith

/-- Far pairs collide in some band with probability at most `sCurve k L p₂`. -/
theorem bandedLSH_far_le {seed : PMF ι} {hash : ι → Point → β}
    {near far : Point → Point → Prop} {p₁ p₂ : ℝ}
    (h : IsLocalitySensitive (collisionProb seed hash) near far p₁ p₂)
    (hp₂ : p₂ ≤ 1) (k L : ℕ) {x y : Point} (hxy : far x y) :
    bandedCollisionProb seed hash k L x y ≤ sCurve k L p₂ := by
  rw [bandedCollisionProb_eq_sCurve]
  exact sCurve_mono (collisionProb_nonneg _ _ _ _) (h.le_of_far x y hxy) hp₂

/-- Far pairs collide in some band with probability at most `L * p₂ ^ k`. -/
theorem bandedLSH_far_le_mul {seed : PMF ι} {hash : ι → Point → β}
    {near far : Point → Point → Prop} {p₁ p₂ : ℝ}
    (h : IsLocalitySensitive (collisionProb seed hash) near far p₁ p₂)
    (hp₂ : p₂ ≤ 1) (k L : ℕ) {x y : Point} (hxy : far x y) :
    bandedCollisionProb seed hash k L x y ≤ (L : ℝ) * p₂ ^ k := by
  rw [bandedCollisionProb_eq_sCurve]
  exact sCurve_le (collisionProb_nonneg _ _ _ _) (h.le_of_far x y hxy) hp₂

/-- Banded `(k, L)` bit-sampling LSH for Hamming distance on `n → β`. -/
theorem bandedLSH_bitSampling {n : Type*} [Fintype n] [Nonempty n] [DecidableEq β]
    {r₁ r₂ : ℝ} (hr₁ : r₁ ≤ Fintype.card n) (hr₂ : 0 ≤ r₂) (k L : ℕ) :
    IsLocalitySensitive
      (bandedCollisionProb (PMF.uniformOfFintype n) (fun i (z : n → β) => z i) k L)
      (fun x y => (hammingDist x y : ℝ) ≤ r₁) (fun x y => r₂ ≤ (hammingDist x y : ℝ))
      (sCurve k L (1 - r₁ / Fintype.card n)) (sCurve k L (1 - r₂ / Fintype.card n)) := by
  have hcard : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hp₁ : 0 ≤ 1 - r₁ / Fintype.card n := by
    rw [sub_nonneg, div_le_one hcard]
    exact hr₁
  have hp₂ : 1 - r₂ / Fintype.card n ≤ 1 := by
    have : 0 ≤ r₂ / Fintype.card n := div_nonneg hr₂ hcard.le
    linarith
  exact bandedLSH_isLocalitySensitive (isLocalitySensitive_bitSampling (n := n) (β := β) r₁ r₂)
    hp₁ hp₂ k L

/-- Far-pair upper bound `L * (1 - r₂ / |n|) ^ k` for banded bit-sampling LSH. -/
theorem bandedLSH_bitSampling_far_le_mul {n : Type*} [Fintype n] [Nonempty n] [DecidableEq β]
    {r₂ : ℝ} (hr₂ : 0 ≤ r₂) (k L : ℕ) {x y : n → β} (hxy : r₂ ≤ (hammingDist x y : ℝ)) :
    bandedCollisionProb (PMF.uniformOfFintype n) (fun i (z : n → β) => z i) k L x y ≤
      (L : ℝ) * (1 - r₂ / Fintype.card n) ^ k := by
  have hcard : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hp₂ : 1 - r₂ / Fintype.card n ≤ 1 := by
    have : 0 ≤ r₂ / Fintype.card n := div_nonneg hr₂ hcard.le
    linarith
  exact bandedLSH_far_le_mul (isLocalitySensitive_bitSampling (n := n) (β := β) 0 r₂)
    hp₂ k L hxy

end BandedLSH

/-! ### Section 2: Partitioned compact Bloom filter and Bose et al. (2008) counterexample -/

section BloomFilter

/-- A partitioned Bloom filter consisting of `h` disjoint bit slices of length `m'` each. -/
structure PartBloomFilter (h m' : ℕ) where
  /-- `bits t r = true` iff position `r` in slice `t` is set. -/
  bits : Fin h → Fin m' → Bool
  deriving DecidableEq

instance (h m' : ℕ) : Fintype (PartBloomFilter h m') :=
  Fintype.ofEquiv (Fin h → Fin m' → Bool)
    { toFun := PartBloomFilter.mk
      invFun := PartBloomFilter.bits
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Total bit length of a partitioned Bloom filter (`h` slices of `m'` bits each). -/
@[expose] def PartBloomFilter.bitCount {h m' : ℕ} (_ : PartBloomFilter h m') : ℕ :=
  Fintype.card (Fin h × Fin m')

/-- A partitioned Bloom filter with `h` slices of length `m'` stores `h * m'` bits. -/
theorem PartBloomFilter.bitCount_eq {h m' : ℕ} (F : PartBloomFilter h m') :
    F.bitCount = h * m' := by
  simp [PartBloomFilter.bitCount]

/-- Insert a finite set `S` into a partitioned Bloom filter using per-slice hashes `H`. -/
@[expose] def partBloomInsert {Bucket : Type*} {h m' : ℕ}
    (H : Fin h → Bucket → Fin m') (S : Finset Bucket) : PartBloomFilter h m' where
  bits t r := decide (∃ s ∈ S, H t s = r)

/-- Query whether bucket `b` has its hashed position set in every slice of `F`. -/
@[expose] def partBloomQuery {Bucket : Type*} {h m' : ℕ}
    (H : Fin h → Bucket → Fin m') (F : PartBloomFilter h m') (b : Bucket) : Bool :=
  decide (∀ t : Fin h, F.bits t (H t b) = true)

/-- Membership test characterization for a partitioned Bloom filter built from `S`. -/
theorem partBloomQuery_insert_iff {Bucket : Type*} {h m' : ℕ}
    (H : Fin h → Bucket → Fin m') (S : Finset Bucket) (b : Bucket) :
    partBloomQuery H (partBloomInsert H S) b = true ↔
      ∀ t : Fin h, ∃ s ∈ S, H t s = H t b := by
  simp [partBloomQuery, partBloomInsert]

/-- Zero false negatives: every inserted bucket `b ∈ S` is accepted by `partBloomQuery`. -/
theorem partBloomQuery_insert_true {Bucket : Type*} {h m' : ℕ}
    (H : Fin h → Bucket → Fin m') (S : Finset Bucket) {b : Bucket} (hb : b ∈ S) :
    partBloomQuery H (partBloomInsert H S) b = true := by
  rw [partBloomQuery_insert_iff]
  intro t
  exact ⟨b, hb, rfl⟩

/-- Exact cardinality of functions on `insert b S` avoiding the value at `b` on all of `S`. -/
private theorem card_avoiding_on_insert {Bucket : Type*} [DecidableEq Bucket]
    (m' : ℕ) (S : Finset Bucket) {b : Bucket} (hb : b ∉ S) :
    (Finset.univ.filter (fun g : ↥(insert b S) → Fin m' =>
      ∀ s ∈ S, ∀ hs : s ∈ insert b S,
        g ⟨s, hs⟩ ≠ g ⟨b, Finset.mem_insert_self b S⟩)).card =
      m' * (m' - 1) ^ S.card := by
  classical
  let e : (Σ v : Fin m', (↥S → {r : Fin m' // r ≠ v})) ≃
      {g : ↥(insert b S) → Fin m' //
        ∀ s ∈ S, ∀ hs : s ∈ insert b S,
          g ⟨s, hs⟩ ≠ g ⟨b, Finset.mem_insert_self b S⟩} :=
    { toFun := fun ⟨v, f⟩ =>
        ⟨fun x => if hxb : x.1 = b then v else f ⟨x.1, by
            rcases Finset.mem_insert.mp x.2 with h | h
            · exact absurd h hxb
            · exact h⟩, by
          intro s hs hsi
          have hsb : s ≠ b := fun h => hb (h ▸ hs)
          simp only [hsb, ↓reduceDIte]
          exact (f ⟨s, hs⟩).2⟩
      invFun := fun ⟨g, hg⟩ =>
        ⟨g ⟨b, Finset.mem_insert_self b S⟩, fun s =>
          ⟨g ⟨s.1, Finset.mem_insert_of_mem s.2⟩,
            hg s.1 s.2 (Finset.mem_insert_of_mem s.2)⟩⟩
      left_inv := by
        rintro ⟨v, f⟩
        refine Sigma.ext (by simp) ?_
        refine Function.hfunext rfl fun s₁ s₂ hs => ?_
        cases hs
        have hsb : s₁.1 ≠ b := fun h => hb (h ▸ s₁.2)
        refine (Subtype.heq_iff_coe_eq fun _ => by simp).mpr ?_
        simp [hsb]
      right_inv := by
        rintro ⟨g, hg⟩
        refine Subtype.ext (funext fun x => ?_)
        by_cases hxb : x.1 = b
        · simp only [hxb, ↓reduceDIte]
          exact congrArg g (Subtype.ext hxb.symm)
        · simp [hxb] }
  rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_sigma]
  have hterm : ∀ v : Fin m', Fintype.card (↥S → {r : Fin m' // r ≠ v}) = (m' - 1) ^ S.card := by
    intro v
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_fin]
  simp [hterm]

/-- Single-slice non-collision probability for `b ∉ S` under a uniform hash `Bucket → Fin m'`. -/
private theorem singleSlice_miss_prob_eq {Bucket : Type*} [Fintype Bucket] [DecidableEq Bucket]
    (m' : ℕ) [NeZero m'] (S : Finset Bucket) {b : Bucket} (hb : b ∉ S) :
    ((PMF.uniformOfFintype (Bucket → Fin m')).toOuterMeasure
      {f : Bucket → Fin m' | ∀ s ∈ S, f s ≠ f b}).toReal =
      (1 - 1 / (m' : ℝ)) ^ S.card := by
  classical
  let I : Finset Bucket := insert b S
  let E : Set (↥I → Fin m') :=
    {g | ∀ s ∈ S, ∀ hs : s ∈ I, g ⟨s, hs⟩ ≠ g ⟨b, Finset.mem_insert_self b S⟩}
  have hpre : {f : Bucket → Fin m' | ∀ s ∈ S, f s ≠ f b} = I.restrict ⁻¹' E := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, Finset.restrict]
    constructor
    · intro hf s hs _; exact hf s hs
    · intro hg s hs; exact hg s hs (Finset.mem_insert_of_mem hs)
  rw [hpre, ← PMF.toOuterMeasure_map_apply,
    Cslib.Probability.PMF.uniformOfFintype_pi_map_restrict I,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hcardE : (Finset.univ.filter (· ∈ E)).card = m' * (m' - 1) ^ S.card := by
    convert card_avoiding_on_insert m' S hb
  have hcardU : Fintype.card (↥I → Fin m') = m' ^ (S.card + 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Finset.card_insert_of_notMem hb]
  rw [hcardE, hcardU]
  have hm'pos : (0 : ℝ) < m' := Nat.cast_pos.mpr (NeZero.pos m')
  have hm'1 : 1 ≤ m' := NeZero.one_le
  have hsub : ((m' - 1 : ℕ) : ℝ) = (m' : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) hm'1
  push_cast [hsub]
  rw [pow_succ', mul_div_mul_left _ _ hm'pos.ne', ← div_pow, sub_div, div_self hm'pos.ne']

/-- Single-slice collision probability for `b ∉ S` under a uniform hash `Bucket → Fin m'`. -/
private theorem singleSlice_hit_prob_eq {Bucket : Type*} [Fintype Bucket] [DecidableEq Bucket]
    (m' : ℕ) [NeZero m'] (S : Finset Bucket) {b : Bucket} (hb : b ∉ S) :
    ((PMF.uniformOfFintype (Bucket → Fin m')).toOuterMeasure
      {f : Bucket → Fin m' | ∃ s ∈ S, f s = f b}).toReal =
      1 - (1 - 1 / (m' : ℝ)) ^ S.card := by
  have hcompl : ({f : Bucket → Fin m' | ∃ s ∈ S, f s = f b})ᶜ =
      {f : Bucket → Fin m' | ∀ s ∈ S, f s ≠ f b} := by
    ext f
    simp
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (PMF.uniformOfFintype (Bucket → Fin m')) {f : Bucket → Fin m' | ∃ s ∈ S, f s = f b}
  rw [hcompl, singleSlice_miss_prob_eq m' S hb] at hadd
  linarith

/-- Exact false-positive probability of a partitioned Bloom filter with `h` independent slices of
size `m'`: for `b ∉ S`, `Pr[query (insert S) b = true] = (1 - (1 - 1 / m') ^ |S|) ^ h`. -/
theorem partBloom_fp_prob_eq {Bucket : Type*} [Fintype Bucket] [DecidableEq Bucket]
    (h m' : ℕ) [NeZero m'] (S : Finset Bucket) {b : Bucket} (hb : b ∉ S) :
    ((PMF.uniformOfFintype (Fin h → Bucket → Fin m')).toOuterMeasure
      {H | partBloomQuery H (partBloomInsert H S) b = true}).toReal =
      (1 - (1 - 1 / (m' : ℝ)) ^ S.card) ^ h := by
  have hset : {H : Fin h → Bucket → Fin m' | partBloomQuery H (partBloomInsert H S) b = true} =
      {H | ∀ t : Fin h, H t ∈ {f : Bucket → Fin m' | ∃ s ∈ S, f s = f b}} := by
    ext H
    simp [partBloomQuery_insert_iff]
  rw [← Cslib.Probability.PMF.iid_uniformOfFintype, hset,
    Cslib.Probability.PMF.toOuterMeasure_iid_forall, ENNReal.toReal_pow,
    singleSlice_hit_prob_eq m' S hb]

/-- Monotonicity of the partitioned Bloom filter false-positive formula in the inserted set size:
fewer inserted buckets (for example due to LSH bucket collisions) can only reduce the FP rate. -/
theorem partBloom_fp_mono_card {m' : ℕ} [NeZero m'] {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (h : ℕ) :
    (1 - (1 - 1 / (m' : ℝ)) ^ N₁) ^ h ≤ (1 - (1 - 1 / (m' : ℝ)) ^ N₂) ^ h := by
  have hm'1 : (1 : ℝ) ≤ m' := by exact_mod_cast (NeZero.one_le (n := m'))
  have hbase0 : 0 ≤ 1 - 1 / (m' : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    exact hm'1
  have hbase1 : 1 - 1 / (m' : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (m' : ℝ) := by positivity
    linarith
  have hpow : (1 - 1 / (m' : ℝ)) ^ N₂ ≤ (1 - 1 / (m' : ℝ)) ^ N₁ :=
    pow_le_pow_of_le_one hbase0 hbase1 hN
  have hnonneg : 0 ≤ 1 - (1 - 1 / (m' : ℝ)) ^ N₁ :=
    sub_nonneg.mpr (pow_le_one₀ hbase0 hbase1)
  exact pow_le_pow_left₀ hnonneg (by linarith) h

/-- Bernoulli upper bound on the partitioned Bloom filter false-positive probability:
`(1 - (1 - 1 / m') ^ |S|) ^ h ≤ (|S| / m') ^ h`. -/
theorem partBloom_fp_prob_le {Bucket : Type*} [Fintype Bucket] [DecidableEq Bucket]
    (h m' : ℕ) [NeZero m'] (S : Finset Bucket) {b : Bucket} (hb : b ∉ S) :
    ((PMF.uniformOfFintype (Fin h → Bucket → Fin m')).toOuterMeasure
      {H | partBloomQuery H (partBloomInsert H S) b = true}).toReal ≤
      ((S.card : ℝ) / (m' : ℝ)) ^ h := by
  rw [partBloom_fp_prob_eq h m' S hb]
  have hm'1 : (1 : ℝ) ≤ m' := by exact_mod_cast (NeZero.one_le (n := m'))
  have hbase0 : 0 ≤ 1 - 1 / (m' : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    exact hm'1
  have hbase1 : 1 - 1 / (m' : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (m' : ℝ) := by positivity
    linarith
  have hbern := one_add_mul_le_pow (a := -(1 / (m' : ℝ))) (by linarith) S.card
  have hsub : 1 - (1 - 1 / (m' : ℝ)) ^ S.card ≤ (S.card : ℝ) / (m' : ℝ) := by
    have : 1 + (S.card : ℝ) * -(1 / (m' : ℝ)) = 1 - (S.card : ℝ) / (m' : ℝ) := by ring
    have hneg : 1 + -(1 / (m' : ℝ)) = 1 - 1 / (m' : ℝ) := by ring
    rw [hneg, this] at hbern
    linarith
  exact pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ hbase0 hbase1)) hsub h

/-- An unpartitioned (classical) Bloom filter sharing one `m`-bit array across all `h` hashes. -/
structure UnpartBloomFilter (m : ℕ) where
  /-- `bits r = true` iff position `r` in the shared bit array is set. -/
  bits : Fin m → Bool
  deriving DecidableEq

/-- Insert a finite set `S` into an unpartitioned `m`-bit Bloom filter using `h` hashes `H`. -/
@[expose] def unpartBloomInsert {Bucket : Type*} {h m : ℕ}
    (H : Fin h → Bucket → Fin m) (S : Finset Bucket) : UnpartBloomFilter m where
  bits r := decide (∃ t : Fin h, ∃ s ∈ S, H t s = r)

/-- Query whether all `h` hashed positions of `b` are set in the unpartitioned filter `F`. -/
@[expose] def unpartBloomQuery {Bucket : Type*} {h m : ℕ}
    (H : Fin h → Bucket → Fin m) (F : UnpartBloomFilter m) (b : Bucket) : Bool :=
  decide (∀ t : Fin h, F.bits (H t b) = true)

/-- Zero false negatives for an unpartitioned Bloom filter. -/
theorem unpartBloomQuery_insert_true {Bucket : Type*} {h m : ℕ}
    (H : Fin h → Bucket → Fin m) (S : Finset Bucket) {b : Bucket} (hb : b ∈ S) :
    unpartBloomQuery H (unpartBloomInsert H S) b = true := by
  simp only [unpartBloomQuery, unpartBloomInsert, decide_eq_true_eq]
  intro t
  exact ⟨t, b, hb, rfl⟩

/-- **Bose et al. (2008) counterexample**: for an unpartitioned Bloom filter with `m = 2` bits,
`h = 2` independent uniform hashes, and `N = 1` inserted item (`S = {0}`, query `b = 1 ∉ S`),
the exact false-positive probability is `10 / 16 = 5 / 8`, which strictly exceeds the textbook
formula `(1 - (1 - 1 / 2) ^ (2 * 1)) ^ 2 = 9 / 16` because query-hash collisions `H 0 b = H 1 b`
correlate the two lookups. -/
theorem bose_unpartitioned_bloom_counterexample :
    let S : Finset (Fin 2) := {0}
    let b : Fin 2 := 1
    b ∉ S ∧
    ((PMF.uniformOfFintype (Fin 2 → Fin 2 → Fin 2)).toOuterMeasure
      {H | unpartBloomQuery H (unpartBloomInsert H S) b = true}).toReal = 5 / 8 ∧
    (1 - (1 - 1 / (2 : ℝ)) ^ (2 * S.card)) ^ 2 = 9 / 16 ∧
    (1 - (1 - 1 / (2 : ℝ)) ^ (2 * S.card)) ^ 2 <
      ((PMF.uniformOfFintype (Fin 2 → Fin 2 → Fin 2)).toOuterMeasure
        {H | unpartBloomQuery H (unpartBloomInsert H S) b = true}).toReal := by
  dsimp only
  have hb : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  have hcount :
      (Finset.univ.filter (fun H : Fin 2 → Fin 2 → Fin 2 =>
        unpartBloomQuery H (unpartBloomInsert H ({0} : Finset (Fin 2))) 1 = true)).card = 10 := by
    decide
  have hcard : Fintype.card (Fin 2 → Fin 2 → Fin 2) = 16 := by decide
  have hprob :
      ((PMF.uniformOfFintype (Fin 2 → Fin 2 → Fin 2)).toOuterMeasure
        {H | unpartBloomQuery H (unpartBloomInsert H ({0} : Finset (Fin 2))) 1 = true}).toReal =
        5 / 8 := by
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    have hfilt :
        (Finset.univ.filter (· ∈ {H : Fin 2 → Fin 2 → Fin 2 |
          unpartBloomQuery H (unpartBloomInsert H ({0} : Finset (Fin 2))) 1 = true})).card = 10 :=
      hcount
    rw [hfilt, hcard]
    norm_num
  have hbook : (1 - (1 - 1 / (2 : ℝ)) ^ (2 * ({0} : Finset (Fin 2)).card)) ^ 2 = 9 / 16 := by
    norm_num
  refine ⟨hb, hprob, hbook, ?_⟩
  rw [hprob, hbook]
  norm_num

end BloomFilter

/-! ### Section 3: Composed LSH + partitioned Bloom filter unbalanced fuzzy PSI -/

section LSHFilterPSIProtocol

/-- Complete server-side view of `lshFilterFPSI`: the server's setup randomness (LSH seeds,
filter hashes, per-band bijective OPRF keys), the offline filters sent to the client, and the
`n * L` blinded online OPRF queries received from the client. -/
structure FPSIServerView (ι β G : Type*) (k L h m' n : ℕ) where
  /-- Banded `(k, L)` LSH seeds. -/
  lshSeeds : Fin L → Fin k → ι
  /-- Independent partitioned Bloom filter hash functions per band. -/
  filterH : Fin L → Fin h → (Fin k → β) → Fin m'
  /-- Secret per-band bijective ideal OPRF keys. -/
  oprf : Fin L → Equiv.Perm (Fin k → β)
  /-- Offline partitioned Bloom filters sent from server to client. -/
  offlineFilters : Fin L → PartBloomFilter h m'
  /-- Blinded online OPRF bucket queries received from the client. -/
  onlineQueries : Fin n → Fin L → G

instance {ι β G : Type*} [Fintype ι] [Fintype β] [DecidableEq β] [Fintype G]
    (k L h m' n : ℕ) : Fintype (FPSIServerView ι β G k L h m' n) := by
  letI : Fintype (Fin L → Fin k → ι) := inferInstance
  letI : Fintype (Fin L → Fin h → (Fin k → β) → Fin m') := inferInstance
  letI : Fintype (Fin L → Equiv.Perm (Fin k → β)) := inferInstance
  letI : Fintype (Fin L → PartBloomFilter h m') := inferInstance
  letI : Fintype (Fin n → Fin L → G) := inferInstance
  exact Fintype.ofEquiv
    ((((Fin L → Fin k → ι) × (Fin L → Fin h → (Fin k → β) → Fin m')) ×
      ((Fin L → Equiv.Perm (Fin k → β)) × (Fin L → PartBloomFilter h m'))) ×
      (Fin n → Fin L → G))
    { toFun := fun t => ⟨t.1.1.1, t.1.1.2, t.1.2.1, t.1.2.2, t.2⟩
      invFun := fun v => (((v.lshSeeds, v.filterH), (v.oprf, v.offlineFilters)), v.onlineQueries)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Joint execution transcript of `lshFilterFPSI`, coupling the server's complete view with the
client's fuzzy membership output vector. -/
structure FPSIExecution (ι β G : Type*) (k L h m' n : ℕ) where
  /-- Server's view (setup state, offline filters, and blinded online queries). -/
  serverView : FPSIServerView ι β G k L h m' n
  /-- Client's per-element fuzzy match decision vector. -/
  clientOutput : Fin n → Bool

/-- Total offline filter bits transmitted from the server to the client (`L` filters of
`h * m'` bits each). -/
@[expose] def FPSIExecution.offlineFilterBits {ι β G : Type*} {k L h m' n : ℕ}
    (exec : FPSIExecution ι β G k L h m' n) : ℕ :=
  ∑ j : Fin L, (exec.serverView.offlineFilters j).bitCount

/-- Total online OPRF-bucket queries transmitted by the client (`n` items across `L` bands). -/
@[expose] def FPSIExecution.onlineQueryCount {ι β G : Type*} {k L h m' n : ℕ}
    (_ : FPSIExecution ι β G k L h m' n) : ℕ :=
  ∑ _i : Fin n, ∑ _j : Fin L, (1 : ℕ)

/-- Exact communication complexity of `lshFilterFPSI`: `L * h * m'` offline filter bits
(independent of client set size `n`) and `n * L` online OPRF-bucket queries (independent of
server set size `|X|`). -/
theorem lshFilterFPSI_comm_eq {ι β G : Type*} {k L h m' n : ℕ}
    (exec : FPSIExecution ι β G k L h m' n) :
    exec.offlineFilterBits = L * h * m' ∧ exec.onlineQueryCount = n * L := by
  constructor
  · simp [FPSIExecution.offlineFilterBits, PartBloomFilter.bitCount_eq, mul_assoc]
  · simp [FPSIExecution.onlineQueryCount]

/-- Offline partitioned Bloom filters built for `X` under `(lshSeeds, oprf, filterH)`. -/
private def mkOfflineFilters {ι Point β : Type*} [DecidableEq β] {k L h m' : ℕ}
    (hash : ι → Point → β) (X : Finset Point)
    (lshSeeds : Fin L → Fin k → ι) (oprf : Fin L → Equiv.Perm (Fin k → β))
    (filterH : Fin L → Fin h → (Fin k → β) → Fin m') : Fin L → PartBloomFilter h m' :=
  fun j => partBloomInsert (filterH j)
    (X.image fun x => oprf j (andHash hash k (lshSeeds j) x))

/-- Deterministic assembly of an `FPSIExecution` from all sampled randomness. -/
private def mkFPSIExec {ι Point β G : Type*} [DecidableEq β] [AddCommGroup G] {k L h m' n : ℕ}
    (hash : ι → Point → β) (encode : (Fin k → β) → G)
    (X : Finset Point) (Y : Fin n → Point)
    (lshSeeds : Fin L → Fin k → ι) (oprf : Fin L → Equiv.Perm (Fin k → β))
    (filterH : Fin L → Fin h → (Fin k → β) → Fin m') (blinds : Fin n → Fin L → G) :
    FPSIExecution ι β G k L h m' n :=
  let offlineFilters := mkOfflineFilters hash X lshSeeds oprf filterH
  let onlineQueries : Fin n → Fin L → G := fun i j =>
    encode (andHash hash k (lshSeeds j) (Y i)) + blinds i j
  let clientOutput : Fin n → Bool := fun i =>
    decide (∃ j : Fin L,
      partBloomQuery (filterH j) (offlineFilters j)
        (oprf j (andHash hash k (lshSeeds j) (Y i))) = true)
  ⟨⟨lshSeeds, filterH, oprf, offlineFilters, onlineQueries⟩, clientOutput⟩

/-- Unified execution distribution of unbalanced LSH + partitioned Bloom filter fuzzy PSI in the
ideal blinded-OPRF hybrid model. The server inserts OPRF-mapped `(k, L)` banded LSH buckets of `X`
into `L` independent partitioned Bloom filters (offline), and the client submits `n * L` uniformly
blinded OPRF queries for `Y` (online) and tests each returned OPRF token against the offline
filters. -/
noncomputable def lshFilterFPSI {ι Point β G : Type*} [Fintype β] [DecidableEq β]
    [AddCommGroup G] [Fintype G]
    (seed : PMF ι) (hash : ι → Point → β) (k L h m' n : ℕ) [NeZero m']
    (encode : (Fin k → β) → G) (X : Finset Point) (Y : Fin n → Point) :
    PMF (FPSIExecution ι β G k L h m' n) :=
  (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid seed k) L).bind fun lshSeeds =>
    (Cslib.Probability.PMF.iid (PMF.uniformOfFintype (Equiv.Perm (Fin k → β))) L).bind
      fun oprf =>
        (Cslib.Probability.PMF.iid (PMF.uniformOfFintype (Fin h → (Fin k → β) → Fin m')) L).bind
          fun filterH =>
            (PMF.uniformOfFintype (Fin n → Fin L → G)).map fun blinds =>
              mkFPSIExec hash encode X Y lshSeeds oprf filterH blinds

/-- Server-view simulator for `lshFilterFPSI`: depends only on the server's own input `X` and the
public client set size `n` (not on the client's points `Y`), sampling independent uniform dummy
online queries. -/
noncomputable def lshFilterFPSIServerSim {ι Point β G : Type*} [Fintype β] [DecidableEq β]
    [AddCommGroup G] [Fintype G]
    (seed : PMF ι) (hash : ι → Point → β) (k L h m' n : ℕ) [NeZero m']
    (X : Finset Point) :
    PMF (FPSIServerView ι β G k L h m' n) :=
  (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid seed k) L).bind fun lshSeeds =>
    (Cslib.Probability.PMF.iid (PMF.uniformOfFintype (Equiv.Perm (Fin k → β))) L).bind
      fun oprf =>
        (Cslib.Probability.PMF.iid (PMF.uniformOfFintype (Fin h → (Fin k → β) → Fin m')) L).bind
          fun filterH =>
            (PMF.uniformOfFintype (Fin n → Fin L → G)).map fun onlineQueries =>
              ⟨lshSeeds, filterH, oprf,
                mkOfflineFilters hash X lshSeeds oprf filterH, onlineQueries⟩

/-- Pointwise implication on the support of a `PMF` implies outer-measure monotonicity. -/
private theorem toOuterMeasure_mono_on_support {α : Type*} (p : PMF α) {E F : Set α}
    (h : ∀ a ∈ p.support, a ∈ E → a ∈ F) :
    p.toOuterMeasure E ≤ p.toOuterMeasure F := by
  classical
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun a => ?_
  by_cases hs : a ∈ p.support
  · by_cases hE : a ∈ E
    · simp [hE, h a hs hE]
    · simp [hE]
  · have hz : p a = 0 := (PMF.apply_eq_zero_iff p a).mpr hs
    simp [Set.indicator_apply, hz]

/-- If `x ∈ X` collides with `Y i` in some band `j`, then `mkFPSIExec` outputs `true` at `i`. -/
private theorem mkFPSIExec_clientOutput_true {ι Point β G : Type*} [DecidableEq β]
    [AddCommGroup G] {k L h m' n : ℕ}
    (hash : ι → Point → β) (encode : (Fin k → β) → G)
    (X : Finset Point) (Y : Fin n → Point)
    (lshSeeds : Fin L → Fin k → ι) (oprf : Fin L → Equiv.Perm (Fin k → β))
    (filterH : Fin L → Fin h → (Fin k → β) → Fin m') (blinds : Fin n → Fin L → G)
    {i : Fin n} {x : Point} (hx : x ∈ X) {j : Fin L}
    (hj : andHash hash k (lshSeeds j) x = andHash hash k (lshSeeds j) (Y i)) :
    (mkFPSIExec hash encode X Y lshSeeds oprf filterH blinds).clientOutput i = true := by
  dsimp only [mkFPSIExec]
  rw [decide_eq_true_eq]
  refine ⟨j, ?_⟩
  dsimp only [mkOfflineFilters]
  refine partBloomQuery_insert_true (filterH j) _ ?_
  exact Finset.mem_image.mpr ⟨x, hx, congrArg (oprf j) hj⟩

/-- Probability that `x` and `y` miss in all `L` bands is `(1 - collisionProb(x, y) ^ k) ^ L`. -/
private theorem banded_miss_prob_le {ι Point β : Type*}
    {seed : PMF ι} {hash : ι → Point → β} {near far : Point → Point → Prop} {p₁ p₂ : ℝ}
    (hLSH : IsLocalitySensitive (collisionProb seed hash) near far p₁ p₂)
    (hp₁ : 0 ≤ p₁) (k L : ℕ) {x y : Point} (hnear : near x y) :
    ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid seed k) L).toOuterMeasure
      {s | ∀ j : Fin L, andHash hash k (s j) x ≠ andHash hash k (s j) y}).toReal ≤
      (1 - p₁ ^ k) ^ L := by
  have hset : {s : Fin L → Fin k → ι | ∀ j : Fin L, andHash hash k (s j) x ≠ andHash hash k (s j) y}
      = {s | ∀ j : Fin L, s j ∈ {t | andHash hash k t x ≠ andHash hash k t y}} := rfl
  rw [hset, Cslib.Probability.PMF.toOuterMeasure_iid_forall, ENNReal.toReal_pow]
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (Cslib.Probability.PMF.iid seed k) {t : Fin k → ι | andHash hash k t x = andHash hash k t y}
  have hne : ({t : Fin k → ι | andHash hash k t x = andHash hash k t y})ᶜ =
      {t : Fin k → ι | andHash hash k t x ≠ andHash hash k t y} := by
    ext t; simp
  rw [hne] at hadd
  have hcoll : ((Cslib.Probability.PMF.iid seed k).toOuterMeasure
      {t : Fin k → ι | andHash hash k t x = andHash hash k t y}).toReal =
      collisionProb seed hash x y ^ k := collisionProb_andHash seed hash k x y
  have hsingle : ((Cslib.Probability.PMF.iid seed k).toOuterMeasure
      {t : Fin k → ι | andHash hash k t x ≠ andHash hash k t y}).toReal =
      1 - collisionProb seed hash x y ^ k := by linarith
  rw [hsingle]
  have hpow := pow_le_pow_left₀ hp₁ (hLSH.le_of_near x y hnear) k
  have hle1 : collisionProb seed hash x y ^ k ≤ 1 :=
    pow_le_one₀ (collisionProb_nonneg _ _ _ _) (collisionProb_le_one _ _ _ _)
  exact pow_le_pow_left₀ (by linarith) (by linarith) L

/-- **False-negative match rate (FNMR)**: if `x ∈ X` is near `Y i`, the zero-false-negative
partitioned Bloom filter introduces no additional misses, so the client outputs `false` for `Y i`
with probability at most `(1 - p₁ ^ k) ^ L`. -/
theorem lshFilterFPSI_fnmr_le {ι Point β G : Type*} [Fintype β] [DecidableEq β]
    [AddCommGroup G] [Fintype G]
    {seed : PMF ι} {hash : ι → Point → β} {near far : Point → Point → Prop} {p₁ p₂ : ℝ}
    (hLSH : IsLocalitySensitive (collisionProb seed hash) near far p₁ p₂)
    (hp₁ : 0 ≤ p₁) (k L h m' n : ℕ) [NeZero m'] (encode : (Fin k → β) → G)
    (X : Finset Point) (Y : Fin n → Point) {i : Fin n} {x : Point}
    (hx : x ∈ X) (hnear : near x (Y i)) :
    ((lshFilterFPSI seed hash k L h m' n encode X Y).toOuterMeasure
      {exec | exec.clientOutput i = false}).toReal ≤ (1 - p₁ ^ k) ^ L := by
  let pre : Set (Fin L → Fin k → ι) :=
    {s | ∃ j : Fin L, andHash hash k (s j) x = andHash hash k (s j) (Y i)}
  let kernel : (Fin L → Fin k → ι) → PMF (FPSIExecution ι β G k L h m' n) := fun s =>
    (Cslib.Probability.PMF.iid (PMF.uniformOfFintype (Equiv.Perm (Fin k → β))) L).bind
      fun oprf =>
        (Cslib.Probability.PMF.iid (PMF.uniformOfFintype (Fin h → (Fin k → β) → Fin m')) L).bind
          fun filterH =>
            (PMF.uniformOfFintype (Fin n → Fin L → G)).map fun blinds =>
              mkFPSIExec hash encode X Y s oprf filterH blinds
  have hstep : ∀ s ∈ (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid seed k) L).support,
      s ∈ pre → ((kernel s).toOuterMeasure {exec | exec.clientOutput i = false}).toReal ≤ 0 := by
    intro s _ ⟨j, hj⟩
    suffices h0 : (kernel s).toOuterMeasure {exec | exec.clientOutput i = false} = 0 by
      rw [h0, ENNReal.toReal_zero]
    refine le_antisymm ?_ zero_le
    refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun oprf => ?_
    refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun filterH => ?_
    rw [PMF.toOuterMeasure_map_apply]
    have hempty : (mkFPSIExec hash encode X Y s oprf filterH) ⁻¹'
        {exec | exec.clientOutput i = false} = ∅ := by
      ext blinds
      simp [mkFPSIExec_clientOutput_true hash encode X Y s oprf filterH blinds hx hj]
    rw [hempty, MeasureTheory.measure_empty]
  have hfail := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
    (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid seed k) L) kernel pre
    {exec | exec.clientOutput i = false} le_rfl hstep
  have hpreC : preᶜ = {s : Fin L → Fin k → ι |
      ∀ j : Fin L, andHash hash k (s j) x ≠ andHash hash k (s j) (Y i)} := by
    ext s; simp [pre]
  rw [hpreC] at hfail
  change ((lshFilterFPSI seed hash k L h m' n encode X Y).toOuterMeasure
    {exec | exec.clientOutput i = false}).toReal ≤ _ at hfail
  linarith [banded_miss_prob_le hLSH hp₁ k L hnear]

/-- Union bound on single-band LSH collisions against `X` when `y` is far from every `x ∈ X`. -/
private theorem singleBand_lsh_collision_le {ι Point β : Type*}
    {seed : PMF ι} {hash : ι → Point → β} {near far : Point → Point → Prop} {p₁ p₂ : ℝ}
    (hLSH : IsLocalitySensitive (collisionProb seed hash) near far p₁ p₂)
    (k : ℕ) (X : Finset Point) (y : Point) (hfar : ∀ x ∈ X, far x y) :
    ((Cslib.Probability.PMF.iid seed k).toOuterMeasure
      {s | ∃ x ∈ X, andHash hash k s x = andHash hash k s y}).toReal ≤
      (X.card : ℝ) * p₂ ^ k := by
  have hUnion : {s : Fin k → ι | ∃ x ∈ X, andHash hash k s x = andHash hash k s y} =
      ⋃ x ∈ X, {s : Fin k → ι | andHash hash k s x = andHash hash k s y} := by
    ext s
    simp
  rw [hUnion]
  calc
    ((Cslib.Probability.PMF.iid seed k).toOuterMeasure
      (⋃ x ∈ X, {s | andHash hash k s x = andHash hash k s y})).toReal
        ≤ ∑ x ∈ X, ((Cslib.Probability.PMF.iid seed k).toOuterMeasure
            {s | andHash hash k s x = andHash hash k s y}).toReal :=
      Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le _ X _
    _ ≤ ∑ _x ∈ X, p₂ ^ k := by
      refine Finset.sum_le_sum fun x hx => ?_
      change collisionProb (Cslib.Probability.PMF.iid seed k) (andHash hash k) x y ≤ p₂ ^ k
      rw [collisionProb_andHash]
      exact pow_le_pow_left₀ (collisionProb_nonneg _ _ _ _) (hLSH.le_of_far x y (hfar x hx)) k
    _ = (X.card : ℝ) * p₂ ^ k := by simp

/-- Given a non-colliding band seed `s`, the OPRF-permuted partitioned Bloom filter falsely accepts
`y` with probability at most `(1 - (1 - 1 / m') ^ |X|) ^ h`. -/
private theorem singleBand_filter_fp_le {ι Point β : Type*} [Fintype β] [DecidableEq β]
    (hash : ι → Point → β) (k h m' : ℕ) [NeZero m'] (X : Finset Point) (y : Point)
    (s : Fin k → ι) (hs : ∀ x ∈ X, andHash hash k s x ≠ andHash hash k s y) :
    (((PMF.uniformOfFintype (Equiv.Perm (Fin k → β))).bind fun π =>
      (PMF.uniformOfFintype (Fin h → (Fin k → β) → Fin m')).map fun H =>
        partBloomQuery H
          (partBloomInsert H (X.image fun x => π (andHash hash k s x)))
          (π (andHash hash k s y))).toOuterMeasure {b | b = true}).toReal ≤
      (1 - (1 - 1 / (m' : ℝ)) ^ X.card) ^ h := by
  let fpErr : ℝ := (1 - (1 - 1 / (m' : ℝ)) ^ X.card) ^ h
  have hm'1 : (1 : ℝ) ≤ m' := by exact_mod_cast (NeZero.one_le (n := m'))
  have hbase0 : 0 ≤ 1 - 1 / (m' : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hm'1
  have hbase1 : 1 - 1 / (m' : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (m' : ℝ) := by positivity
    linarith
  have hfpNonneg : 0 ≤ fpErr :=
    pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hbase0 hbase1)) h
  have hbind : ((PMF.uniformOfFintype (Equiv.Perm (Fin k → β))).bind fun π =>
      (PMF.uniformOfFintype (Fin h → (Fin k → β) → Fin m')).map fun H =>
        partBloomQuery H
          (partBloomInsert H (X.image fun x => π (andHash hash k s x)))
          (π (andHash hash k s y))).toOuterMeasure {b | b = true} ≤ ENNReal.ofReal fpErr := by
    refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun π => ?_
    have hbnot : π (andHash hash k s y) ∉ X.image fun x => π (andHash hash k s x) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨x, hxX, hxeq⟩
      exact hs x hxX (π.injective hxeq)
    rw [PMF.toOuterMeasure_map_apply]
    have hreal : ((PMF.uniformOfFintype (Fin h → (Fin k → β) → Fin m')).toOuterMeasure
        {H | partBloomQuery H
          (partBloomInsert H (X.image fun x => π (andHash hash k s x)))
          (π (andHash hash k s y)) = true}).toReal ≤ fpErr := by
      rw [partBloom_fp_prob_eq h m' _ hbnot]
      exact partBloom_fp_mono_card Finset.card_image_le h
    exact (ENNReal.le_ofReal_iff_toReal_le
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hfpNonneg).mpr hreal
  simpa only [ENNReal.toReal_ofReal hfpNonneg] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hbind

/-- Single-band false-positive upper bound: for `y` far from every `x ∈ X`, one `(k, h, m')` band
accepts `y` with probability at most `|X| * p₂ ^ k + (1 - (1 - 1 / m') ^ |X|) ^ h`. -/
private theorem singleBand_fpr_le {ι Point β : Type*} [Fintype β] [DecidableEq β]
    {seed : PMF ι} {hash : ι → Point → β} {near far : Point → Point → Prop} {p₁ p₂ : ℝ}
    (hLSH : IsLocalitySensitive (collisionProb seed hash) near far p₁ p₂)
    (k h m' : ℕ) [NeZero m'] (X : Finset Point) (y : Point) (hfar : ∀ x ∈ X, far x y) :
    (((Cslib.Probability.PMF.iid seed k).bind fun s =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin k → β))).bind fun π =>
        (PMF.uniformOfFintype (Fin h → (Fin k → β) → Fin m')).map fun H =>
          partBloomQuery H
            (partBloomInsert H (X.image fun x => π (andHash hash k s x)))
            (π (andHash hash k s y))).toOuterMeasure {b | b = true}).toReal ≤
      (X.card : ℝ) * p₂ ^ k + (1 - (1 - 1 / (m' : ℝ)) ^ X.card) ^ h := by
  let pre : Set (Fin k → ι) := {s | ∀ x ∈ X, andHash hash k s x ≠ andHash hash k s y}
  have hm'1 : (1 : ℝ) ≤ m' := by exact_mod_cast (NeZero.one_le (n := m'))
  have hbase0 : 0 ≤ 1 - 1 / (m' : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hm'1
  have hbase1 : 1 - 1 / (m' : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (m' : ℝ) := by positivity
    linarith
  have hfpNonneg : 0 ≤ (1 - (1 - 1 / (m' : ℝ)) ^ X.card) ^ h :=
    pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hbase0 hbase1)) h
  have hfail := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
    (Cslib.Probability.PMF.iid seed k)
    (fun s => (PMF.uniformOfFintype (Equiv.Perm (Fin k → β))).bind fun π =>
      (PMF.uniformOfFintype (Fin h → (Fin k → β) → Fin m')).map fun H =>
        partBloomQuery H
          (partBloomInsert H (X.image fun x => π (andHash hash k s x)))
          (π (andHash hash k s y)))
    pre {b | b = true} hfpNonneg (fun s _ hs => singleBand_filter_fp_le hash k h m' X y s hs)
  have hpreC : preᶜ = {s : Fin k → ι | ∃ x ∈ X, andHash hash k s x = andHash hash k s y} := by
    ext s
    simp [pre]
  rw [hpreC] at hfail
  linarith [singleBand_lsh_collision_le hLSH k X y hfar]

/-- Marginalizing `lshFilterFPSI` to band `j`'s filter query gives the single-band experiment. -/
private theorem bandHit_prob_eq_singleBand {ι Point β G : Type*} [Fintype β] [DecidableEq β]
    [AddCommGroup G] [Fintype G]
    (seed : PMF ι) (hash : ι → Point → β) (k L h m' n : ℕ) [NeZero m']
    (encode : (Fin k → β) → G) (X : Finset Point) (Y : Fin n → Point)
    (i : Fin n) (j : Fin L) :
    (lshFilterFPSI seed hash k L h m' n encode X Y).toOuterMeasure
      {exec | partBloomQuery (exec.serverView.filterH j) (exec.serverView.offlineFilters j)
        (exec.serverView.oprf j (andHash hash k (exec.serverView.lshSeeds j) (Y i))) = true} =
      ((Cslib.Probability.PMF.iid seed k).bind fun s =>
        (PMF.uniformOfFintype (Equiv.Perm (Fin k → β))).bind fun π =>
          (PMF.uniformOfFintype (Fin h → (Fin k → β) → Fin m')).map fun H =>
            partBloomQuery H
              (partBloomInsert H (X.image fun x => π (andHash hash k s x)))
              (π (andHash hash k s (Y i)))).toOuterMeasure {b | b = true} := by
  let evalBand : FPSIExecution ι β G k L h m' n → Bool := fun exec =>
    partBloomQuery (exec.serverView.filterH j) (exec.serverView.offlineFilters j)
      (exec.serverView.oprf j (andHash hash k (exec.serverView.lshSeeds j) (Y i)))
  have hmap : (lshFilterFPSI seed hash k L h m' n encode X Y).map evalBand =
      (Cslib.Probability.PMF.iid seed k).bind fun s =>
        (PMF.uniformOfFintype (Equiv.Perm (Fin k → β))).bind fun π =>
          (PMF.uniformOfFintype (Fin h → (Fin k → β) → Fin m')).map fun H =>
            partBloomQuery H
              (partBloomInsert H (X.image fun x => π (andHash hash k s x)))
              (π (andHash hash k s (Y i))) := by
    simp only [lshFilterFPSI, evalBand, mkFPSIExec, mkOfflineFilters, PMF.map_bind, PMF.map_comp,
      Function.comp_def]
    conv_rhs =>
      rw [← Cslib.Probability.PMF.iid_map_eval (Cslib.Probability.PMF.iid seed k) j, PMF.bind_map]
    refine congrArg ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid seed k) L).bind ·) ?_
    funext s
    dsimp only [Function.comp_def]
    conv_rhs =>
      rw [← Cslib.Probability.PMF.iid_map_eval
        (PMF.uniformOfFintype (Equiv.Perm (Fin k → β))) j, PMF.bind_map]
    refine congrArg
      ((Cslib.Probability.PMF.iid (PMF.uniformOfFintype (Equiv.Perm (Fin k → β))) L).bind ·) ?_
    funext π
    dsimp only [Function.comp_def]
    conv_rhs =>
      rw [← Cslib.Probability.PMF.iid_map_eval
        (PMF.uniformOfFintype (Fin h → (Fin k → β) → Fin m')) j, PMF.map_comp]
    change (Cslib.Probability.PMF.iid
      (PMF.uniformOfFintype (Fin h → (Fin k → β) → Fin m')) L).bind
      (fun H => (PMF.uniformOfFintype (Fin n → Fin L → G)).map
        (Function.const _ (partBloomQuery (H j)
          (partBloomInsert (H j) (X.image fun x => π j (andHash hash k (s j) x)))
          (π j (andHash hash k (s j) (Y i)))))) = _
    simp_rw [PMF.map_const]
    rfl
  rw [show {exec : FPSIExecution ι β G k L h m' n |
      partBloomQuery (exec.serverView.filterH j) (exec.serverView.offlineFilters j)
        (exec.serverView.oprf j (andHash hash k (exec.serverView.lshSeeds j) (Y i))) = true} =
      evalBand ⁻¹' {b | b = true} from rfl,
    ← PMF.toOuterMeasure_map_apply, hmap]

/-- On the support of `lshFilterFPSI`, `exec.clientOutput i = true` implies some band hits. -/
private theorem exists_bandHit_of_mem_support {ι Point β G : Type*} [Fintype β] [DecidableEq β]
    [AddCommGroup G] [Fintype G]
    {seed : PMF ι} {hash : ι → Point → β} {k L h m' n : ℕ} [NeZero m']
    {encode : (Fin k → β) → G} {X : Finset Point} {Y : Fin n → Point}
    {exec : FPSIExecution ι β G k L h m' n}
    (hexec : exec ∈ (lshFilterFPSI seed hash k L h m' n encode X Y).support)
    {i : Fin n} (hout : exec.clientOutput i = true) :
    ∃ j : Fin L, partBloomQuery (exec.serverView.filterH j) (exec.serverView.offlineFilters j)
      (exec.serverView.oprf j (andHash hash k (exec.serverView.lshSeeds j) (Y i))) = true := by
  simp only [lshFilterFPSI, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hexec
  rcases hexec with ⟨lshSeeds, _, oprf, _, filterH, _, blinds, _, rfl⟩
  simpa [mkFPSIExec] using hout

/-- **False-positive rate (FPR)**: if `Y i` is far from every `x ∈ X`, the client falsely outputs
`true` for `Y i` with probability at most
`L * (|X| * p₂ ^ k + (1 - (1 - 1 / m') ^ |X|) ^ h)`. -/
theorem lshFilterFPSI_fpr_le {ι Point β G : Type*} [Fintype β] [DecidableEq β]
    [AddCommGroup G] [Fintype G]
    {seed : PMF ι} {hash : ι → Point → β} {near far : Point → Point → Prop} {p₁ p₂ : ℝ}
    (hLSH : IsLocalitySensitive (collisionProb seed hash) near far p₁ p₂)
    (k L h m' n : ℕ) [NeZero m'] (encode : (Fin k → β) → G)
    (X : Finset Point) (Y : Fin n → Point) {i : Fin n} (hfar : ∀ x ∈ X, far x (Y i)) :
    ((lshFilterFPSI seed hash k L h m' n encode X Y).toOuterMeasure
      {exec | exec.clientOutput i = true}).toReal ≤
      (L : ℝ) * ((X.card : ℝ) * p₂ ^ k + (1 - (1 - 1 / (m' : ℝ)) ^ X.card) ^ h) := by
  let B : Fin L → Set (FPSIExecution ι β G k L h m' n) := fun j =>
    {exec | partBloomQuery (exec.serverView.filterH j) (exec.serverView.offlineFilters j)
      (exec.serverView.oprf j (andHash hash k (exec.serverView.lshSeeds j) (Y i))) = true}
  have hmono : (lshFilterFPSI seed hash k L h m' n encode X Y).toOuterMeasure
      {exec | exec.clientOutput i = true} ≤
      (lshFilterFPSI seed hash k L h m' n encode X Y).toOuterMeasure
        (⋃ j ∈ (Finset.univ : Finset (Fin L)), B j) := by
    refine toOuterMeasure_mono_on_support _ fun exec hexec hout => ?_
    rcases exists_bandHit_of_mem_support hexec hout with ⟨j, hj⟩
    exact Set.mem_biUnion (Finset.mem_univ j) hj
  calc
    ((lshFilterFPSI seed hash k L h m' n encode X Y).toOuterMeasure
      {exec | exec.clientOutput i = true}).toReal
        ≤ ((lshFilterFPSI seed hash k L h m' n encode X Y).toOuterMeasure
            (⋃ j ∈ (Finset.univ : Finset (Fin L)), B j)).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hmono
    _ ≤ ∑ j : Fin L,
        ((lshFilterFPSI seed hash k L h m' n encode X Y).toOuterMeasure (B j)).toReal :=
      Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le _ Finset.univ B
    _ ≤ ∑ _j : Fin L, ((X.card : ℝ) * p₂ ^ k + (1 - (1 - 1 / (m' : ℝ)) ^ X.card) ^ h) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [bandHit_prob_eq_singleBand seed hash k L h m' n encode X Y i j]
      exact singleBand_fpr_le hLSH k h m' X (Y i) hfar
    _ = (L : ℝ) * ((X.card : ℝ) * p₂ ^ k + (1 - (1 - 1 / (m' : ℝ)) ^ X.card) ^ h) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Bernoulli-simplified FPR bound:
`FPR(Y i) ≤ L * (|X| * p₂ ^ k + (|X| / m') ^ h)`. -/
theorem lshFilterFPSI_fpr_le_pow {ι Point β G : Type*} [Fintype β] [DecidableEq β]
    [AddCommGroup G] [Fintype G]
    {seed : PMF ι} {hash : ι → Point → β} {near far : Point → Point → Prop} {p₁ p₂ : ℝ}
    (hLSH : IsLocalitySensitive (collisionProb seed hash) near far p₁ p₂)
    (k L h m' n : ℕ) [NeZero m'] (encode : (Fin k → β) → G)
    (X : Finset Point) (Y : Fin n → Point) {i : Fin n} (hfar : ∀ x ∈ X, far x (Y i)) :
    ((lshFilterFPSI seed hash k L h m' n encode X Y).toOuterMeasure
      {exec | exec.clientOutput i = true}).toReal ≤
      (L : ℝ) * ((X.card : ℝ) * p₂ ^ k + ((X.card : ℝ) / (m' : ℝ)) ^ h) := by
  have hbase := lshFilterFPSI_fpr_le hLSH k L h m' n encode X Y hfar
  have hm'1 : (1 : ℝ) ≤ m' := by exact_mod_cast (NeZero.one_le (n := m'))
  have h0 : 0 ≤ 1 - 1 / (m' : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hm'1
  have h1 : 1 - 1 / (m' : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (m' : ℝ) := by positivity
    linarith
  have hbern := one_add_mul_le_pow (a := -(1 / (m' : ℝ))) (by linarith) X.card
  have hsub : 1 - (1 - 1 / (m' : ℝ)) ^ X.card ≤ (X.card : ℝ) / (m' : ℝ) := by
    have ha : 1 + (X.card : ℝ) * -(1 / (m' : ℝ)) = 1 - (X.card : ℝ) / (m' : ℝ) := by ring
    have hb : 1 + -(1 / (m' : ℝ)) = 1 - 1 / (m' : ℝ) := by ring
    rw [ha, hb] at hbern
    linarith
  have hpow : (1 - (1 - 1 / (m' : ℝ)) ^ X.card) ^ h ≤ ((X.card : ℝ) / (m' : ℝ)) ^ h :=
    pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ h0 h1)) hsub h
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  nlinarith

/-- Exact server-view simulation: in the ideal blinded-OPRF hybrid model, the server's complete
view (setup state, offline filters, and all `n * L` online blinded queries) is identically
distributed to `lshFilterFPSIServerSim`, which does not take `Y` as input. -/
theorem lshFilterFPSI_serverView_eq_sim {ι Point β G : Type*} [Fintype β] [DecidableEq β]
    [AddCommGroup G] [Fintype G]
    (seed : PMF ι) (hash : ι → Point → β) (k L h m' n : ℕ) [NeZero m']
    (encode : (Fin k → β) → G) (X : Finset Point) (Y : Fin n → Point) :
    (lshFilterFPSI seed hash k L h m' n encode X Y).map FPSIExecution.serverView =
      lshFilterFPSIServerSim seed hash k L h m' n X := by
  simp only [lshFilterFPSI, lshFilterFPSIServerSim, mkFPSIExec, PMF.map_bind, PMF.map_comp,
    Function.comp_def]
  congr 1; funext lshSeeds
  congr 1; funext oprf
  congr 1; funext filterH
  let shift : (Fin n → Fin L → G) ≃ (Fin n → Fin L → G) :=
    Equiv.addLeft (fun i j => encode (andHash hash k (lshSeeds j) (Y i)))
  have hshift :
      (fun blinds : Fin n → Fin L → G =>
        (⟨lshSeeds, filterH, oprf, mkOfflineFilters hash X lshSeeds oprf filterH,
          fun i j => encode (andHash hash k (lshSeeds j) (Y i)) + blinds i j⟩ :
          FPSIServerView ι β G k L h m' n)) =
      (fun onlineQueries : Fin n → Fin L → G =>
        (⟨lshSeeds, filterH, oprf, mkOfflineFilters hash X lshSeeds oprf filterH,
          onlineQueries⟩ : FPSIServerView ι β G k L h m' n)) ∘ shift := rfl
  rw [hshift, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv shift]

/-- **Exact client privacy (ideal OPRF hybrid)**: for any two client sets `Y₁, Y₂ : Fin n → Point`
of the same cardinality `n`, the server's view in `lshFilterFPSI` has the exact same probability
distribution. -/
theorem lshFilterFPSI_client_private {ι Point β G : Type*} [Fintype β] [DecidableEq β]
    [AddCommGroup G] [Fintype G]
    (seed : PMF ι) (hash : ι → Point → β) (k L h m' n : ℕ) [NeZero m']
    (encode : (Fin k → β) → G) (X : Finset Point) (Y₁ Y₂ : Fin n → Point) :
    (lshFilterFPSI seed hash k L h m' n encode X Y₁).map FPSIExecution.serverView =
      (lshFilterFPSI seed hash k L h m' n encode X Y₂).map FPSIExecution.serverView := by
  rw [lshFilterFPSI_serverView_eq_sim, lshFilterFPSI_serverView_eq_sim]

/-- Zero statistical distance between the real server view and the client-independent simulator in
the ideal blinded-OPRF hybrid model. -/
theorem lshFilterFPSI_client_private_dist {ι Point β G : Type*} [Fintype ι] [Fintype β]
    [DecidableEq β] [AddCommGroup G] [Fintype G]
    (seed : PMF ι) (hash : ι → Point → β) (k L h m' n : ℕ) [NeZero m']
    (encode : (Fin k → β) → G) (X : Finset Point) (Y : Fin n → Point) :
    dist ((lshFilterFPSI seed hash k L h m' n encode X Y).map FPSIExecution.serverView)
      (lshFilterFPSIServerSim seed hash k L h m' n X) = 0 := by
  rw [lshFilterFPSI_serverView_eq_sim, dist_self]

end LSHFilterPSIProtocol

/-! ### Section 4: Concrete non-vacuity witness -/

section Witness

/-- Concrete non-vacuity witness for `lshFilterFPSI` instantiated with Hamming bit-sampling LSH
on `Fin 8 → Bool` (`r₁ = 1`, `r₂ = 4`, so `p₁ = 7 / 8`, `p₂ = 1 / 2`), banding `(k = 3, L = 2)`,
server database `X` of size `N = 2`, partitioned Bloom filters `(m' = 8, h = 2)`, client query
set `Y = ![y_near, y_far]` (`n = 2`), and additive blinding group `Fin 3 → ZMod 2`:
* `FNMR(y_near) ≤ (1 - (7 / 8) ^ 3) ^ 2 = 28561 / 262144 < 1`,
* `FPR(y_far) ≤ 2 * (2 * (1 / 2) ^ 3 + (1 - (1 - 1 / 8) ^ 2) ^ 2) = 1249 / 2048 < 1`,
* offline communication = `32` filter bits and online communication = `4` OPRF-bucket queries,
* exact client privacy (`dist = 0` to `lshFilterFPSIServerSim`), and
* Bose et al. (2008) counterexample (`5 / 8 > 9 / 16`) for unpartitioned `m = 2, h = 2, N = 1`. -/
theorem witness_fahkm26_hamming_n8 :
    let seed : PMF (Fin 8) := PMF.uniformOfFintype (Fin 8)
    let hash : Fin 8 → (Fin 8 → Bool) → Bool := fun i z => z i
    let encode : (Fin 3 → Bool) → (Fin 3 → ZMod 2) := fun b j => if b j then 1 else 0
    let x₀ : Fin 8 → Bool := fun _ => false
    let x₁ : Fin 8 → Bool := fun i => decide (i.val < 2)
    let X : Finset (Fin 8 → Bool) := {x₀, x₁}
    let yNear : Fin 8 → Bool := fun i => decide (i.val = 0)
    let yFar : Fin 8 → Bool := fun i => decide (4 ≤ i.val)
    let Y : Fin 2 → (Fin 8 → Bool) := ![yNear, yFar]
    let execPMF := lshFilterFPSI seed hash 3 2 2 8 2 encode X Y
    X.card = 2 ∧
    (execPMF.toOuterMeasure {e | e.clientOutput 0 = false}).toReal ≤ (1 - (7 / 8 : ℝ) ^ 3) ^ 2 ∧
    (1 - (7 / 8 : ℝ) ^ 3) ^ 2 < 1 ∧
    (execPMF.toOuterMeasure {e | e.clientOutput 1 = true}).toReal ≤
      (2 : ℝ) * ((2 : ℝ) * (1 / 2 : ℝ) ^ 3 + (1 - (1 - 1 / (8 : ℝ)) ^ 2) ^ 2) ∧
    (2 : ℝ) * ((2 : ℝ) * (1 / 2 : ℝ) ^ 3 + (1 - (1 - 1 / (8 : ℝ)) ^ 2) ^ 2) < 1 ∧
    (∀ e : FPSIExecution (Fin 8) Bool (Fin 3 → ZMod 2) 3 2 2 8 2,
      e.offlineFilterBits = 32 ∧ e.onlineQueryCount = 4) ∧
    dist (execPMF.map FPSIExecution.serverView)
      (lshFilterFPSIServerSim seed hash 3 2 2 8 2 X) = 0 ∧
    (1 - (1 - 1 / (2 : ℝ)) ^ 2) ^ 2 <
      ((PMF.uniformOfFintype (Fin 2 → Fin 2 → Fin 2)).toOuterMeasure
        {H | unpartBloomQuery H (unpartBloomInsert H ({0} : Finset (Fin 2))) 1 = true}).toReal := by
  dsimp only
  let seed : PMF (Fin 8) := PMF.uniformOfFintype (Fin 8)
  let hash : Fin 8 → (Fin 8 → Bool) → Bool := fun i z => z i
  let encode : (Fin 3 → Bool) → (Fin 3 → ZMod 2) := fun b j => if b j then 1 else 0
  let x₀ : Fin 8 → Bool := fun _ => false
  let x₁ : Fin 8 → Bool := fun i => decide (i.val < 2)
  let X : Finset (Fin 8 → Bool) := {x₀, x₁}
  let yNear : Fin 8 → Bool := fun i => decide (i.val = 0)
  let yFar : Fin 8 → Bool := fun i => decide (4 ≤ i.val)
  let Y : Fin 2 → (Fin 8 → Bool) := ![yNear, yFar]
  have hne : x₀ ≠ x₁ := by
    intro h
    have h0 := congrFun h 0
    simp [x₀, x₁] at h0
  have hcard : X.card = 2 := Finset.card_pair hne
  have hLSH : IsLocalitySensitive (collisionProb seed hash)
      (fun x y => (hammingDist x y : ℝ) ≤ 1) (fun x y => (4 : ℝ) ≤ (hammingDist x y : ℝ))
      (7 / 8) (1 / 2) := by
    have hraw := isLocalitySensitive_bitSampling (n := Fin 8) (β := Bool) 1 4
    have hp₁ : (1 : ℝ) - 1 / (Fintype.card (Fin 8) : ℝ) = 7 / 8 := by norm_num
    have hp₂ : (1 : ℝ) - 4 / (Fintype.card (Fin 8) : ℝ) = 1 / 2 := by norm_num
    simpa only [hp₁, hp₂] using hraw
  have hnear : (hammingDist x₀ (Y 0) : ℝ) ≤ 1 := by
    have hd : hammingDist x₀ yNear = 1 := by decide
    simp [Y, hd]
  have hfar : ∀ x ∈ X, (4 : ℝ) ≤ (hammingDist x (Y 1) : ℝ) := by
    intro x hx
    have h0 : hammingDist x₀ yFar = 4 := by decide
    have h1 : hammingDist x₁ yFar = 6 := by decide
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · simp [Y, h0]
    · rcases Finset.mem_singleton.mp hx1 with rfl
      simp only [Y, Matrix.cons_val_one, Matrix.cons_val_zero, h1]
      norm_num
  have hfnmr := lshFilterFPSI_fnmr_le hLSH (by norm_num) 3 2 2 8 2 encode X Y
    (Finset.mem_insert_self x₀ {x₁}) hnear
  have hfpr := lshFilterFPSI_fpr_le hLSH 3 2 2 8 2 encode X Y hfar
  rw [hcard] at hfpr
  have hcomm : ∀ e : FPSIExecution (Fin 8) Bool (Fin 3 → ZMod 2) 3 2 2 8 2,
      e.offlineFilterBits = 32 ∧ e.onlineQueryCount = 4 := fun e => by
    simpa using lshFilterFPSI_comm_eq e
  have hpriv := lshFilterFPSI_client_private_dist seed hash 3 2 2 8 2 encode X Y
  have hbose := bose_unpartitioned_bloom_counterexample
  exact ⟨hcard, hfnmr, by norm_num, hfpr, by norm_num, hcomm, hpriv, by simpa using hbose.2.2.2⟩

end Witness

end PaperLib.InformationTheory.Cryptography.PrivateSetIntersection.LSHFilterPSI
