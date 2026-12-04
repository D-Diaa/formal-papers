module

public import PaperLib.GroupTheory.Finite.TripleProduct.Capacity
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.GroupTheory.IndexNormal

/-!
# Open Prime-Index TPP Ratio Conjectures, Reductions, and Dihedral Sharpness

This module formulates the open Hedtke–Murthy and Murthy triple product property (TPP) ratio
conjectures for finite groups admitting cyclic subgroups of prime index as `Prop` predicates, and
establishes their unconditional structural reductions, threshold monotonicity properties, and
dihedral benchmark evaluations under standard Lean axioms:

1. **Hedtke–Murthy index-two cyclic subgroup TPP ratio conjecture**:
   `PaperLib.Group.CyclicIndexTwoTppConjecture` asserts `PaperLib.Group.tppRatio G ≤ 4 / 3` for
   every finite group `G` containing a cyclic subgroup `H ≤ G` of index `2`, accompanied by
   `_def`/`_iff` characterizations and universe-polymorphic elimination lemmas
   (`PaperLib.Group.CyclicIndexTwoTppConjecture.tppRatio_le`,
   `PaperLib.Group.CyclicIndexTwoTppConjecture.tppCapacity_le`,
   `PaperLib.Group.CyclicIndexTwoTppConjecture.natCard_triple_mul_le`) transported via
   `Finite.equivFin`.
2. **Murthy prime-index cyclic normal subgroup TPP ratio conjecture**:
   `PaperLib.Group.CyclicPrimeIndexTppConjecture` asserts
   `PaperLib.Group.tppRatio G ≤ p ^ 2 / (2 * p - 1)` for every finite group `G` containing a cyclic
   normal subgroup `H ◁ G` of prime index `p`, together with `_def`/`_iff` characterizations and
   universe-polymorphic elimination lemmas.
3. **Proved reductions and threshold monotonicity**:
   - Specialization at `p = 2`
     (`PaperLib.Group.CyclicPrimeIndexTppConjecture.cyclicIndexTwoTppConjecture`) via automatic
     normality of index-`2` subgroups (`Subgroup.normal_of_index_eq_two`).
   - Strict monotonicity of `x ↦ x ^ 2 / (2 * x - 1)` on `[1, ∞)`
     (`PaperLib.Group.strictMonoOn_primeIndexTppBound`) and prime-threshold bounds
     `1 < 4 / 3 ≤ p ^ 2 / (2 * p - 1) < q ^ 2 / (2 * q - 1)` for primes `p < q`.
   - Automatic normality when `H.index = p` equals the smallest prime factor `(Nat.card G).minFac`
     (`PaperLib.Group.CyclicPrimeIndexTppConjecture.tppRatio_le_of_index_eq_minFac_card`,
     `PaperLib.Group.CyclicPrimeIndexTppConjecture.natCard_triple_mul_le_of_index_eq_minFac_card`).
4. **Sharpness benchmarks and dihedral evaluations**:
   - Exact attainment of `4 / 3 = 2 ^ 2 / (2 * 2 - 1)` on `Equiv.Perm (Fin 3)` with cyclic normal
     index-`2` subgroup `alternatingGroup (Fin 3)` and impossibility of lowering `4 / 3`
     (`PaperLib.Group.not_forall_tppRatio_le_of_lt_four_thirds`).
   - Unconditional lower bound
     `4 / 3 ≤ PaperLib.Group.subgroupTppRatio (DihedralGroup (3 * k)) ≤`
     `PaperLib.Group.tppRatio (DihedralGroup (3 * k))` across the infinite family
     `DihedralGroup (3 * k)` (`k ≥ 1`), each containing a cyclic normal rotation subgroup of
     index `2`.
   - Exact evaluation `PaperLib.Group.subgroupTppCapacity (DihedralGroup 4) =`
     `PaperLib.Group.tppCapacity (DihedralGroup 4) = 8` and
     `PaperLib.Group.tppRatio (DihedralGroup 4) = 1` on the non-abelian dihedral group
     `DihedralGroup 4` of order `8`.

## Main definitions

- `PaperLib.Group.CyclicIndexTwoTppConjecture`: the Hedtke–Murthy conjecture that every finite
  group `G` with a cyclic subgroup of index `2` satisfies `PaperLib.Group.tppRatio G ≤ 4 / 3`.
- `PaperLib.Group.CyclicPrimeIndexTppConjecture`: Murthy's conjecture that every finite group `G`
  with a cyclic normal subgroup of prime index `p` satisfies
  `PaperLib.Group.tppRatio G ≤ p ^ 2 / (2 * p - 1)`.

## Main results

- **Hedtke–Murthy index-`2` conjecture**:
  `PaperLib.Group.cyclicIndexTwoTppConjecture_def`,
  `PaperLib.Group.cyclicIndexTwoTppConjecture_iff`,
  `PaperLib.Group.CyclicIndexTwoTppConjecture.tppRatio_le`,
  `PaperLib.Group.CyclicIndexTwoTppConjecture.tppCapacity_le`,
  `PaperLib.Group.CyclicIndexTwoTppConjecture.natCard_triple_mul_le`.
- **Murthy prime-index conjecture**:
  `PaperLib.Group.cyclicPrimeIndexTppConjecture_def`,
  `PaperLib.Group.cyclicPrimeIndexTppConjecture_iff`,
  `PaperLib.Group.CyclicPrimeIndexTppConjecture.tppRatio_le`,
  `PaperLib.Group.CyclicPrimeIndexTppConjecture.tppCapacity_le`,
  `PaperLib.Group.CyclicPrimeIndexTppConjecture.natCard_triple_mul_le`.
- **Reductions and prime-threshold monotonicity**:
  `PaperLib.Group.CyclicPrimeIndexTppConjecture.cyclicIndexTwoTppConjecture`,
  `PaperLib.Group.strictMonoOn_primeIndexTppBound`,
  `PaperLib.Group.four_thirds_le_primeIndexTppBound`,
  `PaperLib.Group.one_lt_primeIndexTppBound`,
  `PaperLib.Group.primeIndexTppBound_lt_of_lt`,
  `PaperLib.Group.CyclicPrimeIndexTppConjecture.tppRatio_le_of_index_eq_minFac_card`,
  `PaperLib.Group.CyclicPrimeIndexTppConjecture.natCard_triple_mul_le_of_index_eq_minFac_card`.
- **Sharpness and dihedral benchmarks**:
  `PaperLib.Group.isCyclic_alternatingGroup_fin_three`,
  `PaperLib.Group.tppRatio_perm_fin_three_eq_primeIndexTppBound_two`,
  `PaperLib.Group.exists_isCyclic_normal_index_two_perm_fin_three`,
  `PaperLib.Group.not_forall_tppRatio_le_of_lt_four_thirds`,
  `PaperLib.Group.eight_mul_le_subgroupTppCapacity_dihedralGroup_three_mul`,
  `PaperLib.Group.four_thirds_le_subgroupTppRatio_dihedralGroup_three_mul`,
  `PaperLib.Group.four_thirds_le_tppRatio_dihedralGroup_three_mul`,
  `PaperLib.Group.exists_isCyclic_normal_index_two_dihedralGroup_three_mul`,
  `PaperLib.Group.tppCapacity_dihedralGroup_four`,
  `PaperLib.Group.subgroupTppCapacity_dihedralGroup_four`,
  `PaperLib.Group.tppRatio_dihedralGroup_four`,
  `PaperLib.Group.subgroupTppRatio_dihedralGroup_four`.

## References

- P. M. Neumann, *A note on the triple product property for subsets of finite groups*,
  LMS J. Comput. Math. 14 (2011), `doi:10.1112/S1461157010000288`.
- I. Hedtke and S. Murthy, *Search and test algorithms for triple product property triples*,
  Groups Complex. Cryptol. 4 (2012), `doi:10.1515/gcc-2012-0006`.
- S. R. Murthy, *A note on the triple product property for finite groups with abelian normal
  subgroups of prime index* (2025), `arXiv:2512.16730`, `doi:10.48550/arXiv.2512.16730`.
-/

public section

namespace PaperLib

namespace Group

/-! ### 1. Hedtke–Murthy Index-Two Cyclic Subgroup TPP Ratio Conjecture -/

section IndexTwoConjecture

/-- **Hedtke–Murthy Index-Two Cyclic Subgroup TPP Ratio Conjecture**: every finite group `G`
containing a cyclic subgroup `H ≤ G` of index `H.index = 2` satisfies
`PaperLib.Group.tppRatio G ≤ 4 / 3` (Ivo Hedtke and Sandeep Murthy, *Search and test algorithms for
triple product property triples*, Groups -- Complexity -- Cryptology 4(1):111–133, 2012,
Conjecture 7.6). -/
def CyclicIndexTwoTppConjecture : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
    IsCyclic H → H.index = 2 → tppRatio G ≤ 4 / 3

/-- Definitional unfolding of `PaperLib.Group.CyclicIndexTwoTppConjecture`. -/
theorem cyclicIndexTwoTppConjecture_def :
    CyclicIndexTwoTppConjecture =
      ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
        IsCyclic H → H.index = 2 → tppRatio G ≤ 4 / 3 := by
  rfl

/-- Characterization of `PaperLib.Group.CyclicIndexTwoTppConjecture`. -/
@[grind =]
theorem cyclicIndexTwoTppConjecture_iff :
    CyclicIndexTwoTppConjecture ↔
      ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
        IsCyclic H → H.index = 2 → tppRatio G ≤ 4 / 3 :=
  Iff.rfl

private structure FinCarrier (n : ℕ) : Type where
  ofFin :: toFin : Fin n

private def finCarrierEquiv (n : ℕ) : Fin n ≃ FinCarrier n :=
  ⟨FinCarrier.ofFin, FinCarrier.toFin, fun x ↦ by cases x; rfl, fun y ↦ by cases y; rfl⟩

/-- Universe-polymorphic elimination of `PaperLib.Group.CyclicIndexTwoTppConjecture`: transporting
along `Finite.equivFin G` yields `PaperLib.Group.tppRatio G ≤ 4 / 3` for any finite group
`G : Type*` containing a cyclic subgroup `H` of index `2`. -/
theorem CyclicIndexTwoTppConjecture.tppRatio_le (h : CyclicIndexTwoTppConjecture)
    {G : Type*} [Group G] [Finite G] (H : Subgroup G) (hcyc : IsCyclic H)
    (hidx : H.index = 2) :
    tppRatio G ≤ 4 / 3 := by
  let G₀ : Type := FinCarrier (Nat.card G)
  let e : G ≃ G₀ := (Finite.equivFin G).trans (finCarrierEquiv (Nat.card G))
  have : Finite G₀ := Finite.of_equiv G e
  let : Group G₀ := e.symm.group
  let φ : G ≃* G₀ := e.symm.mulEquiv.symm
  let H' : Subgroup G₀ := H.map (φ : G →* G₀)
  have hcyc' : IsCyclic H' :=
    ((H.equivMapOfInjective (φ : G →* G₀) φ.injective).isCyclic).mp hcyc
  have hidx' : H'.index = 2 := (H.index_map_equiv φ).trans hidx
  rw [MulEquiv.tppRatio_eq φ]
  exact h G₀ H' hcyc' hidx'

/-- Conditional on `PaperLib.Group.CyclicIndexTwoTppConjecture`, every finite group `G : Type*`
containing a cyclic subgroup of index `2` satisfies
`(PaperLib.Group.tppCapacity G : ℝ) ≤ (4 / 3) * Nat.card G`. -/
theorem CyclicIndexTwoTppConjecture.tppCapacity_le (h : CyclicIndexTwoTppConjecture)
    {G : Type*} [Group G] [Finite G] (H : Subgroup G) (hcyc : IsCyclic H)
    (hidx : H.index = 2) :
    (tppCapacity G : ℝ) ≤ (4 / 3 : ℝ) * (Nat.card G : ℝ) :=
  tppRatio_le_iff.mp (h.tppRatio_le H hcyc hidx)

/-- Conditional on `PaperLib.Group.CyclicIndexTwoTppConjecture`, every subset TPP triple `(S, T, U)`
in a finite group `G : Type*` containing a cyclic subgroup of index `2` satisfies
`(Nat.card S * Nat.card T * Nat.card U : ℝ) ≤ (4 / 3) * Nat.card G`. -/
theorem CyclicIndexTwoTppConjecture.natCard_triple_mul_le (h : CyclicIndexTwoTppConjecture)
    {G : Type*} [Group G] [Finite G] (H : Subgroup G) (hcyc : IsCyclic H)
    (hidx : H.index = 2) {S T U : Set G} (hSTU : Set.IsTripleProduct S T U) :
    (Nat.card S * Nat.card T * Nat.card U : ℝ) ≤ (4 / 3 : ℝ) * (Nat.card G : ℝ) := by
  have hle : ((Nat.card S * Nat.card T * Nat.card U : ℕ) : ℝ) ≤ (tppCapacity G : ℝ) :=
    Nat.cast_le.mpr hSTU.natCard_mul_le_tppCapacity
  simpa only [Nat.cast_mul] using hle.trans (h.tppCapacity_le H hcyc hidx)

end IndexTwoConjecture

/-! ### 2. Murthy Prime-Index Cyclic Normal Subgroup TPP Ratio Conjecture -/

section PrimeIndexConjecture

/-- **Murthy Prime-Index Cyclic Normal Subgroup TPP Ratio Conjecture**: every finite group `G`
containing a cyclic normal subgroup `H ◁ G` of prime index `H.index = p` satisfies
`PaperLib.Group.tppRatio G ≤ p ^ 2 / (2 * p - 1)` (Sandeep R. Murthy, *A note on the triple
product property for finite groups with abelian normal subgroups of prime index*,
`arXiv:2512.16730`, 2025/2026). -/
def CyclicPrimeIndexTppConjecture : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G) [H.Normal] {p : ℕ},
    IsCyclic H → p.Prime → H.index = p → tppRatio G ≤ (p : ℝ) ^ 2 / (2 * (p : ℝ) - 1)

/-- Definitional unfolding of `PaperLib.Group.CyclicPrimeIndexTppConjecture`. -/
theorem cyclicPrimeIndexTppConjecture_def :
    CyclicPrimeIndexTppConjecture =
      ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G) [H.Normal] {p : ℕ},
        IsCyclic H → p.Prime → H.index = p →
          tppRatio G ≤ (p : ℝ) ^ 2 / (2 * (p : ℝ) - 1) := by
  rfl

/-- Characterization of `PaperLib.Group.CyclicPrimeIndexTppConjecture`. -/
@[grind =]
theorem cyclicPrimeIndexTppConjecture_iff :
    CyclicPrimeIndexTppConjecture ↔
      ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G) [H.Normal] {p : ℕ},
        IsCyclic H → p.Prime → H.index = p →
          tppRatio G ≤ (p : ℝ) ^ 2 / (2 * (p : ℝ) - 1) :=
  Iff.rfl

/-- Universe-polymorphic elimination of `PaperLib.Group.CyclicPrimeIndexTppConjecture`: transporting
along `Finite.equivFin G` yields `PaperLib.Group.tppRatio G ≤ p ^ 2 / (2 * p - 1)` for any finite
group `G : Type*` containing a cyclic normal subgroup `H` of prime index `p`. -/
theorem CyclicPrimeIndexTppConjecture.tppRatio_le (h : CyclicPrimeIndexTppConjecture)
    {G : Type*} [Group G] [Finite G] (H : Subgroup G) [H.Normal] {p : ℕ}
    (hcyc : IsCyclic H) (hp : p.Prime) (hidx : H.index = p) :
    tppRatio G ≤ (p : ℝ) ^ 2 / (2 * (p : ℝ) - 1) := by
  let G₀ : Type := FinCarrier (Nat.card G)
  let e : G ≃ G₀ := (Finite.equivFin G).trans (finCarrierEquiv (Nat.card G))
  have : Finite G₀ := Finite.of_equiv G e
  let : Group G₀ := e.symm.group
  let φ : G ≃* G₀ := e.symm.mulEquiv.symm
  let H' : Subgroup G₀ := H.map (φ : G →* G₀)
  have : H'.Normal := _root_.Subgroup.Normal.map inferInstance (φ : G →* G₀) φ.surjective
  have hcyc' : IsCyclic H' :=
    ((H.equivMapOfInjective (φ : G →* G₀) φ.injective).isCyclic).mp hcyc
  have hidx' : H'.index = p := (H.index_map_equiv φ).trans hidx
  rw [MulEquiv.tppRatio_eq φ]
  exact h G₀ H' hcyc' hp hidx'

/-- Conditional on `PaperLib.Group.CyclicPrimeIndexTppConjecture`, every finite group `G : Type*`
containing a cyclic normal subgroup `H` of prime index `p` satisfies
`(PaperLib.Group.tppCapacity G : ℝ) ≤ (p ^ 2 / (2 * p - 1)) * Nat.card G`. -/
theorem CyclicPrimeIndexTppConjecture.tppCapacity_le (h : CyclicPrimeIndexTppConjecture)
    {G : Type*} [Group G] [Finite G] (H : Subgroup G) [H.Normal] {p : ℕ}
    (hcyc : IsCyclic H) (hp : p.Prime) (hidx : H.index = p) :
    (tppCapacity G : ℝ) ≤ ((p : ℝ) ^ 2 / (2 * (p : ℝ) - 1)) * (Nat.card G : ℝ) :=
  tppRatio_le_iff.mp (h.tppRatio_le H hcyc hp hidx)

/-- Conditional on `PaperLib.Group.CyclicPrimeIndexTppConjecture`, every subset TPP triple
`(S, T, U)` in a finite group `G : Type*` containing a cyclic normal subgroup `H` of prime index `p`
satisfies `(Nat.card S * Nat.card T * Nat.card U : ℝ) ≤ (p ^ 2 / (2 * p - 1)) * Nat.card G`. -/
theorem CyclicPrimeIndexTppConjecture.natCard_triple_mul_le (h : CyclicPrimeIndexTppConjecture)
    {G : Type*} [Group G] [Finite G] (H : Subgroup G) [H.Normal] {p : ℕ}
    (hcyc : IsCyclic H) (hp : p.Prime) (hidx : H.index = p)
    {S T U : Set G} (hSTU : Set.IsTripleProduct S T U) :
    (Nat.card S * Nat.card T * Nat.card U : ℝ) ≤
      ((p : ℝ) ^ 2 / (2 * (p : ℝ) - 1)) * (Nat.card G : ℝ) := by
  have hle : ((Nat.card S * Nat.card T * Nat.card U : ℕ) : ℝ) ≤ (tppCapacity G : ℝ) :=
    Nat.cast_le.mpr hSTU.natCard_mul_le_tppCapacity
  simpa only [Nat.cast_mul] using hle.trans (h.tppCapacity_le H hcyc hp hidx)

end PrimeIndexConjecture

/-! ### 3. Specialization, Threshold Monotonicity, and Smallest-Prime Normality -/

section Reductions

/-- Specializing `PaperLib.Group.CyclicPrimeIndexTppConjecture` to `p = 2` implies
`PaperLib.Group.CyclicIndexTwoTppConjecture`, since every index-`2` subgroup is normal and
`2 ^ 2 / (2 * 2 - 1) = 4 / 3`. -/
theorem CyclicPrimeIndexTppConjecture.cyclicIndexTwoTppConjecture
    (h : CyclicPrimeIndexTppConjecture) :
    CyclicIndexTwoTppConjecture := by
  intro G instGrp instFin H hcyc hidx
  have : H.Normal := _root_.Subgroup.normal_of_index_eq_two hidx
  have h2 := h G H hcyc Nat.prime_two hidx
  norm_num at h2
  exact h2

/-- The prime-index TPP ratio threshold `x ↦ x ^ 2 / (2 * x - 1)` is strictly increasing on
`[1, ∞)`. -/
theorem strictMonoOn_primeIndexTppBound :
    StrictMonoOn (fun x : ℝ ↦ x ^ 2 / (2 * x - 1)) (_root_.Set.Ici 1) := by
  intro x hx y hy hxy
  rw [_root_.Set.mem_Ici] at hx hy
  have hx_pos : 0 < 2 * x - 1 := by linarith
  have hy_pos : 0 < 2 * y - 1 := by linarith
  rw [div_lt_div_iff₀ hx_pos hy_pos]
  have hident :
      y ^ 2 * (2 * x - 1) - x ^ 2 * (2 * y - 1) =
        (y - x) * (x * (y - 1) + y * (x - 1)) := by
    ring
  have hsub_pos : 0 < y - x := sub_pos.mpr hxy
  have hterm1 : 0 < x * (y - 1) := mul_pos (by linarith) (by linarith)
  have hterm2 : 0 ≤ y * (x - 1) := mul_nonneg (by linarith) (by linarith)
  have hprod_pos : 0 < (y - x) * (x * (y - 1) + y * (x - 1)) :=
    mul_pos hsub_pos (by linarith)
  rw [← hident] at hprod_pos
  linarith

/-- For every prime `p`, the prime-index TPP ratio threshold satisfies
`4 / 3 ≤ p ^ 2 / (2 * p - 1)` (attained at `p = 2`). -/
theorem four_thirds_le_primeIndexTppBound {p : ℕ} (hp : p.Prime) :
    (4 / 3 : ℝ) ≤ (p : ℝ) ^ 2 / (2 * (p : ℝ) - 1) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hmono := strictMonoOn_primeIndexTppBound.monotoneOn
    (by norm_num : (2 : ℝ) ∈ _root_.Set.Ici 1) (by rw [_root_.Set.mem_Ici]; linarith) hp2
  norm_num at hmono
  exact hmono

/-- For every prime `p`, the prime-index TPP ratio threshold strictly exceeds `1`:
`1 < p ^ 2 / (2 * p - 1)`. -/
theorem one_lt_primeIndexTppBound {p : ℕ} (hp : p.Prime) :
    (1 : ℝ) < (p : ℝ) ^ 2 / (2 * (p : ℝ) - 1) :=
  (by norm_num : (1 : ℝ) < 4 / 3).trans_le (four_thirds_le_primeIndexTppBound hp)

/-- Whenever `p` is prime and `p < q`, the prime-index TPP ratio threshold strictly increases:
`p ^ 2 / (2 * p - 1) < q ^ 2 / (2 * q - 1)`. -/
theorem primeIndexTppBound_lt_of_lt {p q : ℕ} (hp : p.Prime) (hpq : p < q) :
    (p : ℝ) ^ 2 / (2 * (p : ℝ) - 1) < (q : ℝ) ^ 2 / (2 * (q : ℝ) - 1) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hpq_real : (p : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hpq
  exact strictMonoOn_primeIndexTppBound hp1 (hp1.trans hpq_real.le) hpq_real

/-- Conditional on `PaperLib.Group.CyclicPrimeIndexTppConjecture`, if a cyclic subgroup `H` of a
finite group `G` has prime index `p` equal to the smallest prime factor `(Nat.card G).minFac`, then
`H` is automatically normal in `G` and hence `PaperLib.Group.tppRatio G ≤ p ^ 2 / (2 * p - 1)`. -/
theorem CyclicPrimeIndexTppConjecture.tppRatio_le_of_index_eq_minFac_card
    (h : CyclicPrimeIndexTppConjecture) {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (hcyc : IsCyclic H) {p : ℕ} (hp : p.Prime) (hmin : (Nat.card G).minFac = p)
    (hidx : H.index = p) :
    tppRatio G ≤ (p : ℝ) ^ 2 / (2 * (p : ℝ) - 1) := by
  have : H.Normal := _root_.Subgroup.normal_of_index_eq_minFac_card (hidx.trans hmin.symm)
  exact h.tppRatio_le H hcyc hp hidx

/-- Conditional on `PaperLib.Group.CyclicPrimeIndexTppConjecture`, if a cyclic subgroup `H` of a
finite group `G` has prime index `p = (Nat.card G).minFac`, then every subset TPP triple
`(S, T, U)` of `G` satisfies
`(Nat.card S * Nat.card T * Nat.card U : ℝ) ≤ (p ^ 2 / (2 * p - 1)) * Nat.card G` without assuming
normality of `H`. -/
theorem CyclicPrimeIndexTppConjecture.natCard_triple_mul_le_of_index_eq_minFac_card
    (h : CyclicPrimeIndexTppConjecture) {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (hcyc : IsCyclic H) {p : ℕ} (hp : p.Prime) (hmin : (Nat.card G).minFac = p)
    (hidx : H.index = p) {S T U : Set G} (hSTU : Set.IsTripleProduct S T U) :
    (Nat.card S * Nat.card T * Nat.card U : ℝ) ≤
      ((p : ℝ) ^ 2 / (2 * (p : ℝ) - 1)) * (Nat.card G : ℝ) := by
  have : H.Normal := _root_.Subgroup.normal_of_index_eq_minFac_card (hidx.trans hmin.symm)
  exact h.natCard_triple_mul_le H hcyc hp hidx hSTU

end Reductions

/-! ### 4. Sharpness Benchmarks on `Equiv.Perm (Fin 3)`, `DihedralGroup (3 * k)`, and `D₈` -/

section SharpnessBenchmarks

/-- The alternating group `alternatingGroup (Fin 3)` of order `3` is cyclic. -/
theorem isCyclic_alternatingGroup_fin_three :
    IsCyclic (alternatingGroup (Fin 3)) := by
  have hmul :
      (alternatingGroup (Fin 3)).index * Nat.card (alternatingGroup (Fin 3)) =
        Nat.card (Equiv.Perm (Fin 3)) :=
    (alternatingGroup (Fin 3)).index_mul_card
  have hperm : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl
  rw [alternatingGroup.index_eq_two, hperm] at hmul
  have hcard : Nat.card (alternatingGroup (Fin 3)) = 3 := by omega
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact isCyclic_of_prime_card hcard

/-- On `Equiv.Perm (Fin 3)`, `PaperLib.Group.tppRatio` attains Murthy's prime-index bound at
`p = 2`: `PaperLib.Group.tppRatio (Equiv.Perm (Fin 3)) = 2 ^ 2 / (2 * 2 - 1)`. -/
theorem tppRatio_perm_fin_three_eq_primeIndexTppBound_two :
    tppRatio (Equiv.Perm (Fin 3)) = (2 : ℝ) ^ 2 / (2 * (2 : ℝ) - 1) := by
  rw [tppRatio_perm_fin_three]
  norm_num

/-- `Equiv.Perm (Fin 3)` contains a cyclic normal subgroup of prime index `2` (namely
`alternatingGroup (Fin 3)`) and attains `PaperLib.Group.tppRatio (Equiv.Perm (Fin 3)) = 4 / 3`. -/
theorem exists_isCyclic_normal_index_two_perm_fin_three :
    ∃ H : Subgroup (Equiv.Perm (Fin 3)),
      H.Normal ∧ IsCyclic H ∧ H.index = 2 ∧ tppRatio (Equiv.Perm (Fin 3)) = 4 / 3 :=
  ⟨alternatingGroup (Fin 3), inferInstance, isCyclic_alternatingGroup_fin_three,
    alternatingGroup.index_eq_two, tppRatio_perm_fin_three⟩

/-- Sharpness of the constant `4 / 3` at prime index `p = 2`: for every `r < 4 / 3`, there is a
finite group `G : Type` with a cyclic normal subgroup `H ◁ G` of index `2` violating
`PaperLib.Group.tppRatio G ≤ r`. -/
theorem not_forall_tppRatio_le_of_lt_four_thirds {r : ℝ} (hr : r < 4 / 3) :
    ¬ ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G) [H.Normal],
        IsCyclic H → H.index = 2 → tppRatio G ≤ r := by
  intro hall
  have hle : tppRatio (Equiv.Perm (Fin 3)) ≤ r :=
    hall (Equiv.Perm (Fin 3)) (alternatingGroup (Fin 3))
      isCyclic_alternatingGroup_fin_three alternatingGroup.index_eq_two
  rw [tppRatio_perm_fin_three] at hle
  linarith

private def dihedralModThreeHom (k : ℕ) : DihedralGroup (3 * k) →* DihedralGroup 3 where
  toFun x :=
    match x with
    | DihedralGroup.r i => DihedralGroup.r (ZMod.castHom (dvd_mul_right 3 k) (ZMod 3) i)
    | DihedralGroup.sr i => DihedralGroup.sr (ZMod.castHom (dvd_mul_right 3 k) (ZMod 3) i)
  map_one' := by
    change DihedralGroup.r (ZMod.castHom (dvd_mul_right 3 k) (ZMod 3) 0) = 1
    simp
  map_mul' := by
    rintro (i | i) (j | j) <;> simp [map_add, map_sub]

private lemma dihedralModThreeHom_surjective (k : ℕ) :
    Function.Surjective (dihedralModThreeHom k) := by
  have hcast : Function.Surjective (ZMod.castHom (dvd_mul_right 3 k) (ZMod 3)) :=
    ZMod.castHom_surjective (dvd_mul_right 3 k)
  rintro (j | j)
  · rcases hcast j with ⟨i, rfl⟩
    exact ⟨DihedralGroup.r i, rfl⟩
  · rcases hcast j with ⟨i, rfl⟩
    exact ⟨DihedralGroup.sr i, rfl⟩

private lemma mem_zpowers_of_mul_self_eq_one {G : Type*} [Group G] {g x : G} (hg : g * g = 1) :
    x ∈ _root_.Subgroup.zpowers g ↔ x = 1 ∨ x = g := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rcases _root_.Subgroup.mem_zpowers_iff.mp hx with ⟨n, rfl⟩
    have h2 : g ^ (2 : ℤ) = 1 := by
      rw [zpow_two, hg]
    have hmod : g ^ n = g ^ (n % 2) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv n 2]
      rw [zpow_add, zpow_mul, h2, one_zpow, mul_one]
    rw [hmod]
    have hcases : n % 2 = 0 ∨ n % 2 = 1 := Int.emod_two_eq_zero_or_one n
    rcases hcases with h0 | h1
    · rw [h0, zpow_zero]
      exact Or.inl rfl
    · rw [h1, zpow_one]
      exact Or.inr rfl
  · rintro (rfl | hxg)
    · exact (_root_.Subgroup.zpowers g).one_mem
    · rw [hxg]
      exact _root_.Subgroup.mem_zpowers g

/-- For every `k ≥ 1` (`[NeZero k]`), the dihedral group `DihedralGroup (3 * k)` of order `6 * k`
satisfies `8 * k ≤ PaperLib.Group.subgroupTppCapacity (DihedralGroup (3 * k))`. -/
theorem eight_mul_le_subgroupTppCapacity_dihedralGroup_three_mul {k : ℕ} [NeZero k] :
    8 * k ≤ subgroupTppCapacity (DihedralGroup (3 * k)) := by
  have : NeZero (3 * k) := NeZero.mul
  let K₀ : Subgroup (DihedralGroup 3) := _root_.Subgroup.zpowers (DihedralGroup.sr 0)
  let S : Subgroup (DihedralGroup (3 * k)) := K₀.comap (dihedralModThreeHom k)
  let T : Subgroup (DihedralGroup (3 * k)) := _root_.Subgroup.zpowers (DihedralGroup.sr 1)
  let U : Subgroup (DihedralGroup (3 * k)) := _root_.Subgroup.zpowers (DihedralGroup.sr 2)
  have htpp : Subgroup.IsTripleProduct S T U := by
    rw [Subgroup.isTripleProduct_iff]
    intro s hs t ht u hu hstu
    have hs0 :
        dihedralModThreeHom k s = 1 ∨ dihedralModThreeHom k s = DihedralGroup.sr 0 :=
      (mem_zpowers_of_mul_self_eq_one (DihedralGroup.sr_mul_self 0)).mp hs
    have ht1 : t = 1 ∨ t = DihedralGroup.sr 1 :=
      (mem_zpowers_of_mul_self_eq_one (DihedralGroup.sr_mul_self 1)).mp ht
    have hu2 : u = 1 ∨ u = DihedralGroup.sr 2 :=
      (mem_zpowers_of_mul_self_eq_one (DihedralGroup.sr_mul_self 2)).mp hu
    have hmap :
        dihedralModThreeHom k s * dihedralModThreeHom k t * dihedralModThreeHom k u = 1 := by
      simpa only [map_mul, map_one] using congr_arg (dihedralModThreeHom k) hstu
    have hsr1 :
        dihedralModThreeHom k (DihedralGroup.sr 1) = DihedralGroup.sr 1 := by
      change DihedralGroup.sr (ZMod.castHom (dvd_mul_right 3 k) (ZMod 3) 1) = DihedralGroup.sr 1
      rw [map_one]
    have hsr2 :
        dihedralModThreeHom k (DihedralGroup.sr 2) = DihedralGroup.sr 2 := by
      change DihedralGroup.sr (ZMod.castHom (dvd_mul_right 3 k) (ZMod 3) 2) = DihedralGroup.sr 2
      rw [map_ofNat]
    rcases ht1 with rfl | rfl <;> rcases hu2 with rfl | rfl
    · refine ⟨?_, rfl, rfl⟩
      simpa using hstu
    · rw [map_one, mul_one, hsr2] at hmap
      rcases hs0 with hs_eq | hs_eq <;> rw [hs_eq] at hmap <;>
        exact absurd hmap (by decide)
    · rw [map_one, mul_one, hsr1] at hmap
      rcases hs0 with hs_eq | hs_eq <;> rw [hs_eq] at hmap <;>
        exact absurd hmap (by decide)
    · rw [hsr1, hsr2] at hmap
      rcases hs0 with hs_eq | hs_eq <;> rw [hs_eq] at hmap <;>
        exact absurd hmap (by decide)
  have hcardK₀ : Nat.card K₀ = 2 := by
    rw [Nat.card_zpowers, DihedralGroup.orderOf_sr]
  have hidxK₀ : K₀.index = 3 := by
    have hmul := K₀.index_mul_card
    rw [hcardK₀, DihedralGroup.nat_card] at hmul
    omega
  have hidxS : S.index = 3 := by
    rw [_root_.Subgroup.index_comap_of_surjective K₀ (dihedralModThreeHom_surjective k), hidxK₀]
  have hcardS : Nat.card S = 2 * k := by
    have hmul := S.index_mul_card
    rw [hidxS, DihedralGroup.nat_card] at hmul
    omega
  have hcardT : Nat.card T = 2 := by
    rw [Nat.card_zpowers, DihedralGroup.orderOf_sr]
  have hcardU : Nat.card U = 2 := by
    rw [Nat.card_zpowers, DihedralGroup.orderOf_sr]
  have hle := htpp.natCard_mul_le_subgroupTppCapacity
  rw [hcardS, hcardT, hcardU] at hle
  omega

/-- For every `k ≥ 1` (`[NeZero k]`), the subgroup TPP ratio of `DihedralGroup (3 * k)` is at least
`4 / 3`. -/
theorem four_thirds_le_subgroupTppRatio_dihedralGroup_three_mul {k : ℕ} [NeZero k] :
    (4 / 3 : ℝ) ≤ subgroupTppRatio (DihedralGroup (3 * k)) := by
  have : NeZero (3 * k) := NeZero.mul
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have hcard : (Nat.card (DihedralGroup (3 * k)) : ℝ) = 6 * (k : ℝ) := by
    rw [DihedralGroup.nat_card]
    push_cast
    ring
  have hcap : (8 : ℝ) * (k : ℝ) ≤ (subgroupTppCapacity (DihedralGroup (3 * k)) : ℝ) := by
    exact_mod_cast eight_mul_le_subgroupTppCapacity_dihedralGroup_three_mul (k := k)
  rw [subgroupTppRatio_def, hcard, le_div_iff₀ (by positivity)]
  linarith

/-- For every `k ≥ 1` (`[NeZero k]`), the subset TPP ratio of `DihedralGroup (3 * k)` is at least
`4 / 3`. -/
theorem four_thirds_le_tppRatio_dihedralGroup_three_mul {k : ℕ} [NeZero k] :
    (4 / 3 : ℝ) ≤ tppRatio (DihedralGroup (3 * k)) := by
  have : NeZero (3 * k) := NeZero.mul
  exact (four_thirds_le_subgroupTppRatio_dihedralGroup_three_mul (k := k)).trans
    (subgroupTppRatio_le_tppRatio (DihedralGroup (3 * k)))

/-- For every `k ≥ 1` (`[NeZero k]`), `DihedralGroup (3 * k)` contains a cyclic normal rotation
subgroup of index `2` and satisfies `4 / 3 ≤ PaperLib.Group.tppRatio (DihedralGroup (3 * k))`. -/
theorem exists_isCyclic_normal_index_two_dihedralGroup_three_mul {k : ℕ} [NeZero k] :
    ∃ H : Subgroup (DihedralGroup (3 * k)),
      H.Normal ∧ IsCyclic H ∧ H.index = 2 ∧
        (4 / 3 : ℝ) ≤ tppRatio (DihedralGroup (3 * k)) := by
  have : NeZero (3 * k) := NeZero.mul
  let H : Subgroup (DihedralGroup (3 * k)) := _root_.Subgroup.zpowers (DihedralGroup.r 1)
  have hk_pos : 0 < k := NeZero.pos k
  have hcardH : Nat.card H = 3 * k := by
    rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one]
  have hidx : H.index = 2 := by
    have hmul := H.index_mul_card
    rw [hcardH, DihedralGroup.nat_card] at hmul
    nlinarith
  exact ⟨H, _root_.Subgroup.normal_of_index_eq_two hidx, inferInstance, hidx,
    four_thirds_le_tppRatio_dihedralGroup_three_mul (k := k)⟩

/-- On the non-abelian dihedral group `DihedralGroup 4` of order `8`, the subset TPP capacity equals
`8`. -/
theorem tppCapacity_dihedralGroup_four :
    tppCapacity (DihedralGroup 4) = 8 := by
  have hcardG : Nat.card (DihedralGroup 4) = 8 := DihedralGroup.nat_card
  refine le_antisymm (tppCapacity_le_iff.mpr fun S T U h ↦ ?_) ?_
  · have hS_ne : Nonempty S := h.nonempty_left.to_subtype
    have hT_ne : Nonempty T := h.nonempty_mid.to_subtype
    have hU_ne : Nonempty U := h.nonempty_right.to_subtype
    have ha1 : 1 ≤ Nat.card S := Nat.card_pos
    have hb1 : 1 ≤ Nat.card T := Nat.card_pos
    have hc1 : 1 ≤ Nat.card U := Nat.card_pos
    have hab : Nat.card S * Nat.card T ≤ 8 := hcardG ▸ h.natCard_mul_le
    have hbc : Nat.card T * Nat.card U ≤ 8 := hcardG ▸ h.natCard_mid_mul_right_le
    have hac : Nat.card S * Nat.card U ≤ 8 := hcardG ▸ h.natCard_left_mul_right_le
    have hsum1 : Nat.card S * (Nat.card T + Nat.card U - 1) ≤ 8 :=
      hcardG ▸ h.natCard_mul_add_sub_one_le
    have hsum2 : Nat.card T * (Nat.card U + Nat.card S - 1) ≤ 8 :=
      hcardG ▸ h.rotate.natCard_mul_add_sub_one_le
    have hsum3 : Nat.card U * (Nat.card S + Nat.card T - 1) ≤ 8 :=
      hcardG ▸ h.rotate.rotate.natCard_mul_add_sub_one_le
    by_cases ha : Nat.card S = 1
    · rw [ha, one_mul]
      exact hbc
    · by_cases hb : Nat.card T = 1
      · rw [hb, mul_one]
        exact hac
      · by_cases hc : Nat.card U = 1
        · rw [hc, mul_one]
          exact hab
        · have ha2 : 2 ≤ Nat.card S := by omega
          have hb2 : 2 ≤ Nat.card T := by omega
          have hc2 : 2 ≤ Nat.card U := by omega
          have hbc3 : 3 ≤ Nat.card T + Nat.card U - 1 := by omega
          have hca3 : 3 ≤ Nat.card U + Nat.card S - 1 := by omega
          have hab3 : 3 ≤ Nat.card S + Nat.card T - 1 := by omega
          have ha3 : Nat.card S * 3 ≤ 8 := (Nat.mul_le_mul_left (Nat.card S) hbc3).trans hsum1
          have hb3 : Nat.card T * 3 ≤ 8 := (Nat.mul_le_mul_left (Nat.card T) hca3).trans hsum2
          have hc3 : Nat.card U * 3 ≤ 8 := (Nat.mul_le_mul_left (Nat.card U) hab3).trans hsum3
          have ha_eq : Nat.card S = 2 := by omega
          have hb_eq : Nat.card T = 2 := by omega
          have hc_eq : Nat.card U = 2 := by omega
          rw [ha_eq, hb_eq, hc_eq]
  · calc 8 = Nat.card (DihedralGroup 4) := hcardG.symm
      _ ≤ subgroupTppCapacity (DihedralGroup 4) :=
          natCard_le_subgroupTppCapacity (DihedralGroup 4)
      _ ≤ tppCapacity (DihedralGroup 4) :=
          subgroupTppCapacity_le_tppCapacity (DihedralGroup 4)

/-- On the non-abelian dihedral group `DihedralGroup 4` of order `8`, the subgroup TPP capacity
equals `8`. -/
theorem subgroupTppCapacity_dihedralGroup_four :
    subgroupTppCapacity (DihedralGroup 4) = 8 := by
  refine le_antisymm
    ((subgroupTppCapacity_le_tppCapacity (DihedralGroup 4)).trans_eq
      tppCapacity_dihedralGroup_four) ?_
  calc 8 = Nat.card (DihedralGroup 4) := (DihedralGroup.nat_card (n := 4)).symm
    _ ≤ subgroupTppCapacity (DihedralGroup 4) :=
        natCard_le_subgroupTppCapacity (DihedralGroup 4)

/-- On the non-abelian dihedral group `DihedralGroup 4` of order `8`,
`PaperLib.Group.tppRatio = 1`, showing that `PaperLib.Group.tppRatio G = 1` does not imply
commutativity of `G`. -/
theorem tppRatio_dihedralGroup_four :
    tppRatio (DihedralGroup 4) = 1 := by
  rw [tppRatio_def, tppCapacity_dihedralGroup_four, DihedralGroup.nat_card]
  norm_num

/-- On the non-abelian dihedral group `DihedralGroup 4` of order `8`,
`PaperLib.Group.subgroupTppRatio = 1`. -/
theorem subgroupTppRatio_dihedralGroup_four :
    subgroupTppRatio (DihedralGroup 4) = 1 := by
  rw [subgroupTppRatio_def, subgroupTppCapacity_dihedralGroup_four, DihedralGroup.nat_card]
  norm_num

end SharpnessBenchmarks

end Group

end PaperLib
