/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.PermutationTriple.GaloisClosure
public import PaperLib.Combinatorics.PermutationTriple.Ramification
public import TauCeti.AlgebraicTopology.ThricePuncturedSphere.CyclicCover
public import TauCeti.Combinatorics.PermutationTriple.OrbitDecomposition.Basic

import TauCeti.AlgebraicTopology.UniversalCover.Deck.Regular.Monodromy

/-!
# Arithmetic Connectedness, Component Count, Ramification, and Genus of Cyclic Covers

For a positive integer `m` (`[NeZero m]`) and exponents `a b : ℕ`, the affine algebraic curve
`CyclicCover m a b` (`y ^ m = t ^ a * (t - 1) ^ b` over `ℂ \ {0, 1}`) projects onto the
thrice-punctured sphere as an `m`-sheeted covering map whose monodromy triple in the standard
root-of-unity numbering is
`PaperLib.AlgebraicTopology.ThricePuncturedSphere.cyclicCoverTriple m a b`
(`(finRotate m ^ a, finRotate m ^ b, (finRotate m ^ (a + b))⁻¹)`).

1. **Powers of cyclic rotation (`finRotate m ^ k`)**: order `m / Nat.gcd m k`, uniform sheet
   minimal period `m / Nat.gcd m k`, full cycle partition
   `Multiset.replicate (Nat.gcd m k) (m / Nat.gcd m k)`, orbit count `Nat.gcd m k`, reflection
   length `m - Nat.gcd m k`, transitivity `Nat.gcd m k = 1`, and triviality `m ∣ k`.
2. **Monodromy group, connected components, and connectedness**: Bézout identification of
   `(cyclicCoverTriple m a b).monodromyGroup` with `Subgroup.zpowers (finRotate m ^ Nat.gcd a b)`,
   canonical bijection `PaperLib.IsCoveringMap.monodromyOrbitEquivConnectedComponents`, component
   count `Nat.card (ConnectedComponents (CyclicCover m a b)) = Nat.gcd m (Nat.gcd a b)`, and the
   five-way `List.TFAE` characterizing connectedness of `CyclicCover m a b`.
3. **Uniform ramification, regularity, Euler characteristic, and genus formula**: unconditional
   cycle counts `(Nat.gcd m a, Nat.gcd m b, Nat.gcd m (a + b))`, order triple
   `(m / Nat.gcd m a, m / Nat.gcd m b, m / Nat.gcd m (a + b))`, uniform ramification, Euler
   characteristic, and total ramification, plus regularity and
   `2 * g = m + 2 - Nat.gcd m a - Nat.gcd m b - Nat.gcd m (a + b)` when
   `Nat.gcd m (Nat.gcd a b) = 1`.
4. **Special families and concrete examples**: diagonal superelliptic covers `(a, b) = (1, 1)`
   (realizing every genus `k : ℕ`), genus-zero covers `b = m - a` unramified at `∞`, prime-degree
   totally ramified Fermat/Lefschetz covers `a + b = p + 1`, and concrete examples in degrees
   `2..5`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.IsCoveringMap.monodromyOrbitEquivConnectedComponents`: canonical bijection between
  monodromy orbits and connected components of a finite-sheeted cover of `ThricePuncturedSphere`.
* `PaperLib.AlgebraicTopology.ThricePuncturedSphere.cyclicCoverTriple`: the cyclic permutation
  triple `(finRotate m ^ a, finRotate m ^ b, (finRotate m ^ (a + b))⁻¹)`.
* In `PaperLib.AlgebraicTopology.ThricePuncturedSphere.CyclicCover`,
  `monodromyOrbitEquivConnectedComponents` identifies `(cyclicCoverTriple m a b).MonodromyOrbit`
  with `ConnectedComponents (CyclicCover m a b)`.

## Main results

* `PaperLib.Equiv.Perm.orderOf_finRotate_pow`, `PaperLib.Equiv.Perm.orderOf_finRotate_pow_inv`,
  `PaperLib.Equiv.Perm.minimalPeriod_finRotate_pow`,
  `PaperLib.Equiv.Perm.parts_partition_finRotate_pow_eq_replicate`,
  `PaperLib.Equiv.Perm.orbitCount_finRotate_pow`,
  `PaperLib.Equiv.Perm.orbitCount_finRotate_pow_inv`,
  `PaperLib.Equiv.Perm.reflectionLength_finRotate_pow`,
  `PaperLib.Equiv.Perm.reflectionLength_finRotate_pow_inv`,
  `PaperLib.Equiv.Perm.orbitCount_finRotate_pow_eq_one_iff`,
  `PaperLib.Equiv.Perm.isPretransitive_zpowers_finRotate_pow_iff`,
  `PaperLib.Equiv.Perm.finRotate_pow_eq_one_iff`: cycle structure, periods, orbit counts, and
  reflection length of powers of `finRotate m`.
* `PaperLib.IsCoveringMap.card_connectedComponents_eq_card_monodromyOrbit`,
  `PaperLib.AlgebraicTopology.ThricePuncturedSphere.monodromyGroup_cyclicCoverTriple`,
  `PaperLib.AlgebraicTopology.ThricePuncturedSphere.card_monodromyGroup_cyclicCoverTriple`,
  `PaperLib.AlgebraicTopology.ThricePuncturedSphere.card_monodromyOrbit_cyclicCoverTriple`,
  `PaperLib.AlgebraicTopology.ThricePuncturedSphere.isConnected_cyclicCoverTriple_iff`: monodromy
  group and orbit count of cyclic covers.
* `PaperLib.AlgebraicTopology.ThricePuncturedSphere.CyclicCover.card_connectedComponents`,
  `PaperLib.AlgebraicTopology.ThricePuncturedSphere.CyclicCover.pathConnectedSpace_iff`,
  `PaperLib.AlgebraicTopology.ThricePuncturedSphere.CyclicCover.connectedSpace_iff`,
  `PaperLib.AlgebraicTopology.ThricePuncturedSphere.CyclicCover.pathConnectedSpace_tfae`,
  `PaperLib.AlgebraicTopology.ThricePuncturedSphere.CyclicCover.isRegular_fst_of_gcd`: exact
  connected-component count, arithmetic connectedness equivalences, and regularity on
  `CyclicCover m a b`.
* `PaperLib.AlgebraicTopology.ThricePuncturedSphere.cycleCounts_cyclicCoverTriple`,
  `PaperLib.AlgebraicTopology.ThricePuncturedSphere.orderTriple_cyclicCoverTriple`,
  `PaperLib.AlgebraicTopology.ThricePuncturedSphere.isUniformlyRamified_cyclicCoverTriple`,
  `PaperLib.AlgebraicTopology.ThricePuncturedSphere.eulerChar_cyclicCoverTriple`,
  `PaperLib.AlgebraicTopology.ThricePuncturedSphere.totalRamification_cyclicCoverTriple`,
  `PaperLib.AlgebraicTopology.ThricePuncturedSphere.isRegular_cyclicCoverTriple`,
  `PaperLib.AlgebraicTopology.ThricePuncturedSphere.two_mul_genus_cyclicCoverTriple`,
  `PaperLib.AlgebraicTopology.ThricePuncturedSphere.genus_cyclicCoverTriple`: ramification,
  regularity, Euler characteristic, and closed-form genus formulas.
* `PaperLib.AlgebraicTopology.ThricePuncturedSphere.genus_cyclicCoverTriple_one_one`,
  `PaperLib.AlgebraicTopology.ThricePuncturedSphere.surjective_genus_cyclicCoverTriple`,
  `PaperLib.AlgebraicTopology.ThricePuncturedSphere.genus_cyclicCoverTriple_sub`,
  `PaperLib.AlgebraicTopology.ThricePuncturedSphere.genus_cyclicCoverTriple_of_prime`: diagonal
  superelliptic, unramified-at-infinity, and prime-degree cyclic families.

## References

* O. Forster, *Lectures on Riemann Surfaces* (1981), Graduate Texts in Mathematics 81, Springer,
  §8.
* E. Girondo and G. González-Diez, *Introduction to Compact Riemann Surfaces and Dessins
  d'Enfants* (2012), London Mathematical Society Student Texts 79, Cambridge University Press,
  §2.7.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press,
  Ch. 1, §1.3, ISBN 0-521-79540-0, Zbl 1044.55001.
* S. K. Lando and A. K. Zvonkin, *Graphs on Surfaces and Their Applications* (2004),
  Springer-Verlag, DOI 10.1007/978-3-540-38361-1.
* R. Miranda, *Algebraic Curves and Riemann Surfaces* (1995), Graduate Studies in Mathematics 5,
  American Mathematical Society, DOI 10.1090/gsm/005.

## Tags

cyclic cover, thrice-punctured sphere, monodromy triple, connectedness, ramification, genus
-/

public section

/-! ### Order, uniform cycle periods, and orbit count of powers of `finRotate` -/

namespace PaperLib.Equiv.Perm

section FinRotatePow

open _root_.Equiv _root_.Equiv.Perm

private lemma finRotate_pow_mem_cyclicTriple (m k : ℕ) :
    finRotate m ^ k ∈ (TauCeti.PermutationTriple.cyclicTriple m).monodromyGroup :=
  pow_mem (TauCeti.PermutationTriple.cyclicTriple m).σ0_mem_monodromyGroup k

variable {m : ℕ} [NeZero m]

/-- For `m ≠ 0` and `k : ℕ`, the `k`-th power `finRotate m ^ k` has order `m / Nat.gcd m k`. -/
theorem orderOf_finRotate_pow (k : ℕ) : orderOf (finRotate m ^ k) = m / Nat.gcd m k := by
  rw [orderOf_pow, TauCeti.orderOf_finRotate (NeZero.ne m)]

/-- For `m ≠ 0` and `k : ℕ`, `(finRotate m ^ k)⁻¹` has order `m / Nat.gcd m k`. -/
theorem orderOf_finRotate_pow_inv (k : ℕ) : orderOf ((finRotate m ^ k)⁻¹) = m / Nat.gcd m k := by
  rw [orderOf_inv, orderOf_finRotate_pow]

/-- Every element `x : Fin m` (`m ≠ 0`) has minimal period `m / Nat.gcd m k` under
`finRotate m ^ k`. -/
theorem minimalPeriod_finRotate_pow (k : ℕ) (x : Fin m) :
    Function.minimalPeriod (⇑(finRotate m ^ k)) x = m / Nat.gcd m k := by
  have hreg := TauCeti.PermutationTriple.isRegular_cyclicTriple (NeZero.ne m)
  rw [hreg.minimalPeriod_eq_orderOf (finRotate_pow_mem_cyclicTriple m k) x, orderOf_finRotate_pow]

/-- For `m ≠ 0` and `k : ℕ`, the number of cycles (including fixed points) of `finRotate m ^ k`
on `Fin m` equals `Nat.gcd m k`. -/
theorem orbitCount_finRotate_pow (k : ℕ) : TauCeti.orbitCount (finRotate m ^ k) = Nat.gcd m k := by
  have hm : 0 < m := NeZero.pos m
  have hreg := TauCeti.PermutationTriple.isRegular_cyclicTriple (NeZero.ne m)
  have hpos : 0 < m / Nat.gcd m k :=
    Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m k)) (Nat.gcd_pos_of_pos_left k hm)
  have hmul := hreg.orbitCount_mul_orderOf (finRotate_pow_mem_cyclicTriple m k)
  rw [orderOf_finRotate_pow] at hmul
  exact Nat.eq_of_mul_eq_mul_right hpos
    (hmul.trans (Nat.mul_div_cancel' (Nat.gcd_dvd_left m k)).symm)

/-- For `m ≠ 0` and `k : ℕ`, the number of cycles (including fixed points) of
`(finRotate m ^ k)⁻¹` on `Fin m` equals `Nat.gcd m k`. -/
theorem orbitCount_finRotate_pow_inv (k : ℕ) :
    TauCeti.orbitCount ((finRotate m ^ k)⁻¹) = Nat.gcd m k := by
  rw [_root_.Equiv.Perm.orbitCount_inv, orbitCount_finRotate_pow]

/-- For `m ≠ 0` and `k : ℕ`, `finRotate m ^ k` decomposes `Fin m` into `Nat.gcd m k` cycles of
uniform length `m / Nat.gcd m k`. -/
theorem parts_partition_finRotate_pow_eq_replicate (k : ℕ) :
    (finRotate m ^ k).partition.parts = Multiset.replicate (Nat.gcd m k) (m / Nat.gcd m k) := by
  have hreg := TauCeti.PermutationTriple.isRegular_cyclicTriple (NeZero.ne m)
  rw [hreg.parts_partition_eq_replicate (finRotate_pow_mem_cyclicTriple m k),
    orbitCount_finRotate_pow, orderOf_finRotate_pow]

/-- For `m ≠ 0` and `k : ℕ`, the reflection length (ramification excess) of `finRotate m ^ k` is
`m - Nat.gcd m k`. -/
theorem reflectionLength_finRotate_pow (k : ℕ) :
    (finRotate m ^ k).reflectionLength = m - Nat.gcd m k := by
  rw [_root_.Equiv.Perm.reflectionLength_def, orbitCount_finRotate_pow]

/-- For `m ≠ 0` and `k : ℕ`, `(finRotate m ^ k)⁻¹` has reflection length
`m - Nat.gcd m k`. -/
theorem reflectionLength_finRotate_pow_inv (k : ℕ) :
    (finRotate m ^ k)⁻¹.reflectionLength = m - Nat.gcd m k := by
  rw [_root_.Equiv.Perm.reflectionLength_inv, reflectionLength_finRotate_pow]

/-- For `m ≠ 0` and `k : ℕ`, `finRotate m ^ k` has a single orbit on `Fin m` if and only if
`Nat.gcd m k = 1`. -/
theorem orbitCount_finRotate_pow_eq_one_iff (k : ℕ) :
    TauCeti.orbitCount (finRotate m ^ k) = 1 ↔ Nat.gcd m k = 1 := by
  rw [orbitCount_finRotate_pow]

/-- For `m ≠ 0` and `k : ℕ`, `Subgroup.zpowers (finRotate m ^ k)` acts transitively on `Fin m`
if and only if `Nat.gcd m k = 1`. -/
theorem isPretransitive_zpowers_finRotate_pow_iff (k : ℕ) :
    MulAction.IsPretransitive (Subgroup.zpowers (finRotate m ^ k)) (Fin m) ↔ Nat.gcd m k = 1 := by
  rw [TauCeti.isPretransitive_zpowers_iff_isConj_finRotate]
  refine ⟨fun hconj ↦ ?_, fun hgcd ↦ ?_⟩
  · obtain ⟨c, hc⟩ := isConj_iff.mp hconj.symm
    have horb := TauCeti.orbitCount_conj c (finRotate m)
    rw [hc, orbitCount_finRotate_pow, TauCeti.orbitCount_finRotate,
      ite_eq_right_iff.mpr fun hm ↦ absurd hm (NeZero.ne m)] at horb
    exact horb
  · exact _root_.Equiv.Perm.partition_eq_of_isConj.mpr <| Nat.Partition.ext <|
      (TauCeti.parts_partition_finRotate_pow (NeZero.ne m) (Nat.coprime_comm.mp hgcd)).trans
        (TauCeti.parts_partition_finRotate (NeZero.ne m)).symm

/-- For `m ≠ 0` and `k : ℕ`, `finRotate m ^ k = 1` if and only if `m ∣ k`. -/
theorem finRotate_pow_eq_one_iff (k : ℕ) : finRotate m ^ k = 1 ↔ m ∣ k := by
  rw [← orderOf_dvd_iff_pow_eq_one, TauCeti.orderOf_finRotate (NeZero.ne m)]

end FinRotatePow

end PaperLib.Equiv.Perm

/-! ### Monodromy orbits and connected components of numbered covers of `ℂ \ {0, 1}` -/

namespace PaperLib.IsCoveringMap

section MonodromyOrbitComponents

open _root_.Equiv Function TauCeti TauCeti.ThricePuncturedSphere

/-- Two points of the numbered fiber of a covering `p : E → ThricePuncturedSphere` over `1/2` are
joined by a path in `E` if and only if their labels lie in the same orbit of
`(hp.monodromyTriple ν).monodromyGroup`. -/
theorem joined_symm_iff_orbitRel {n : ℕ} {E : Type*} [TopologicalSpace E]
    {p : E → ThricePuncturedSphere} (hp : IsCoveringMap p) (ν : p ⁻¹' {basePt} ≃ Fin n)
    (i j : Fin n) :
    Joined (ν.symm i : E) (ν.symm j : E) ↔
      MulAction.orbitRel (hp.monodromyTriple ν).monodromyGroup (Fin n) i j := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_symm, MulAction.mem_orbit_iff]
  refine ⟨fun hj ↦ ?_, fun ⟨⟨g, hg⟩, hgi⟩ ↦ ?_⟩
  · obtain ⟨γ, hγ⟩ := hp.exists_monodromy_eq_of_joined hj
    refine ⟨⟨ν.permCongr (hp.monodromyPerm basePt γ), ?_⟩, ?_⟩
    · rw [hp.monodromyGroup_monodromyTriple]
      exact ⟨hp.monodromyPerm basePt γ, ⟨γ, rfl⟩, rfl⟩
    · simp only [Subgroup.smul_def, Perm.smul_def, _root_.Equiv.permCongr_apply,
        _root_.IsCoveringMap.coe_monodromyPerm, hγ, _root_.Equiv.apply_symm_apply]
  · rw [hp.monodromyGroup_monodromyTriple] at hg
    obtain ⟨_, ⟨γ, rfl⟩, rfl⟩ := hg
    have hmon : hp.monodromy γ.asHom (ν.symm i) = ν.symm j := by
      apply ν.injective
      rw [ν.apply_symm_apply]
      simpa only [Subgroup.smul_def, Perm.smul_def, MulEquiv.coe_toMonoidHom,
        _root_.Equiv.permCongrHom_coe, _root_.Equiv.permCongr_apply,
        _root_.IsCoveringMap.coe_monodromyPerm] using hgi
    rw [← hmon]
    exact hp.joined_monodromy γ.asHom (ν.symm i)

/-- Two points of the numbered fiber of `p : E → ThricePuncturedSphere` over `1/2` lie in the same
connected component of `E` if and only if their labels lie in the same monodromy orbit. -/
theorem connectedComponentsMk_symm_eq_iff {n : ℕ} {E : Type*} [TopologicalSpace E]
    {p : E → ThricePuncturedSphere} (hp : IsCoveringMap p) (ν : p ⁻¹' {basePt} ≃ Fin n)
    (i j : Fin n) :
    ConnectedComponents.mk (ν.symm i : E) = ConnectedComponents.mk (ν.symm j : E) ↔
      MulAction.orbitRel (hp.monodromyTriple ν).monodromyGroup (Fin n) i j := by
  have : LocallyPathConnectedSpace E := hp.isLocalHomeomorph.locallyPathConnectedSpace
  rw [ConnectedComponents.coe_eq_coe, connectedComponent_eq_iff_joined]
  exact joined_symm_iff_orbitRel hp ν i j

/-- Canonical bijection between the orbits of the monodromy group of a numbered finite-sheeted cover
`p : E → ThricePuncturedSphere` and the connected components of the total space `E`. -/
noncomputable def monodromyOrbitEquivConnectedComponents {n : ℕ} {E : Type*}
    [TopologicalSpace E] {p : E → ThricePuncturedSphere} (hp : IsCoveringMap p)
    (ν : p ⁻¹' {basePt} ≃ Fin n) :
    (hp.monodromyTriple ν).MonodromyOrbit ≃ ConnectedComponents E :=
  _root_.Equiv.ofBijective
    (Quotient.lift (fun i : Fin n ↦ ConnectedComponents.mk (ν.symm i : E))
      fun i j hij ↦ (connectedComponentsMk_symm_eq_iff hp ν i j).mpr hij)
    ⟨Quotient.ind₂ fun i j hij ↦
        Quotient.sound ((connectedComponentsMk_symm_eq_iff hp ν i j).mp hij),
      fun c ↦ by
        have : LocallyPathConnectedSpace E := hp.isLocalHomeomorph.locallyPathConnectedSpace
        obtain ⟨e, rfl⟩ := ConnectedComponents.surjective_coe c
        obtain ⟨⟨f, hf⟩, hfb⟩ := hp.comp_subtypeVal_pathComponent_surjective e basePt
        rw [mem_pathComponent_iff] at hf
        let ef : p ⁻¹' {basePt} := ⟨f, hfb⟩
        refine ⟨Quotient.mk _ (ν ef), ?_⟩
        change ConnectedComponents.mk (ν.symm (ν ef) : E) = ConnectedComponents.mk e
        rw [ν.symm_apply_apply, ConnectedComponents.coe_eq_coe, connectedComponent_eq_iff_joined]
        exact hf.symm⟩

/-- Evaluation of `PaperLib.IsCoveringMap.monodromyOrbitEquivConnectedComponents` on a monodromy
orbit class sends `Quotient.mk _ i` to the connected component of `ν.symm i`. -/
@[simp]
theorem monodromyOrbitEquivConnectedComponents_mk {n : ℕ} {E : Type*}
    [TopologicalSpace E] {p : E → ThricePuncturedSphere} (hp : IsCoveringMap p)
    (ν : p ⁻¹' {basePt} ≃ Fin n) (i : Fin n) :
    monodromyOrbitEquivConnectedComponents hp ν (Quotient.mk _ i) =
      ConnectedComponents.mk (ν.symm i : E) := by rfl

/-- Every finite-sheeted cover of `ThricePuncturedSphere` has finitely many connected components. -/
theorem finite_connectedComponents {n : ℕ} {E : Type*} [TopologicalSpace E]
    {p : E → ThricePuncturedSphere} (hp : IsCoveringMap p) (ν : p ⁻¹' {basePt} ≃ Fin n) :
    Finite (ConnectedComponents E) :=
  Finite.of_equiv _ (monodromyOrbitEquivConnectedComponents hp ν)

/-- The number of connected components of a numbered finite-sheeted cover of `ThricePuncturedSphere`
equals the number of orbits of its monodromy group on `Fin n`. -/
theorem card_connectedComponents_eq_card_monodromyOrbit {n : ℕ} {E : Type*}
    [TopologicalSpace E] {p : E → ThricePuncturedSphere} (hp : IsCoveringMap p)
    (ν : p ⁻¹' {basePt} ≃ Fin n) :
    Nat.card (ConnectedComponents E) = Nat.card (hp.monodromyTriple ν).MonodromyOrbit :=
  Nat.card_congr (monodromyOrbitEquivConnectedComponents hp ν).symm

end MonodromyOrbitComponents

end PaperLib.IsCoveringMap

/-! ### The cyclic monodromy triple `cyclicCoverTriple m a b` and its invariants -/

namespace PaperLib.AlgebraicTopology.ThricePuncturedSphere

open _root_.Equiv _root_.Equiv.Perm TauCeti.PermutationTriple
open PaperLib.Equiv.Perm

section CyclicCoverTripleDefs

/-- The cyclic monodromy triple `(r ^ a, r ^ b, (r ^ (a + b))⁻¹)` of degree `m`, where
`r = finRotate m` is the standard cyclic shift on `Fin m`. For `m ≠ 0`, this is the monodromy
triple of `CyclicCover m a b` (`y ^ m = t ^ a * (t - 1) ^ b`) with respect to
`CyclicCover.fiberEquiv`. -/
@[expose] def cyclicCoverTriple (m a b : ℕ) : TauCeti.PermutationTriple m :=
  ofTwo (finRotate m ^ a) (finRotate m ^ b)

/-- Defining equation for `cyclicCoverTriple`. -/
theorem cyclicCoverTriple_def (m a b : ℕ) :
    cyclicCoverTriple m a b = ofTwo (finRotate m ^ a) (finRotate m ^ b) := rfl

/-- The permutation around `0` in `cyclicCoverTriple m a b` is `finRotate m ^ a`. -/
@[simp, grind =]
theorem cyclicCoverTriple_σ0 (m a b : ℕ) : (cyclicCoverTriple m a b).σ0 = finRotate m ^ a := rfl

/-- The permutation around `1` in `cyclicCoverTriple m a b` is `finRotate m ^ b`. -/
@[simp, grind =]
theorem cyclicCoverTriple_σ1 (m a b : ℕ) : (cyclicCoverTriple m a b).σ1 = finRotate m ^ b := rfl

/-- The permutation around `∞` in `cyclicCoverTriple m a b` is `(finRotate m ^ (a + b))⁻¹`. -/
@[simp, grind =]
theorem cyclicCoverTriple_σinf (m a b : ℕ) :
    (cyclicCoverTriple m a b).σinf = (finRotate m ^ (a + b))⁻¹ := by
  rw [cyclicCoverTriple_def, ofTwo_σinf, ← pow_add, add_comm]

/-- For `(a, b) = (1, 0)`, `cyclicCoverTriple m 1 0` recovers `cyclicTriple m`. -/
theorem cyclicCoverTriple_one_zero (m : ℕ) : cyclicCoverTriple m 1 0 = cyclicTriple m :=
  ext_of_two (pow_one _) (pow_zero _)

/-- For `a = 1`, `cyclicCoverTriple m 1 k` recovers `cyclicPowTriple m k`. -/
theorem cyclicCoverTriple_one_left (m k : ℕ) : cyclicCoverTriple m 1 k = cyclicPowTriple m k :=
  ext_of_two ((pow_one _).trans cyclicPowTriple_σ0.symm) cyclicPowTriple_σ1.symm

/-- For `(m, a, b) = (4, 1, 1)`, `cyclicCoverTriple 4 1 1` is `torusTriple`. -/
theorem cyclicCoverTriple_four_one_one : cyclicCoverTriple 4 1 1 = torusTriple :=
  ext_of_two (pow_one _) (pow_one _)

/-- For all `m a b : ℕ`, the monodromy group of `cyclicCoverTriple m a b` is the cyclic subgroup
generated by `finRotate m ^ Nat.gcd a b`. -/
theorem monodromyGroup_cyclicCoverTriple (m a b : ℕ) :
    (cyclicCoverTriple m a b).monodromyGroup = Subgroup.zpowers (finRotate m ^ Nat.gcd a b) := by
  rw [← closure_pair_eq_monodromyGroup, cyclicCoverTriple_σ0, cyclicCoverTriple_σ1,
    Set.insert_eq, Subgroup.closure_union, ← Subgroup.zpowers_eq_closure,
    ← Subgroup.zpowers_eq_closure, ← zpow_natCast (finRotate m) a,
    ← zpow_natCast (finRotate m) b, Subgroup.zpowers_zpow_sup, Int.gcd_natCast_natCast,
    zpow_natCast]

private def zpowersOrbitQuotientEquivSameCycle {α : Type*} (σ : Perm α) :
    MulAction.orbitRel.Quotient (Subgroup.zpowers σ) α ≃ Quotient (SameCycle.setoid σ) :=
  Quotient.congr (_root_.Equiv.refl α) fun x y ↦ by
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_symm,
      ← _root_.Equiv.Perm.sameCycle_iff_mem_orbit_zpowers]
    rfl

private theorem card_orbitRelQuotient_zpowers {α : Type*} (σ : Perm α) :
    Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) α) = TauCeti.orbitCount σ :=
  (Nat.card_congr (zpowersOrbitQuotientEquivSameCycle σ)).trans (TauCeti.orbitCount_def σ).symm

end CyclicCoverTripleDefs

section CyclicCoverTripleInvariants

variable {m : ℕ} [NeZero m] (a b : ℕ)

/-- For `m ≠ 0` and `a b : ℕ`, the monodromy group of `cyclicCoverTriple m a b` has cardinality
`m / Nat.gcd m (Nat.gcd a b)`. -/
theorem card_monodromyGroup_cyclicCoverTriple :
    Nat.card (cyclicCoverTriple m a b).monodromyGroup = m / Nat.gcd m (Nat.gcd a b) := by
  rw [monodromyGroup_cyclicCoverTriple, Nat.card_zpowers, orderOf_finRotate_pow]

/-- For `m ≠ 0`, the number of orbits of `(cyclicCoverTriple m a b).monodromyGroup` on `Fin m`
equals `Nat.gcd m (Nat.gcd a b)`. -/
theorem card_monodromyOrbit_cyclicCoverTriple :
    Nat.card (cyclicCoverTriple m a b).MonodromyOrbit = Nat.gcd m (Nat.gcd a b) := by
  change Nat.card (MulAction.orbitRel.Quotient (cyclicCoverTriple m a b).monodromyGroup (Fin m)) = _
  rw [monodromyGroup_cyclicCoverTriple, card_orbitRelQuotient_zpowers, orbitCount_finRotate_pow]

/-- For `m ≠ 0` and `a b : ℕ`, `cyclicCoverTriple m a b` is connected if and only if
`Nat.gcd m (Nat.gcd a b) = 1`. -/
theorem isConnected_cyclicCoverTriple_iff :
    (cyclicCoverTriple m a b).IsConnected ↔ Nat.gcd m (Nat.gcd a b) = 1 := by
  rw [isConnected_iff, and_iff_right (NeZero.ne m), monodromyGroup_cyclicCoverTriple,
    isPretransitive_zpowers_finRotate_pow_iff]

/-- For `m ≠ 0` and `a b : ℕ`, the monodromy group of `cyclicCoverTriple m a b` has order `m` if
and only if `Nat.gcd m (Nat.gcd a b) = 1`. -/
theorem card_monodromyGroup_cyclicCoverTriple_eq_iff :
    Nat.card (cyclicCoverTriple m a b).monodromyGroup = m ↔ Nat.gcd m (Nat.gcd a b) = 1 := by
  rw [card_monodromyGroup_cyclicCoverTriple, Nat.div_eq_self]
  exact or_iff_right (NeZero.ne m)

/-- For `m ≠ 0` and `a b : ℕ`, the monodromy group of `cyclicCoverTriple m a b` equals
`Subgroup.zpowers (finRotate m)` if and only if `Nat.gcd m (Nat.gcd a b) = 1`. -/
theorem monodromyGroup_cyclicCoverTriple_eq_zpowers_iff :
    (cyclicCoverTriple m a b).monodromyGroup = Subgroup.zpowers (finRotate m) ↔
      Nat.gcd m (Nat.gcd a b) = 1 := by
  rw [← card_monodromyGroup_cyclicCoverTriple_eq_iff]
  refine ⟨fun h ↦ by rw [h, Nat.card_zpowers, TauCeti.orderOf_finRotate (NeZero.ne m)],
    fun hcard ↦ ?_⟩
  have hle : (cyclicCoverTriple m a b).monodromyGroup ≤ Subgroup.zpowers (finRotate m) := by
    rw [monodromyGroup_cyclicCoverTriple, Subgroup.zpowers_le]
    exact Subgroup.npow_mem_zpowers (finRotate m) (Nat.gcd a b)
  exact Subgroup.eq_of_le_of_card_ge hle
    (by rw [hcard, Nat.card_zpowers, TauCeti.orderOf_finRotate (NeZero.ne m)])

/-- Cycle count of `(cyclicCoverTriple m a b).σ0` (`m ≠ 0`). -/
theorem orbitCount_cyclicCoverTriple_σ0 :
    TauCeti.orbitCount (cyclicCoverTriple m a b).σ0 = Nat.gcd m a := by
  rw [cyclicCoverTriple_σ0, orbitCount_finRotate_pow]

/-- Cycle count of `(cyclicCoverTriple m a b).σ1` (`m ≠ 0`). -/
theorem orbitCount_cyclicCoverTriple_σ1 :
    TauCeti.orbitCount (cyclicCoverTriple m a b).σ1 = Nat.gcd m b := by
  rw [cyclicCoverTriple_σ1, orbitCount_finRotate_pow]

/-- Cycle count of `(cyclicCoverTriple m a b).σinf` (`m ≠ 0`). -/
theorem orbitCount_cyclicCoverTriple_σinf :
    TauCeti.orbitCount (cyclicCoverTriple m a b).σinf = Nat.gcd m (a + b) := by
  rw [cyclicCoverTriple_σinf, orbitCount_finRotate_pow_inv]

/-- Ordered cycle counts `(c(σ0), c(σ1), c(σinf))` of `cyclicCoverTriple m a b` (`m ≠ 0`). -/
@[simp]
theorem cycleCounts_cyclicCoverTriple :
    (cyclicCoverTriple m a b).cycleCounts = (Nat.gcd m a, Nat.gcd m b, Nat.gcd m (a + b)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [cycleCounts_σ0, orbitCount_cyclicCoverTriple_σ0]
  · rw [cycleCounts_σ1, orbitCount_cyclicCoverTriple_σ1]
  · rw [cycleCounts_σinf, orbitCount_cyclicCoverTriple_σinf]

/-- Ordered branch-point orders of `cyclicCoverTriple m a b` (`m ≠ 0`). -/
@[simp]
theorem orderTriple_cyclicCoverTriple :
    (cyclicCoverTriple m a b).orderTriple =
      (m / Nat.gcd m a, m / Nat.gcd m b, m / Nat.gcd m (a + b)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [orderTriple_σ0, cyclicCoverTriple_σ0, orderOf_finRotate_pow]
  · rw [orderTriple_σ1, cyclicCoverTriple_σ1, orderOf_finRotate_pow]
  · rw [orderTriple_σinf, cyclicCoverTriple_σinf, orderOf_finRotate_pow_inv]

/-- For every `m ≠ 0` and `a b : ℕ` (connected or disconnected), `cyclicCoverTriple m a b` is
uniformly ramified. -/
theorem isUniformlyRamified_cyclicCoverTriple :
    (cyclicCoverTriple m a b).IsUniformlyRamified := by
  rw [isUniformlyRamified_iff_cycleCounts_orderTriple, cycleCounts_cyclicCoverTriple,
    orderTriple_cyclicCoverTriple]
  exact ⟨Nat.mul_div_cancel' (Nat.gcd_dvd_left m a),
    Nat.mul_div_cancel' (Nat.gcd_dvd_left m b),
    Nat.mul_div_cancel' (Nat.gcd_dvd_left m (a + b))⟩

/-- Closed-form Euler characteristic of `cyclicCoverTriple m a b` (`m ≠ 0`). -/
theorem eulerChar_cyclicCoverTriple :
    (cyclicCoverTriple m a b).eulerChar =
      (Nat.gcd m a : ℤ) + Nat.gcd m b + Nat.gcd m (a + b) - m := by
  rw [eulerChar_eq_cycleCounts, cycleCounts_cyclicCoverTriple]

/-- Subtraction-free total-ramification identity for `cyclicCoverTriple m a b` (`m ≠ 0`). -/
theorem totalRamification_cyclicCoverTriple_add :
    (cyclicCoverTriple m a b).totalRamification +
      Nat.gcd m a + Nat.gcd m b + Nat.gcd m (a + b) = 3 * m := by
  have h := (cyclicCoverTriple m a b).totalRamification_add_orbitCount
  rw [orbitCount_cyclicCoverTriple_σ0, orbitCount_cyclicCoverTriple_σ1,
    orbitCount_cyclicCoverTriple_σinf] at h
  exact h

/-- Closed-form total ramification of `cyclicCoverTriple m a b` (`m ≠ 0`). -/
theorem totalRamification_cyclicCoverTriple :
    (cyclicCoverTriple m a b).totalRamification =
      3 * m - Nat.gcd m a - Nat.gcd m b - Nat.gcd m (a + b) := by
  have h := totalRamification_cyclicCoverTriple_add (m := m) a b; omega

end CyclicCoverTripleInvariants

section ConnectedCyclicCoverTriple

variable {m a b : ℕ} [NeZero m]

/-- Whenever `Nat.gcd m (Nat.gcd a b) = 1` (`m ≠ 0`), `cyclicCoverTriple m a b` is regular. -/
theorem isRegular_cyclicCoverTriple (h : Nat.gcd m (Nat.gcd a b) = 1) :
    (cyclicCoverTriple m a b).IsRegular :=
  isRegular_iff_card_monodromyGroup.mpr
    ⟨(isConnected_cyclicCoverTriple_iff a b).mpr h,
      (card_monodromyGroup_cyclicCoverTriple_eq_iff a b).mpr h⟩

/-- For `m ≠ 0` and `a b : ℕ`, `cyclicCoverTriple m a b` is regular if and only if
`Nat.gcd m (Nat.gcd a b) = 1` (every connected cyclic cover is automatically Galois). -/
theorem isRegular_cyclicCoverTriple_iff :
    (cyclicCoverTriple m a b).IsRegular ↔ Nat.gcd m (Nat.gcd a b) = 1 :=
  ⟨fun hr ↦ (isConnected_cyclicCoverTriple_iff a b).mp hr.isConnected, isRegular_cyclicCoverTriple⟩

/-- Whenever `Nat.gcd m (Nat.gcd a b) = 1` (`m ≠ 0`), the combinatorial automorphism group of
`cyclicCoverTriple m a b` is `Subgroup.zpowers (finRotate m)`. -/
theorem automorphismGroup_cyclicCoverTriple_of_gcd (h : Nat.gcd m (Nat.gcd a b) = 1) :
    (cyclicCoverTriple m a b).automorphismGroup = Subgroup.zpowers (finRotate m) := by
  have hmon : (cyclicCoverTriple m a b).monodromyGroup = (cyclicTriple m).monodromyGroup :=
    ((monodromyGroup_cyclicCoverTriple_eq_zpowers_iff a b).mpr h).trans
      monodromyGroup_cyclicTriple.symm
  rw [automorphismGroup_eq_centralizer_monodromyGroup, hmon,
    ← automorphismGroup_eq_centralizer_monodromyGroup, automorphismGroup_cyclicTriple]

/-- Subtraction-free genus identity for a connected cyclic monodromy triple (`m ≠ 0` and
`Nat.gcd m (Nat.gcd a b) = 1`), guarding subtraction and division by `2` in the genus formula. -/
theorem two_mul_genus_cyclicCoverTriple_add (h : Nat.gcd m (Nat.gcd a b) = 1) :
    2 * (cyclicCoverTriple m a b).genus +
      Nat.gcd m a + Nat.gcd m b + Nat.gcd m (a + b) = m + 2 := by
  have hchi := ((isConnected_cyclicCoverTriple_iff a b).mpr h).two_sub_two_mul_genus
  rw [eulerChar_cyclicCoverTriple] at hchi; omega

/-- Closed-form double-genus formula for `cyclicCoverTriple m a b` when `m ≠ 0` and
`Nat.gcd m (Nat.gcd a b) = 1`. -/
theorem two_mul_genus_cyclicCoverTriple (h : Nat.gcd m (Nat.gcd a b) = 1) :
    2 * (cyclicCoverTriple m a b).genus =
      m + 2 - Nat.gcd m a - Nat.gcd m b - Nat.gcd m (a + b) := by
  have hadd := two_mul_genus_cyclicCoverTriple_add h; omega

/-- Closed-form genus formula for `cyclicCoverTriple m a b` when `m ≠ 0` and
`Nat.gcd m (Nat.gcd a b) = 1`. -/
theorem genus_cyclicCoverTriple (h : Nat.gcd m (Nat.gcd a b) = 1) :
    (cyclicCoverTriple m a b).genus =
      (m + 2 - Nat.gcd m a - Nat.gcd m b - Nat.gcd m (a + b)) / 2 := by
  have htwo := two_mul_genus_cyclicCoverTriple h; omega

end ConnectedCyclicCoverTriple

/-! ### Combinatorial specializations: diagonal, unramified-at-infinity, and prime-degree covers -/

section SpecialFamilies

private lemma gcd_gcd_eq_one_of_left {m a b : ℕ} (h : Nat.gcd m a = 1) :
    Nat.gcd m (Nat.gcd a b) = 1 := by
  refine Nat.eq_one_of_dvd_one ?_
  rw [← h]
  exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    ((Nat.gcd_dvd_right m (Nat.gcd a b)).trans (Nat.gcd_dvd_left a b))

/-- For every `m ≠ 0`, the diagonal cyclic triple `cyclicCoverTriple m 1 1` is connected. -/
theorem isConnected_cyclicCoverTriple_one_one {m : ℕ} [NeZero m] :
    (cyclicCoverTriple m 1 1).IsConnected := (isConnected_cyclicCoverTriple_iff 1 1).mpr (by simp)

/-- For every `m ≠ 0`, the diagonal cyclic triple `cyclicCoverTriple m 1 1` is regular. -/
theorem isRegular_cyclicCoverTriple_one_one {m : ℕ} [NeZero m] :
    (cyclicCoverTriple m 1 1).IsRegular := isRegular_cyclicCoverTriple (by simp)

/-- For `m ≠ 0`, `cyclicCoverTriple m 1 1` has cycle counts `(1, 1, Nat.gcd m 2)`. -/
theorem cycleCounts_cyclicCoverTriple_one_one {m : ℕ} [NeZero m] :
    (cyclicCoverTriple m 1 1).cycleCounts = (1, 1, Nat.gcd m 2) := by simp

/-- For `m ≠ 0`, `cyclicCoverTriple m 1 1` has Euler characteristic `2 + Nat.gcd m 2 - m`. -/
theorem eulerChar_cyclicCoverTriple_one_one {m : ℕ} [NeZero m] :
    (cyclicCoverTriple m 1 1).eulerChar = 2 + (Nat.gcd m 2 : ℤ) - m := by
  rw [eulerChar_cyclicCoverTriple]; simp only [Nat.gcd_one_right, Nat.cast_one]; ring

/-- For `m ≠ 0`, the genus of `cyclicCoverTriple m 1 1` equals `(m - Nat.gcd m 2) / 2`. -/
theorem genus_cyclicCoverTriple_one_one_eq_sub_gcd {m : ℕ} [NeZero m] :
    (cyclicCoverTriple m 1 1).genus = (m - Nat.gcd m 2) / 2 := by
  have h := two_mul_genus_cyclicCoverTriple_add (m := m) (a := 1) (b := 1) (by simp)
  simp only [Nat.gcd_one_right] at h
  change 2 * (cyclicCoverTriple m 1 1).genus + 1 + 1 + Nat.gcd m 2 = m + 2 at h; omega

/-- For odd degree `2 * k + 1`, `cyclicCoverTriple (2 * k + 1) 1 1` has genus `k`. -/
theorem genus_cyclicCoverTriple_odd_one_one (k : ℕ) :
    (cyclicCoverTriple (2 * k + 1) 1 1).genus = k := by
  have hgcd : Nat.gcd (2 * k + 1) 2 = 1 := by
    rw [Nat.gcd_comm]; exact Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by omega)
  rw [genus_cyclicCoverTriple_one_one_eq_sub_gcd, hgcd]; omega

/-- Every natural number `g : ℕ` is realized as the genus of a connected regular cyclic cover of
the thrice-punctured sphere (`cyclicCoverTriple (2 * g + 1) 1 1`). -/
theorem surjective_genus_cyclicCoverTriple :
    Function.Surjective fun g : ℕ ↦ (cyclicCoverTriple (2 * g + 1) 1 1).genus :=
  fun g ↦ ⟨g, genus_cyclicCoverTriple_odd_one_one g⟩

/-- For positive even degree `2 * k` (`1 ≤ k`), `cyclicCoverTriple (2 * k) 1 1` has genus
`k - 1`. -/
theorem genus_cyclicCoverTriple_even_one_one {k : ℕ} (hk : 1 ≤ k) :
    (cyclicCoverTriple (2 * k) 1 1).genus = k - 1 := by
  have : NeZero (2 * k) := ⟨by omega⟩
  rw [genus_cyclicCoverTriple_one_one_eq_sub_gcd, Nat.gcd_eq_right (Nat.dvd_mul_right 2 k)]; omega

/-- For every `m ≠ 0`, the genus of `cyclicCoverTriple m 1 1` equals `(m - 1) / 2`. -/
theorem genus_cyclicCoverTriple_one_one {m : ℕ} [NeZero m] :
    (cyclicCoverTriple m 1 1).genus = (m - 1) / 2 := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have hk : 1 ≤ k := by have hm := NeZero.pos (2 * k); omega
    rw [genus_cyclicCoverTriple_even_one_one hk]; omega
  · rw [genus_cyclicCoverTriple_odd_one_one]; omega

private theorem gcd_sub_self_right {m a : ℕ} (ha : a ≤ m) :
    Nat.gcd m (m - a) = Nat.gcd m a := by
  refine Nat.dvd_antisymm (Nat.dvd_gcd (Nat.gcd_dvd_left m (m - a)) ?_)
    (Nat.dvd_gcd (Nat.gcd_dvd_left m a)
      (Nat.dvd_sub (Nat.gcd_dvd_left m a) (Nat.gcd_dvd_right m a)))
  have hm : Nat.gcd m (m - a) ∣ (m - a) + a := by
    rw [Nat.sub_add_cancel ha]; exact Nat.gcd_dvd_left m (m - a)
  exact (Nat.dvd_add_right (Nat.gcd_dvd_right m (m - a))).mp hm

private lemma neZero_of_le_of_gcd_eq_one {m a : ℕ} (ha : a ≤ m) (hcop : Nat.gcd m a = 1) :
    NeZero m :=
  ⟨fun hm ↦ by
    subst hm
    rw [Nat.le_zero.mp ha, Nat.gcd_zero_left] at hcop
    exact one_ne_zero hcop.symm⟩

/-- For `a ≤ m`, `cyclicCoverTriple m a (m - a)` is unramified (`σinf = 1`) over `∞`. -/
theorem cyclicCoverTriple_sub_σinf_eq_one {m a : ℕ} (ha : a ≤ m) :
    (cyclicCoverTriple m a (m - a)).σinf = 1 := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [Nat.le_zero.mp ha]; exact Subsingleton.elim _ _
  · have : NeZero m := ⟨hm⟩
    rw [cyclicCoverTriple_σinf, Nat.add_sub_of_le ha, (finRotate_pow_eq_one_iff m).mpr dvd_rfl,
      inv_one]

/-- For `a ≤ m` with `Nat.gcd m a = 1`, `cyclicCoverTriple m a (m - a)` is connected. -/
theorem isConnected_cyclicCoverTriple_sub {m a : ℕ} (ha : a ≤ m) (hcop : Nat.gcd m a = 1) :
    (cyclicCoverTriple m a (m - a)).IsConnected := by
  have : NeZero m := neZero_of_le_of_gcd_eq_one ha hcop
  rw [isConnected_cyclicCoverTriple_iff]
  exact gcd_gcd_eq_one_of_left hcop

/-- For `a ≤ m` with `Nat.gcd m a = 1`, `cyclicCoverTriple m a (m - a)` is regular. -/
theorem isRegular_cyclicCoverTriple_sub {m a : ℕ} (ha : a ≤ m) (hcop : Nat.gcd m a = 1) :
    (cyclicCoverTriple m a (m - a)).IsRegular := by
  have : NeZero m := neZero_of_le_of_gcd_eq_one ha hcop
  exact isRegular_cyclicCoverTriple (gcd_gcd_eq_one_of_left hcop)

/-- For `a ≤ m` with `Nat.gcd m a = 1`, `cyclicCoverTriple m a (m - a)` has cycle counts
`(1, 1, m)`. -/
theorem cycleCounts_cyclicCoverTriple_sub {m a : ℕ} (ha : a ≤ m) (hcop : Nat.gcd m a = 1) :
    (cyclicCoverTriple m a (m - a)).cycleCounts = (1, 1, m) := by
  have : NeZero m := neZero_of_le_of_gcd_eq_one ha hcop
  rw [cycleCounts_cyclicCoverTriple, gcd_sub_self_right ha, hcop, Nat.add_sub_of_le ha,
    Nat.gcd_self]

/-- For `a ≤ m` with `Nat.gcd m a = 1`, `cyclicCoverTriple m a (m - a)` has Euler characteristic
`2`. -/
theorem eulerChar_cyclicCoverTriple_sub {m a : ℕ} (ha : a ≤ m) (hcop : Nat.gcd m a = 1) :
    (cyclicCoverTriple m a (m - a)).eulerChar = 2 := by
  rw [eulerChar_eq_cycleCounts, cycleCounts_cyclicCoverTriple_sub ha hcop]; dsimp only; omega

/-- For `a ≤ m` with `Nat.gcd m a = 1`, `cyclicCoverTriple m a (m - a)` has genus `0`. -/
theorem genus_cyclicCoverTriple_sub {m a : ℕ} (ha : a ≤ m) (hcop : Nat.gcd m a = 1) :
    (cyclicCoverTriple m a (m - a)).genus = 0 :=
  (genus_eq_zero_iff_eulerChar_eq_two (isConnected_cyclicCoverTriple_sub ha hcop)).mpr
    (eulerChar_cyclicCoverTriple_sub ha hcop)

private theorem gcd_prime_of_add_eq_succ {p a b : ℕ} (hp : p.Prime) (hap : a < p) (hbp : b < p)
    (hab : a + b = p + 1) :
    Nat.gcd p a = 1 ∧ Nat.gcd p b = 1 ∧ Nat.gcd p (a + b) = 1 := by
  refine ⟨hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hap),
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hbp), ?_⟩
  rw [hab]
  exact hp.coprime_iff_not_dvd.mpr fun hdvd ↦
    hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp hdvd)

/-- For a prime `p` and `a < p`, `b < p` with `a + b = p + 1`, `cyclicCoverTriple p a b` is
connected. -/
theorem isConnected_cyclicCoverTriple_of_prime {p a b : ℕ} (hp : p.Prime) (hap : a < p)
    (hbp : b < p) (hab : a + b = p + 1) :
    (cyclicCoverTriple p a b).IsConnected := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨hpa, -, -⟩ := gcd_prime_of_add_eq_succ hp hap hbp hab
  rw [isConnected_cyclicCoverTriple_iff]
  exact gcd_gcd_eq_one_of_left hpa

/-- For a prime `p` and `a < p`, `b < p` with `a + b = p + 1`, `cyclicCoverTriple p a b` is
regular. -/
theorem isRegular_cyclicCoverTriple_of_prime {p a b : ℕ} (hp : p.Prime) (hap : a < p)
    (hbp : b < p) (hab : a + b = p + 1) :
    (cyclicCoverTriple p a b).IsRegular := by
  have : NeZero p := ⟨hp.ne_zero⟩
  exact isRegular_cyclicCoverTriple ((isConnected_cyclicCoverTriple_iff a b).mp
    (isConnected_cyclicCoverTriple_of_prime hp hap hbp hab))

/-- For a prime `p` and `a < p`, `b < p` with `a + b = p + 1`, `cyclicCoverTriple p a b` is totally
ramified over all three branch points (`cycleCounts = (1, 1, 1)`). -/
theorem cycleCounts_cyclicCoverTriple_of_prime {p a b : ℕ} (hp : p.Prime) (hap : a < p)
    (hbp : b < p) (hab : a + b = p + 1) :
    (cyclicCoverTriple p a b).cycleCounts = (1, 1, 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨hpa, hpb, hpab⟩ := gcd_prime_of_add_eq_succ hp hap hbp hab
  rw [cycleCounts_cyclicCoverTriple, hpa, hpb, hpab]

/-- For a prime `p` and `a < p`, `b < p` with `a + b = p + 1`, `cyclicCoverTriple p a b` has Euler
characteristic `3 - p`. -/
theorem eulerChar_cyclicCoverTriple_of_prime {p a b : ℕ} (hp : p.Prime) (hap : a < p)
    (hbp : b < p) (hab : a + b = p + 1) :
    (cyclicCoverTriple p a b).eulerChar = 3 - (p : ℤ) := by
  rw [eulerChar_eq_cycleCounts, cycleCounts_cyclicCoverTriple_of_prime hp hap hbp hab]
  dsimp only; omega

/-- For a prime `p` and `a < p`, `b < p` with `a + b = p + 1`, `cyclicCoverTriple p a b` has genus
`(p - 1) / 2`. -/
theorem genus_cyclicCoverTriple_of_prime {p a b : ℕ} (hp : p.Prime) (hap : a < p) (hbp : b < p)
    (hab : a + b = p + 1) :
    (cyclicCoverTriple p a b).genus = (p - 1) / 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hchi := (isConnected_cyclicCoverTriple_of_prime hp hap hbp hab).two_sub_two_mul_genus
  rw [eulerChar_cyclicCoverTriple_of_prime hp hap hbp hab] at hchi; omega

/-- For any odd prime `p` (`p ≠ 2`), the symmetric Fermat/Lefschetz triple
`cyclicCoverTriple p ((p + 1) / 2) ((p + 1) / 2)` is regular of genus `(p - 1) / 2`. -/
theorem genus_cyclicCoverTriple_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (cyclicCoverTriple p ((p + 1) / 2) ((p + 1) / 2)).IsRegular ∧
      (cyclicCoverTriple p ((p + 1) / 2) ((p + 1) / 2)).genus = (p - 1) / 2 := by
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hlt : (p + 1) / 2 < p := by omega
  have hsum : (p + 1) / 2 + (p + 1) / 2 = p + 1 := by omega
  exact ⟨isRegular_cyclicCoverTriple_of_prime hp hlt hlt hsum,
    genus_cyclicCoverTriple_of_prime hp hlt hlt hsum⟩

end SpecialFamilies

/-! ### Concrete combinatorial examples -/

section CombinatorialExamples

/-- The Legendre quadratic triple `cyclicCoverTriple 2 1 1` has Euler characteristic `2`. -/
theorem eulerChar_cyclicCoverTriple_two_one_one :
    (cyclicCoverTriple 2 1 1).eulerChar = 2 := by rw [eulerChar_cyclicCoverTriple_one_one]; decide

/-- The Legendre quadratic triple `cyclicCoverTriple 2 1 1` has genus `0`. -/
theorem genus_cyclicCoverTriple_two_one_one :
    (cyclicCoverTriple 2 1 1).genus = 0 := by rw [genus_cyclicCoverTriple_one_one]

/-- The degree-`3` cyclic triple `cyclicCoverTriple 3 1 1` has cycle counts `(1, 1, 1)`. -/
theorem cycleCounts_cyclicCoverTriple_three_one_one :
    (cyclicCoverTriple 3 1 1).cycleCounts = (1, 1, 1) := by
  rw [cycleCounts_cyclicCoverTriple]; decide

/-- The degree-`3` cyclic triple `cyclicCoverTriple 3 1 1` has Euler characteristic `0`. -/
theorem eulerChar_cyclicCoverTriple_three_one_one :
    (cyclicCoverTriple 3 1 1).eulerChar = 0 := by rw [eulerChar_cyclicCoverTriple_one_one]; decide

/-- The degree-`3` cyclic triple `cyclicCoverTriple 3 1 1` has genus `1`. -/
theorem genus_cyclicCoverTriple_three_one_one :
    (cyclicCoverTriple 3 1 1).genus = 1 := by rw [genus_cyclicCoverTriple_one_one]

/-- The degree-`4` superelliptic triple `cyclicCoverTriple 4 1 1` has cycle counts `(1, 1, 2)`. -/
theorem cycleCounts_cyclicCoverTriple_four_one_one :
    (cyclicCoverTriple 4 1 1).cycleCounts = (1, 1, 2) := by
  rw [cycleCounts_cyclicCoverTriple]; decide

/-- The degree-`4` superelliptic triple `cyclicCoverTriple 4 1 1` has Euler characteristic `0`. -/
theorem eulerChar_cyclicCoverTriple_four_one_one :
    (cyclicCoverTriple 4 1 1).eulerChar = 0 := by rw [eulerChar_cyclicCoverTriple_one_one]; decide

/-- The degree-`4` superelliptic triple `cyclicCoverTriple 4 1 1` has genus `1`. -/
theorem genus_cyclicCoverTriple_four_one_one :
    (cyclicCoverTriple 4 1 1).genus = 1 := by rw [genus_cyclicCoverTriple_one_one]

/-- The degree-`5` cyclic triple `cyclicCoverTriple 5 1 1` has Euler characteristic `-2`. -/
theorem eulerChar_cyclicCoverTriple_five_one_one :
    (cyclicCoverTriple 5 1 1).eulerChar = -2 := by rw [eulerChar_cyclicCoverTriple_one_one]; decide

/-- The degree-`5` cyclic triple `cyclicCoverTriple 5 1 1` has genus `2`. -/
theorem genus_cyclicCoverTriple_five_one_one :
    (cyclicCoverTriple 5 1 1).genus = 2 := by rw [genus_cyclicCoverTriple_one_one]

/-- In degree `4`, `cyclicCoverTriple 4 2 2` is disconnected (`Nat.gcd 4 2 = 2 ≠ 1`). -/
theorem not_isConnected_cyclicCoverTriple_four_two_two :
    ¬ (cyclicCoverTriple 4 2 2).IsConnected := by rw [isConnected_cyclicCoverTriple_iff]; decide

/-- In degree `4`, `cyclicCoverTriple 4 2 2` has monodromy group of order `2`. -/
theorem card_monodromyGroup_cyclicCoverTriple_four_two_two :
    Nat.card (cyclicCoverTriple 4 2 2).monodromyGroup = 2 := by
  rw [card_monodromyGroup_cyclicCoverTriple]; decide

end CombinatorialExamples

end PaperLib.AlgebraicTopology.ThricePuncturedSphere

/-! ### Connectedness, component count, regularity, and examples on `CyclicCover m a b` -/

namespace PaperLib.AlgebraicTopology.ThricePuncturedSphere.CyclicCover

open Function TauCeti.PermutationTriple TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.CyclicCover

section General

variable {m a b : ℕ} [NeZero m]

/-- The monodromy triple of `CyclicCover m a b` (`y ^ m = t ^ a * (t - 1) ^ b`, `m ≠ 0`) with
respect to `CyclicCover.fiberEquiv` is `cyclicCoverTriple m a b`. -/
theorem monodromyTriple_fiberEquiv_eq_cyclicCoverTriple :
    (isCoveringMap_fst (m := m) (a := a) (b := b)).monodromyTriple fiberEquiv =
      cyclicCoverTriple m a b :=
  monodromyTriple_fiberEquiv

/-- For `m ≠ 0`, `CyclicCover m a b` is locally path-connected, being a covering space of the
locally path-connected space `ThricePuncturedSphere`. -/
scoped instance instLocallyPathConnectedSpace : LocallyPathConnectedSpace (CyclicCover m a b) :=
  isCoveringMap_fst.isLocalHomeomorph.locallyPathConnectedSpace

/-- For `m ≠ 0`, `CyclicCover m a b` is nontrivial, witnessed by lifts over the distinct base
points `1 / 2` and `2` of `ThricePuncturedSphere`. -/
scoped instance instNontrivial : Nontrivial (CyclicCover m a b) := by
  let x₀ : CyclicCover m a b := (fiberPoint (m := m) (a := a) (b := b) 0).1
  have hx₀ : Pullback.fst x₀ = basePt := (fiberPoint (m := m) (a := a) (b := b) 0).2
  let u₂ : TauCeti.ThricePuncturedSphere := ⟨(2 : ℂ), by norm_num, by norm_num⟩
  let y₂ : ℂ := Complex.exp ((a : ℂ) * Complex.log 2 / (m : ℂ))
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hy₂ : y₂ ^ m = (u₂ : ℂ) ^ a * ((u₂ : ℂ) - 1) ^ b := by
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    change Complex.exp ((a : ℂ) * Complex.log 2 / (m : ℂ)) ^ m =
      (2 : ℂ) ^ a * ((2 : ℂ) - 1) ^ b
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hm, Complex.exp_nat_mul, Complex.exp_log h2]
    norm_num
  let x₁ : CyclicCover m a b := mk u₂ y₂ hy₂
  refine ⟨x₀, x₁, fun h ↦ ?_⟩
  have hbase : (basePt : ℂ) = (2 : ℂ) := by
    have := congrArg (fun x : CyclicCover m a b ↦ (x.fst : ℂ)) h
    simpa only [hx₀, x₁, fst_mk] using this
  rw [coe_basePt] at hbase
  norm_num at hbase

/-- Canonical bijection between the monodromy orbits of `cyclicCoverTriple m a b` and the connected
components of `CyclicCover m a b` (`m ≠ 0`). -/
noncomputable def monodromyOrbitEquivConnectedComponents :
    (cyclicCoverTriple m a b).MonodromyOrbit ≃ ConnectedComponents (CyclicCover m a b) :=
  (_root_.Equiv.cast
    (congrArg MonodromyOrbit monodromyTriple_fiberEquiv_eq_cyclicCoverTriple.symm)).trans
    (PaperLib.IsCoveringMap.monodromyOrbitEquivConnectedComponents isCoveringMap_fst fiberEquiv)

/-- Defining equation for `CyclicCover.monodromyOrbitEquivConnectedComponents`. -/
theorem monodromyOrbitEquivConnectedComponents_def :
    (monodromyOrbitEquivConnectedComponents (m := m) (a := a) (b := b)) =
      (_root_.Equiv.cast
        (congrArg MonodromyOrbit monodromyTriple_fiberEquiv_eq_cyclicCoverTriple.symm)).trans
        (PaperLib.IsCoveringMap.monodromyOrbitEquivConnectedComponents isCoveringMap_fst
          fiberEquiv) := by rfl

/-- Evaluation of `CyclicCover.monodromyOrbitEquivConnectedComponents` on `Quotient.mk _ i` yields
the connected component of `fiberEquiv.symm i`. -/
@[simp] theorem monodromyOrbitEquivConnectedComponents_mk (i : Fin m) :
    monodromyOrbitEquivConnectedComponents (m := m) (a := a) (b := b) (Quotient.mk _ i) =
      ConnectedComponents.mk
        (((fiberEquiv (m := m) (a := a) (b := b)).symm i).1 : CyclicCover m a b) := by
  have hcast : ∀ (t : TauCeti.PermutationTriple m) (ht : t = cyclicCoverTriple m a b),
      _root_.Equiv.cast (congrArg MonodromyOrbit ht.symm)
          (@Quotient.mk _ (MulAction.orbitRel (cyclicCoverTriple m a b).monodromyGroup (Fin m)) i) =
        @Quotient.mk _ (MulAction.orbitRel t.monodromyGroup (Fin m)) i := by
    rintro _ rfl; rfl
  rw [monodromyOrbitEquivConnectedComponents_def, _root_.Equiv.trans_apply,
    hcast _ monodromyTriple_fiberEquiv_eq_cyclicCoverTriple,
    PaperLib.IsCoveringMap.monodromyOrbitEquivConnectedComponents_mk]

/-- For `m ≠ 0`, `CyclicCover m a b` has finitely many connected components. -/
scoped instance instFiniteConnectedComponents : Finite (ConnectedComponents (CyclicCover m a b)) :=
  PaperLib.IsCoveringMap.finite_connectedComponents isCoveringMap_fst
    (fiberEquiv (m := m) (a := a) (b := b))

/-- **Exact connected-component count of a cyclic cover**: for `m ≠ 0` and `a b : ℕ`, the
topological space `CyclicCover m a b` has `Nat.gcd m (Nat.gcd a b)` connected components. -/
theorem card_connectedComponents :
    Nat.card (ConnectedComponents (CyclicCover m a b)) = Nat.gcd m (Nat.gcd a b) := by
  rw [PaperLib.IsCoveringMap.card_connectedComponents_eq_card_monodromyOrbit isCoveringMap_fst
      (fiberEquiv (m := m) (a := a) (b := b)),
    monodromyTriple_fiberEquiv_eq_cyclicCoverTriple, card_monodromyOrbit_cyclicCoverTriple]

/-- For `m ≠ 0`, `CyclicCover m a b` is path-connected if and only if it is connected. -/
theorem pathConnectedSpace_iff_connectedSpace :
    PathConnectedSpace (CyclicCover m a b) ↔ ConnectedSpace (CyclicCover m a b) :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ PathConnectedSpace.of_locallyPathConnectedSpace⟩

/-- For `m ≠ 0`, `CyclicCover m a b` is path-connected if and only if its monodromy triple
`cyclicCoverTriple m a b` is connected. -/
theorem pathConnectedSpace_iff_isConnected :
    PathConnectedSpace (CyclicCover m a b) ↔ (cyclicCoverTriple m a b).IsConnected := by
  rw [← isCoveringMap_fst.isConnected_monodromyTriple_iff
      (fiberEquiv (m := m) (a := a) (b := b)),
    monodromyTriple_fiberEquiv_eq_cyclicCoverTriple]

/-- **Arithmetic path-connectedness criterion**: for `m ≠ 0`, `CyclicCover m a b` is
path-connected if and only if `Nat.gcd m (Nat.gcd a b) = 1`. -/
theorem pathConnectedSpace_iff :
    PathConnectedSpace (CyclicCover m a b) ↔ Nat.gcd m (Nat.gcd a b) = 1 := by
  rw [pathConnectedSpace_iff_isConnected, isConnected_cyclicCoverTriple_iff]

/-- **Arithmetic connectedness criterion**: for `m ≠ 0` and `a b : ℕ`, `CyclicCover m a b` is
connected if and only if `Nat.gcd m (Nat.gcd a b) = 1`. -/
theorem connectedSpace_iff :
    ConnectedSpace (CyclicCover m a b) ↔ Nat.gcd m (Nat.gcd a b) = 1 := by
  rw [← pathConnectedSpace_iff_connectedSpace, pathConnectedSpace_iff]

/-- **Five-way equivalence for path-connectedness of `CyclicCover m a b`** (`m ≠ 0`). -/
theorem pathConnectedSpace_tfae :
    List.TFAE
      [PathConnectedSpace (CyclicCover m a b), (cyclicCoverTriple m a b).IsConnected,
       (cyclicCoverTriple m a b).monodromyGroup = Subgroup.zpowers (finRotate m),
       Nat.card (cyclicCoverTriple m a b).monodromyGroup = m, Nat.gcd m (Nat.gcd a b) = 1] := by
  tfae_have 1 ↔ 2 := pathConnectedSpace_iff_isConnected
  tfae_have 2 ↔ 5 := isConnected_cyclicCoverTriple_iff a b
  tfae_have 3 ↔ 5 := monodromyGroup_cyclicCoverTriple_eq_zpowers_iff a b
  tfae_have 4 ↔ 5 := card_monodromyGroup_cyclicCoverTriple_eq_iff a b
  tfae_finish

/-- **Five-way equivalence for connectedness of `CyclicCover m a b`** (`m ≠ 0`). -/
theorem connectedSpace_tfae :
    List.TFAE
      [ConnectedSpace (CyclicCover m a b), (cyclicCoverTriple m a b).IsConnected,
       (cyclicCoverTriple m a b).monodromyGroup = Subgroup.zpowers (finRotate m),
       Nat.card (cyclicCoverTriple m a b).monodromyGroup = m, Nat.gcd m (Nat.gcd a b) = 1] := by
  tfae_have 1 ↔ 2 :=
    pathConnectedSpace_iff_connectedSpace.symm.trans pathConnectedSpace_iff_isConnected
  tfae_have 2 ↔ 5 := isConnected_cyclicCoverTriple_iff a b
  tfae_have 3 ↔ 5 := monodromyGroup_cyclicCoverTriple_eq_zpowers_iff a b
  tfae_have 4 ↔ 5 := card_monodromyGroup_cyclicCoverTriple_eq_iff a b
  tfae_finish

/-- If `Nat.gcd m a = 1` (`m ≠ 0`), then `CyclicCover m a b` is path-connected. -/
theorem pathConnectedSpace_of_gcd_left (h : Nat.gcd m a = 1) :
    PathConnectedSpace (CyclicCover m a b) := by
  rw [pathConnectedSpace_iff]
  exact PaperLib.AlgebraicTopology.ThricePuncturedSphere.gcd_gcd_eq_one_of_left h

/-- If `Nat.gcd m b = 1` (`m ≠ 0`), then `CyclicCover m a b` is path-connected. -/
theorem pathConnectedSpace_of_gcd_right (h : Nat.gcd m b = 1) :
    PathConnectedSpace (CyclicCover m a b) := by
  rw [pathConnectedSpace_iff, Nat.gcd_comm a b]
  exact PaperLib.AlgebraicTopology.ThricePuncturedSphere.gcd_gcd_eq_one_of_left h

/-- If `Nat.gcd m (a + b) = 1` (`m ≠ 0`), then `CyclicCover m a b` is path-connected. -/
theorem pathConnectedSpace_of_gcd_add (h : Nat.gcd m (a + b) = 1) :
    PathConnectedSpace (CyclicCover m a b) := by
  rw [pathConnectedSpace_iff]; refine Nat.eq_one_of_dvd_one ?_; rw [← h]
  have hd : Nat.gcd m (Nat.gcd a b) ∣ Nat.gcd a b := Nat.gcd_dvd_right m (Nat.gcd a b)
  exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    (Nat.dvd_add (hd.trans (Nat.gcd_dvd_left a b)) (hd.trans (Nat.gcd_dvd_right a b)))

/-- Whenever `Nat.gcd m (Nat.gcd a b) = 1` (`m ≠ 0`), the covering projection
`Function.Pullback.fst : CyclicCover m a b → ThricePuncturedSphere` is a regular cover. -/
theorem isRegular_fst_of_gcd (h : Nat.gcd m (Nat.gcd a b) = 1) :
    TauCeti.Deck.IsRegular
      (Pullback.fst : CyclicCover m a b → TauCeti.ThricePuncturedSphere) := by
  have : PathConnectedSpace (CyclicCover m a b) := pathConnectedSpace_iff.mpr h
  let e₀ : Pullback.fst ⁻¹' {basePt} :=
    (fiberEquiv (m := m) (a := a) (b := b)).symm 0
  rw [TauCeti.Deck.isRegular_iff_fiber_isPretransitive isCoveringMap_fst e₀]
  refine ⟨fun x y ↦ ?_⟩
  let i := fiberEquiv x
  let j := fiberEquiv y
  refine ⟨rotate (m := m) (a := a) (b := b) ^ ((j - i : Fin m) : ℕ), ?_⟩
  apply (fiberEquiv (m := m) (a := a) (b := b)).injective
  have hx : x = fiberPoint (m := m) (a := a) (b := b) i.1 := by
    simpa only [fiberEquiv_symm_apply] using (fiberEquiv.symm_apply_apply x).symm
  have hpow : ∀ n : ℕ, rotate (m := m) (a := a) (b := b) ^ n •
      fiberPoint (m := m) (a := a) (b := b) i.1 =
      fiberPoint (m := m) (a := a) (b := b) (i.1 + n) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, ih, rotate_smul_fiberPoint, add_assoc]
  rw [hx, hpow, fiberEquiv_fiberPoint]
  exact Fin.ext (by simpa only [Fin.val_add] using congrArg Fin.val (add_sub_cancel i j))

end General

section TopologicalFamiliesAndExamples

/-- For every `m ≠ 0`, the diagonal superelliptic cyclic cover `CyclicCover m 1 1`
(`y ^ m = t * (t - 1)`) is path-connected. -/
scoped instance instPathConnectedSpaceOneOne {m : ℕ} [NeZero m] :
    PathConnectedSpace (CyclicCover m 1 1) :=
  pathConnectedSpace_of_gcd_left (Nat.gcd_one_right m)

/-- For every `m ≠ 0`, the diagonal superelliptic cyclic cover `CyclicCover m 1 1` is a regular
covering of `ThricePuncturedSphere`. -/
theorem isRegular_fst_one_one {m : ℕ} [NeZero m] :
    TauCeti.Deck.IsRegular
      (Pullback.fst : CyclicCover m 1 1 → TauCeti.ThricePuncturedSphere) :=
  isRegular_fst_of_gcd (by simp)

/-- For `a ≤ m` with `Nat.gcd m a = 1`, `CyclicCover m a (m - a)` is path-connected. -/
theorem pathConnectedSpace_sub {m a : ℕ} (ha : a ≤ m) (hcop : Nat.gcd m a = 1) :
    PathConnectedSpace (CyclicCover m a (m - a)) := by
  have : NeZero m :=
    PaperLib.AlgebraicTopology.ThricePuncturedSphere.neZero_of_le_of_gcd_eq_one ha hcop
  exact pathConnectedSpace_of_gcd_left hcop

/-- For `a ≤ m` with `Nat.gcd m a = 1`, `CyclicCover m a (m - a)` is a regular covering of
`ThricePuncturedSphere`. -/
theorem isRegular_fst_sub {m a : ℕ} (ha : a ≤ m) (hcop : Nat.gcd m a = 1) :
    TauCeti.Deck.IsRegular
      (Pullback.fst : CyclicCover m a (m - a) → TauCeti.ThricePuncturedSphere) := by
  have : NeZero m :=
    PaperLib.AlgebraicTopology.ThricePuncturedSphere.neZero_of_le_of_gcd_eq_one ha hcop
  exact isRegular_fst_of_gcd (pathConnectedSpace_iff.mp (pathConnectedSpace_sub ha hcop))

/-- For a prime `p` and `a < p`, `b < p` with `a + b = p + 1`, `CyclicCover p a b` is
path-connected. -/
theorem pathConnectedSpace_of_prime {p a b : ℕ} (hp : p.Prime) (hap : a < p) (hbp : b < p)
    (hab : a + b = p + 1) :
    PathConnectedSpace (CyclicCover p a b) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  exact pathConnectedSpace_iff_isConnected.mpr
    (isConnected_cyclicCoverTriple_of_prime hp hap hbp hab)

/-- For a prime `p` and `a < p`, `b < p` with `a + b = p + 1`, `CyclicCover p a b` is a regular
covering of `ThricePuncturedSphere`. -/
theorem isRegular_fst_of_prime {p a b : ℕ} (hp : p.Prime) (hap : a < p) (hbp : b < p)
    (hab : a + b = p + 1) :
    TauCeti.Deck.IsRegular
      (Pullback.fst : CyclicCover p a b → TauCeti.ThricePuncturedSphere) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  exact isRegular_fst_of_gcd (pathConnectedSpace_iff.mp
    (pathConnectedSpace_of_prime hp hap hbp hab))

/-- The degree-`4` cyclic cover `CyclicCover 4 2 2` (`y ^ 4 = t ^ 2 * (t - 1) ^ 2`) is not
path-connected. -/
theorem not_pathConnectedSpace_four_two_two : ¬ PathConnectedSpace (CyclicCover 4 2 2) := by
  rw [pathConnectedSpace_iff]; decide

/-- The degree-`4` cyclic cover `CyclicCover 4 2 2` (`y ^ 4 = t ^ 2 * (t - 1) ^ 2`) is
disconnected. -/
theorem not_connectedSpace_four_two_two : ¬ ConnectedSpace (CyclicCover 4 2 2) := by
  rw [connectedSpace_iff]; decide

/-- The disconnected cyclic cover `CyclicCover 4 2 2` has exactly `2` connected components. -/
theorem card_connectedComponents_four_two_two :
    Nat.card (ConnectedComponents (CyclicCover 4 2 2)) = 2 := by
  rw [card_connectedComponents]; decide

end TopologicalFamiliesAndExamples

end PaperLib.AlgebraicTopology.ThricePuncturedSphere.CyclicCover
