module

public import PaperLib.GroupTheory.Torsion.PrimaryDecomposition

/-!
# Pairwise-Coprime Periodic Families and Indexed Product Subgroup Splitting

This module extends `PaperLib.GroupTheory.Torsion.PrimaryDecomposition` with finite-cardinality
bridges for binary and indexed coprime periodic families, the noncommutative group-theoretic
predicate `ArePairwiseCoprimeMulTorsion` (and its additive counterpart
`ArePairwiseCoprimeAddTorsion`, bridged to `IsPairwiseCoprimeAddTorsion` on `AddCommMonoid`s),
Goursat subgroup splitting, normality transfer, and subgroup-count factorization on finite indexed
direct products `∀ i, G i`.

## Main declarations

- `areCoprimeMulTorsion_of_natCoprime_card`, `AreCoprimeMulTorsion.natCard_subgroup_prod_eq`:
  finite-cardinality criterion for `AreCoprimeMulTorsion` and subgroup-cardinality factorization
  for binary coprime periodic products.
- `ArePairwiseCoprimeMulTorsion`, `ArePairwiseCoprimeAddTorsion`,
  `arePairwiseCoprimeMulTorsion_iff`, `arePairwiseCoprimeMulTorsion_of_pairwise_natCoprime_card`,
  `ArePairwiseCoprimeMulTorsion.areCoprimeMulTorsion`,
  `arePairwiseCoprimeAddTorsion_iff_isPairwiseCoprimeAddTorsion`: pairwise-coprime periodic monoid
  families (without commutativity), their finite-cardinality criterion, binary restriction, and
  equivalence with `IsPairwiseCoprimeAddTorsion` on additive commutative monoids.
- `ArePairwiseCoprimeMulTorsion.eq_pi_map`, `ArePairwiseCoprimeMulTorsion.piSubgroupOrderIso`,
  `Subgroup.pi_normal_iff`, `ArePairwiseCoprimeMulTorsion.normal_iff`,
  `ArePairwiseCoprimeMulTorsion.natCard_subgroup_pi_eq`,
  `ArePairwiseCoprimeMulTorsion.natCard_subgroup_pi_eq_prod`: finite-index product subgroup
  splitting, lattice order isomorphism, normality criteria, and subgroup-count factorization.
- `exists_nontrivial_arePairwiseCoprimeMulTorsion`, `not_arePairwiseCoprimeMulTorsion_const`:
  `[Nontrivial]` non-vacuity and non-tautology witnesses.
-/

@[expose] public section

section BinaryFiniteCoprimeBridge

/-- Finite groups $H$ and $K$ of coprime cardinalities satisfy `AreCoprimeMulTorsion H K`. -/
@[to_additive
  /-- Finite additive groups $H$ and $K$ of coprime cardinalities satisfy
  `AreCoprimeAddTorsion H K`. -/]
theorem areCoprimeMulTorsion_of_natCoprime_card {H K : Type*} [Group H] [Group K] [Finite H]
    [Finite K] (hcop : Nat.Coprime (Nat.card H) (Nat.card K)) : AreCoprimeMulTorsion H K :=
  ⟨isMulTorsion_of_finite, isMulTorsion_of_finite, fun h k ↦
    (hcop.coprime_dvd_left (orderOf_dvd_natCard h)).coprime_dvd_right (orderOf_dvd_natCard k)⟩

/-- Under `AreCoprimeMulTorsion H K`, the subgroup cardinality of $H \times K$ factors as
$\lvert \mathrm{Subgroup}(H \times K) \rvert = \lvert \mathrm{Subgroup}(H) \rvert \cdot
\lvert \mathrm{Subgroup}(K) \rvert$. -/
@[to_additive AreCoprimeAddTorsion.natCard_addSubgroup_prod_eq
  /-- Under `AreCoprimeAddTorsion H K`, the additive subgroup cardinality of $H \times K$ factors
  as $\lvert \mathrm{AddSubgroup}(H \times K) \rvert = \lvert \mathrm{AddSubgroup}(H) \rvert \cdot
  \lvert \mathrm{AddSubgroup}(K) \rvert$. -/]
theorem AreCoprimeMulTorsion.natCard_subgroup_prod_eq {H K : Type*} [Group H] [Group K]
    (hHK : AreCoprimeMulTorsion H K) :
    Nat.card (Subgroup (H × K)) = Nat.card (Subgroup H) * Nat.card (Subgroup K) := by
  rw [← Nat.card_prod]
  exact Nat.card_congr hHK.subgroupOrderIso.toEquiv

end BinaryFiniteCoprimeBridge

section PairwiseCoprimePredicate

/-- Indexed family $(G_i)_i$ of periodic monoids with pairwise coprime element orders. -/
@[to_additive
  /-- Indexed family $(G_i)_i$ of periodic additive monoids with pairwise coprime additive element
  orders. -/]
def ArePairwiseCoprimeMulTorsion {ι : Type*} (G : ι → Type*) [∀ i, Monoid (G i)] : Prop :=
  (∀ i, IsMulTorsion (G i)) ∧
    Pairwise fun i j ↦ ∀ (x : G i) (y : G j), Nat.Coprime (orderOf x) (orderOf y)

/-- Definitional characterization of `ArePairwiseCoprimeMulTorsion`. -/
@[to_additive (attr := simp, grind =)
  /-- Definitional characterization of `ArePairwiseCoprimeAddTorsion`. -/]
theorem arePairwiseCoprimeMulTorsion_iff {ι : Type*} {G : ι → Type*} [∀ i, Monoid (G i)] :
    ArePairwiseCoprimeMulTorsion G ↔
      (∀ i, IsMulTorsion (G i)) ∧
        Pairwise fun i j ↦ ∀ (x : G i) (y : G j), Nat.Coprime (orderOf x) (orderOf y) :=
  Iff.rfl

/-- Finite groups $(G_i)_i$ of pairwise coprime cardinalities satisfy
`ArePairwiseCoprimeMulTorsion`. -/
@[to_additive
  /-- Finite additive groups $(G_i)_i$ of pairwise coprime cardinalities satisfy
  `ArePairwiseCoprimeAddTorsion`. -/]
theorem arePairwiseCoprimeMulTorsion_of_pairwise_natCoprime_card {ι : Type*} {G : ι → Type*}
    [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (G i)) (Nat.card (G j))) :
    ArePairwiseCoprimeMulTorsion G :=
  ⟨fun _ ↦ isMulTorsion_of_finite, fun _ _ hij ↦
    (areCoprimeMulTorsion_of_natCoprime_card (hcop hij)).2.2⟩

/-- Distinct indices of a pairwise-coprime periodic family are binary coprime periodic. -/
@[to_additive
  /-- Distinct indices of an additive pairwise-coprime periodic family are binary coprime
  periodic. -/]
theorem ArePairwiseCoprimeMulTorsion.areCoprimeMulTorsion {ι : Type*} {G : ι → Type*}
    [∀ i, Monoid (G i)] (hG : ArePairwiseCoprimeMulTorsion G) {i j : ι} (hij : i ≠ j) :
    AreCoprimeMulTorsion (G i) (G j) :=
  ⟨hG.1 i, hG.1 j, hG.2 hij⟩

/-- On additive commutative monoids, `ArePairwiseCoprimeAddTorsion` coincides with
`IsPairwiseCoprimeAddTorsion`. -/
theorem arePairwiseCoprimeAddTorsion_iff_isPairwiseCoprimeAddTorsion {ι : Type*} {A : ι → Type*}
    [∀ i, AddCommMonoid (A i)] :
    ArePairwiseCoprimeAddTorsion A ↔ IsPairwiseCoprimeAddTorsion A :=
  Iff.rfl

end PairwiseCoprimePredicate

section PiCoprimeSubgroupSplitting

private lemma ArePairwiseCoprimeMulTorsion.mulSingle_mem {ι : Type*} {G : ι → Type*}
    [Finite ι] [DecidableEq ι] [∀ i, Group (G i)] (hG : ArePairwiseCoprimeMulTorsion G)
    {L : Subgroup (∀ i, G i)} {x : ∀ i, G i} (hx : x ∈ L) (i : ι) :
    Pi.mulSingle i (x i) ∈ L := by
  let _ := Fintype.ofFinite ι
  let M : ℕ := ∏ j ∈ Finset.univ.erase i, orderOf (x j)
  have hpow : x ^ M = Pi.mulSingle i (x i ^ M) := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · rw [Pi.pow_apply, Pi.mulSingle_eq_of_ne hji]
      exact orderOf_dvd_iff_pow_eq_one.mp
        (Finset.dvd_prod_of_mem (fun k ↦ orderOf (x k))
          (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩))
  have hM_mem : Pi.mulSingle i (x i) ^ M ∈ L := by
    rw [← Pi.mulSingle_pow, ← hpow]
    exact L.pow_mem hx M
  have hord_mem : Pi.mulSingle i (x i) ^ orderOf (x i) ∈ L := by
    rw [← Pi.mulSingle_pow, pow_orderOf_eq_one, Pi.mulSingle_one]
    exact L.one_mem
  have hcop : Nat.Coprime M (orderOf (x i)) :=
    Nat.Coprime.prod_left fun j hj ↦ hG.2 (Finset.mem_erase.mp hj).1 (x j) (x i)
  exact Subgroup.mem_of_pow_mem_of_coprime hM_mem hord_mem hcop

attribute [to_additive] ArePairwiseCoprimeMulTorsion.mulSingle_mem

/-- Under `ArePairwiseCoprimeMulTorsion G` over a finite index type `ι`, every subgroup
$L \le \prod_i G_i$ splits as the product of its coordinate projections. -/
@[to_additive
  /-- Under `ArePairwiseCoprimeAddTorsion G` over a finite index type `ι`, every additive subgroup
  $L \le \prod_i G_i$ splits as the product of its coordinate projections. -/]
theorem ArePairwiseCoprimeMulTorsion.eq_pi_map {ι : Type*} {G : ι → Type*} [Finite ι]
    [∀ i, Group (G i)] (hG : ArePairwiseCoprimeMulTorsion G) (L : Subgroup (∀ i, G i)) :
    L = Subgroup.pi Set.univ fun i ↦ L.map (Pi.evalMonoidHom G i) := by
  classical
  refine le_antisymm (fun x hx i _ ↦ ⟨x, hx, rfl⟩) fun x hx ↦ ?_
  refine Subgroup.pi_mem_of_mulSingle_mem x fun i ↦ ?_
  obtain ⟨y, hyL, hyi⟩ := hx i trivial
  rw [← hyi]
  exact hG.mulSingle_mem hyL i

/-- Subgroup lattice order isomorphism on $\prod_{i \in \iota} G_i$ for a finite
`ArePairwiseCoprimeMulTorsion` family. -/
@[to_additive
  /-- Additive subgroup lattice order isomorphism on $\prod_{i \in \iota} G_i$ for a finite
  `ArePairwiseCoprimeAddTorsion` family. -/]
def ArePairwiseCoprimeMulTorsion.piSubgroupOrderIso {ι : Type*} {G : ι → Type*} [Finite ι]
    [∀ i, Group (G i)] (hG : ArePairwiseCoprimeMulTorsion G) :
    Subgroup (∀ i, G i) ≃o ∀ i, Subgroup (G i) where
  toFun L i := L.map (Pi.evalMonoidHom G i)
  invFun H := Subgroup.pi Set.univ H
  left_inv L := (hG.eq_pi_map L).symm
  right_inv H := by
    classical
    funext i
    ext x
    simp only [Subgroup.mem_map, Pi.evalMonoidHom_apply, Subgroup.mem_pi, Set.mem_univ,
      forall_const]
    refine ⟨fun ⟨y, hy, hyi⟩ ↦ hyi ▸ hy i, fun hx ↦ ⟨Pi.mulSingle i x, fun j ↦ ?_, by simp⟩⟩
    by_cases hji : j = i
    · subst hji; simpa using hx
    · simp [hji]
  map_rel_iff' {L₁ L₂} := by
    refine ⟨fun hle ↦ ?_, fun hle i ↦ Subgroup.map_mono hle⟩
    rw [hG.eq_pi_map L₁, hG.eq_pi_map L₂]
    exact fun x hx i hi ↦ hle i (hx i hi)

/-- Definitional equation for `ArePairwiseCoprimeMulTorsion.piSubgroupOrderIso`. -/
@[to_additive
  /-- Definitional equation for `ArePairwiseCoprimeAddTorsion.piAddSubgroupOrderIso`. -/]
lemma ArePairwiseCoprimeMulTorsion.piSubgroupOrderIso_def {ι : Type*} {G : ι → Type*}
    [Finite ι] [∀ i, Group (G i)] (hG : ArePairwiseCoprimeMulTorsion G) :
    hG.piSubgroupOrderIso =
      ⟨⟨fun L i ↦ L.map (Pi.evalMonoidHom G i), fun H ↦ Subgroup.pi Set.univ H,
        fun L ↦ (hG.eq_pi_map L).symm, hG.piSubgroupOrderIso.right_inv⟩,
        hG.piSubgroupOrderIso.map_rel_iff'⟩ := rfl

/-- Evaluation of `ArePairwiseCoprimeMulTorsion.piSubgroupOrderIso` at coordinate `i`. -/
@[to_additive (attr := simp, grind =)
  /-- Evaluation of `ArePairwiseCoprimeAddTorsion.piAddSubgroupOrderIso` at coordinate `i`. -/]
lemma ArePairwiseCoprimeMulTorsion.piSubgroupOrderIso_apply {ι : Type*} {G : ι → Type*}
    [Finite ι] [∀ i, Group (G i)] (hG : ArePairwiseCoprimeMulTorsion G)
    (L : Subgroup (∀ i, G i)) (i : ι) :
    hG.piSubgroupOrderIso L i = L.map (Pi.evalMonoidHom G i) := rfl

/-- Inverse of `ArePairwiseCoprimeMulTorsion.piSubgroupOrderIso` forms `Subgroup.pi Set.univ H`. -/
@[to_additive
  /-- Inverse of `ArePairwiseCoprimeAddTorsion.piAddSubgroupOrderIso` forms
  `AddSubgroup.pi Set.univ H`. -/]
lemma ArePairwiseCoprimeMulTorsion.piSubgroupOrderIso_symm_apply {ι : Type*} {G : ι → Type*}
    [Finite ι] [∀ i, Group (G i)] (hG : ArePairwiseCoprimeMulTorsion G)
    (H : ∀ i, Subgroup (G i)) :
    hG.piSubgroupOrderIso.symm H = Subgroup.pi Set.univ H := rfl

/-- Membership criterion for `(ArePairwiseCoprimeMulTorsion.piSubgroupOrderIso hG).symm`. -/
@[to_additive (attr := simp, grind =)
  /-- Membership criterion for `(ArePairwiseCoprimeAddTorsion.piAddSubgroupOrderIso hG).symm`. -/]
lemma ArePairwiseCoprimeMulTorsion.mem_piSubgroupOrderIso_symm_iff {ι : Type*} {G : ι → Type*}
    [Finite ι] [∀ i, Group (G i)] (hG : ArePairwiseCoprimeMulTorsion G)
    (H : ∀ i, Subgroup (G i)) (x : ∀ i, G i) :
    x ∈ hG.piSubgroupOrderIso.symm H ↔ ∀ i, x i ∈ H i := by
  simp [piSubgroupOrderIso_symm_apply, Subgroup.mem_pi]

/-- A product subgroup `Subgroup.pi I H` is normal when every factor `H i` is normal. -/
@[to_additive /-- An additive product subgroup `AddSubgroup.pi I H` is normal when every factor
`H i` is normal. -/]
instance Subgroup.pi_normal {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (I : Set ι) (H : ∀ i, Subgroup (G i)) [hH : ∀ i, (H i).Normal] :
    (Subgroup.pi I H).Normal where
  conj_mem n hn g i hi := (hH i).conj_mem (n i) (hn i hi) (g i)

/-- A product subgroup `Subgroup.pi I H` is normal iff every factor `H i` for $i \in I$ is
normal. -/
@[to_additive
  /-- An additive product subgroup `AddSubgroup.pi I H` is normal iff every factor `H i` for
  $i \in I$ is normal. -/]
theorem Subgroup.pi_normal_iff {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    {I : Set ι} {H : ∀ i, Subgroup (G i)} :
    (Subgroup.pi I H).Normal ↔ ∀ i ∈ I, (H i).Normal := by
  classical
  refine ⟨fun hN i hi ↦ ⟨fun x hx g ↦ ?_⟩, fun hH ↦ ⟨fun n hn g i hi ↦ ?_⟩⟩
  · have hmem : Pi.mulSingle i x ∈ Subgroup.pi I H := fun j _ ↦ by
      by_cases hji : j = i
      · subst hji; simpa using hx
      · simp [hji]
    simpa using (hN.conj_mem _ hmem (Pi.mulSingle i g)) i hi
  · exact (hH i hi).conj_mem (n i) (hn i hi) (g i)

/-- A full product subgroup `Subgroup.pi Set.univ H` is normal iff every factor `H i` is
normal. -/
@[to_additive
  /-- A full additive product subgroup `AddSubgroup.pi Set.univ H` is normal iff every factor
  `H i` is normal. -/]
theorem Subgroup.pi_univ_normal_iff {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    {H : ∀ i, Subgroup (G i)} :
    (Subgroup.pi Set.univ H).Normal ↔ ∀ i, (H i).Normal := by
  simpa using Subgroup.pi_normal_iff (I := Set.univ) (H := H)

/-- Under `ArePairwiseCoprimeMulTorsion G` over a finite index type `ι`, $L \le \prod_i G_i$ is
normal iff every coordinate projection $L_i$ is normal in $G_i$. -/
@[to_additive
  /-- Under `ArePairwiseCoprimeAddTorsion G` over a finite index type `ι`, $L \le \prod_i G_i$ is
  normal iff every coordinate projection $L_i$ is normal in $G_i$. -/]
theorem ArePairwiseCoprimeMulTorsion.normal_iff {ι : Type*} {G : ι → Type*} [Finite ι]
    [∀ i, Group (G i)] (hG : ArePairwiseCoprimeMulTorsion G) {L : Subgroup (∀ i, G i)} :
    L.Normal ↔ ∀ i, (L.map (Pi.evalMonoidHom G i)).Normal := by
  conv_lhs => rw [hG.eq_pi_map L]
  exact Subgroup.pi_univ_normal_iff

/-- Under `ArePairwiseCoprimeMulTorsion G` over a finite index type `ι`, the subgroup count of
$\prod_i G_i$ factors as $\prod_i \lvert \mathrm{Subgroup}(G_i) \rvert$. -/
@[to_additive
  /-- Under `ArePairwiseCoprimeAddTorsion G` over a finite index type `ι`, the additive subgroup
  count of $\prod_i G_i$ factors as $\prod_i \lvert \mathrm{AddSubgroup}(G_i) \rvert$. -/]
theorem ArePairwiseCoprimeMulTorsion.natCard_subgroup_pi_eq {ι : Type*} {G : ι → Type*}
    [Finite ι] [∀ i, Group (G i)] (hG : ArePairwiseCoprimeMulTorsion G) :
    Nat.card (Subgroup (∀ i, G i)) = ∏ᶠ i, Nat.card (Subgroup (G i)) := by
  classical
  let _ := Fintype.ofFinite ι
  rw [Nat.card_congr hG.piSubgroupOrderIso.toEquiv, Nat.card_pi, finprod_eq_prod_of_fintype]

/-- `Fintype` product variant of `ArePairwiseCoprimeMulTorsion.natCard_subgroup_pi_eq`. -/
@[to_additive ArePairwiseCoprimeAddTorsion.natCard_addSubgroup_pi_eq_prod
  /-- `Fintype` product variant of `ArePairwiseCoprimeAddTorsion.natCard_addSubgroup_pi_eq`. -/]
theorem ArePairwiseCoprimeMulTorsion.natCard_subgroup_pi_eq_prod {ι : Type*} {G : ι → Type*}
    [Fintype ι] [∀ i, Group (G i)] (hG : ArePairwiseCoprimeMulTorsion G) :
    Nat.card (Subgroup (∀ i, G i)) = ∏ i, Nat.card (Subgroup (G i)) := by
  rw [hG.natCard_subgroup_pi_eq, finprod_eq_prod_of_fintype]

end PiCoprimeSubgroupSplitting

section PiCoprimeWitnesses

/-- Non-vacuity witness: a finite nontrivial family of nontrivial groups satisfying
`ArePairwiseCoprimeMulTorsion`. -/
theorem exists_nontrivial_arePairwiseCoprimeMulTorsion :
    ∃ (ι : Type) (_ : Finite ι) (_ : Nontrivial ι) (G : ι → Type) (_ : ∀ i, Group (G i))
      (_ : ∀ i, Nontrivial (G i)), ArePairwiseCoprimeMulTorsion G := by
  let G : Fin 2 → Type := fun i ↦ Multiplicative (ZMod (if i = 0 then 2 else 3))
  have hnt : ∀ i, Nontrivial (G i) := fun i ↦ by
    fin_cases i
    · exact ⟨.ofAdd 0, .ofAdd 1, by decide⟩
    · exact ⟨.ofAdd 0, .ofAdd 1, by decide⟩
  refine ⟨Fin 2, inferInstance, inferInstance, G, fun _ ↦ inferInstance, hnt,
    arePairwiseCoprimeMulTorsion_of_pairwise_natCoprime_card fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · simpa [G] using (by decide : Nat.Coprime 2 3)
  · simpa [G] using (by decide : Nat.Coprime 3 2)
  · exact (hij rfl).elim

/-- Non-tautology witness: constant two-factor family of a nontrivial monoid fails
`ArePairwiseCoprimeMulTorsion`. -/
@[to_additive
  /-- Non-tautology witness: constant two-summand family of a nontrivial additive monoid fails
  `ArePairwiseCoprimeAddTorsion`. -/]
theorem not_arePairwiseCoprimeMulTorsion_const (G : Type*) [Monoid G] [Nontrivial G] :
    ¬ ArePairwiseCoprimeMulTorsion (fun _ : Fin 2 ↦ G) := by
  rintro ⟨-, hpair⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (orderOf_eq_one_iff.mp
    ((Nat.coprime_self _).mp (hpair (by decide : (0 : Fin 2) ≠ 1) g g)))

end PiCoprimeWitnesses
