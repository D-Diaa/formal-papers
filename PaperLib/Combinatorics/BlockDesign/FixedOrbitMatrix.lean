module

public import PaperLib.Combinatorics.BlockDesign.OrbitMatrix

/-!
# Fixed-Point Orbit Submatrices, $2$-Adic Orbit Codes, and Stabilizer-Orbit Designs

Faithfulness of design automorphism embeddings into point permutations, `TauCeti.permutationAut`,
and `TauCeti.monomialAut` on simple block designs (`Function.Injective blocks`), $2$-adic binary
row dot-product formulas for orbit matrices with unequal block-orbit lengths `2 ^ o * b' s` and
uniform point-orbit length `2 ^ u * w'`, fixed-point and non-fixed-point orbit submatrices
(`fixedOrbitSubmatrix` and `nonFixedOrbitSubmatrix`) on `Sum`-indexed orbit decompositions with
union-of-orbits modular congruences, split double-counting, and unified Euclidean
self-orthogonality/dimension/self-duality criteria over arbitrary characteristic-`p` fields, and
transitive group action `1`-designs formed from pairwise disjoint unions of point-stabilizer orbits.

## Main declarations

- `BlockIncidence.autToPointPerm_injective_of_injective`,
  `BlockIncidence.autToCodePermAut_injective_of_injective`,
  `BlockIncidence.autToCodeMonomialAut_injective_of_injective`: faithfulness of design automorphism
  embeddings on simple block designs.
- `BlockIncidence.IsOrbitMatrix.card_points_eq_card_mul_of_uniform`,
  `BlockIncidence.IsOrbitMatrix.row_dotProduct_zmod2_of_lt`,
  `BlockIncidence.IsOrbitMatrix.row_dotProduct_zmod2_of_eq_zero`,
  `BlockIncidence.IsOrbitMatrix.row_dotProduct_zmod2_of_eq_pos`: uniform point counts and $2$-adic
  binary row dot products and self-orthogonal/self-dual orbit codes for unequal block-orbit lengths.
- `BlockIncidence.fixedOrbitSubmatrix`, `BlockIncidence.nonFixedOrbitSubmatrix`,
  `BlockIncidence.IsOrbitMatrix.sum_fixedOrbitSubmatrix_row_modeq`,
  `BlockIncidence.IsOrbitMatrix.fixedOrbitSubmatrix_row_dotProduct_modeq`,
  `BlockIncidence.IsOrbitMatrix.sum_card_inter_nonFixed_blockOrbit_eq`,
  `BlockIncidence.IsOrbitMatrix.isSelfDual_extendIdLeft_fixedOrbitSubmatrix`,
  `BlockIncidence.IsOrbitMatrix.isSelfDual_extendIdLeft_nonFixedOrbitSubmatrix`: fixed/non-fixed
  orbit submatrices, union-of-orbits congruences, split double-counting, and characteristic-`p`
  self-orthogonal, rank, and self-dual code criteria.
- `BlockIncidence.card_orbitBlocks_mul_stabilizer_eq`,
  `BlockIncidence.card_biUnion_stabilizerOrbit_eq_sum_comm`,
  `BlockIncidence.isOneDesign_orbitBlocks_biUnion_stabilizerOrbit`: transitive group action
  `1`-designs from pairwise disjoint unions of point-stabilizer orbits.
-/

@[expose] public section

open scoped Matrix Pointwise

namespace BlockIncidence

section AutomorphismFaithfulness

private lemma pointEquiv_eq_of_funCongrLeft_eq {P R : Type*} [Semiring R] [Nontrivial R]
    {σ τ : Equiv.Perm P}
    (h : LinearEquiv.funCongrLeft R R σ.symm = LinearEquiv.funCongrLeft R R τ.symm) : σ = τ := by
  classical
  have hsymm : σ.symm = τ.symm := Equiv.ext fun y ↦ by
    have hev := congrFun (DFunLike.congr_fun h (fun x : P ↦ if x = σ.symm y then (1 : R) else 0)) y
    change (if σ.symm y = σ.symm y then (1 : R) else 0) =
      (if τ.symm y = σ.symm y then (1 : R) else 0) at hev
    simp only [↓reduceIte] at hev
    split_ifs at hev with heq
    · exact heq.symm
    · exact (one_ne_zero hev).elim
  exact Equiv.symm_bijective.injective hsymm

/-- On a simple block design (`Function.Injective blocks`), the point-permutation homomorphism
`autToPointPerm blocks : Aut blocks →* Equiv.Perm P` is injective. -/
theorem autToPointPerm_injective_of_injective {P B : Type*} {blocks : B → Finset P}
    (hinj : Function.Injective blocks) : Function.Injective (autToPointPerm blocks) := by
  intro g h hpt
  rw [autToPointPerm_apply, autToPointPerm_apply] at hpt
  have hblk : Aut.blockEquiv g = Aut.blockEquiv h := Equiv.ext fun b ↦ hinj <| Finset.ext fun y ↦ by
    rw [← Aut.mem_blocks_symm_iff g y b, hpt, Aut.mem_blocks_symm_iff h y b]
  have hline : g.lineEquiv = h.lineEquiv := Equiv.ext fun l ↦ by
    have hb := Equiv.congr_fun hblk l.index
    rw [Aut.blockEquiv_def, Iso.blockEquiv_def, Aut.blockEquiv_def, Iso.blockEquiv_def] at hb
    cases l; exact (Line.equiv blocks).injective hb
  rcases g with ⟨⟨gp, gl, gm⟩⟩; rcases h with ⟨⟨hp, hl, hm⟩⟩
  simp only at hpt hline; subst hpt; subst hline; rfl

/-- Over any nontrivial semiring `R`, `autToCodePermAut R blocks` is injective whenever
`Function.Injective blocks`. -/
theorem autToCodePermAut_injective_of_injective (R : Type*) [Semiring R] [Nontrivial R]
    {P B : Type*} {blocks : B → Finset P} (hinj : Function.Injective blocks) :
    Function.Injective (autToCodePermAut R blocks) := fun g h heq ↦
  autToPointPerm_injective_of_injective hinj <| pointEquiv_eq_of_funCongrLeft_eq <| by
    simpa only [autToPointPerm_apply, coe_autToCodePermAut_apply] using congrArg Subtype.val heq

/-- Over any nontrivial commutative semiring `R`, `autToCodeMonomialAut R blocks` is injective
whenever `Function.Injective blocks`. -/
theorem autToCodeMonomialAut_injective_of_injective (R : Type*) [CommSemiring R] [Nontrivial R]
    {P B : Type*} {blocks : B → Finset P} (hinj : Function.Injective blocks) :
    Function.Injective (autToCodeMonomialAut R blocks) := fun g h heq ↦
  autToPointPerm_injective_of_injective hinj <| pointEquiv_eq_of_funCongrLeft_eq <| by
    simpa only [autToPointPerm_apply, coe_autToCodeMonomialAut_apply] using congrArg Subtype.val heq

end AutomorphismFaithfulness

namespace IsOrbitMatrix

section TwoAdicOrbitDotProducts

variable {P B S J : Type*} [Fintype P] [Fintype B] [Fintype S] [Fintype J]
  [DecidableEq P] [DecidableEq B]
  {blocks : B → Finset P} {P_orb : J → Finset P} {B_orb : S → Finset B} {O : Matrix S J ℕ}

private lemma card_eq_sum_card_inter_pointOrbits (hO : IsOrbitMatrix blocks P_orb B_orb O)
    (A : Finset P) : A.card = ∑ j : J, (A ∩ P_orb j).card := by
  have ⟨_, hP_disj, hP_cov, _, _, _, _, _⟩ := (isOrbitMatrix_iff _ _ _ _).mp hO
  have hA : A = Finset.univ.biUnion (fun j : J ↦ A ∩ P_orb j) := by
    rw [← Finset.inter_biUnion, hP_cov, Finset.inter_univ]
  conv_lhs => rw [hA]
  exact Finset.card_biUnion fun j₁ _ j₂ _ hne ↦
    (hP_disj (Set.mem_univ j₁) (Set.mem_univ j₂) hne).mono
      Finset.inter_subset_right Finset.inter_subset_right

private lemma sum_card_inter_blockOrbit_cast_of_ne (hO : IsOrbitMatrix blocks P_orb B_orb O)
    {p a d : ℕ} (hmod : HasBlockInterMod blocks p a d) (R : Type*) [CommRing R] [CharP R p]
    {s t : S} (hst : s ≠ t) {i : B} (hi : i ∈ B_orb s) :
    ((∑ i' ∈ B_orb t, (blocks i ∩ blocks i').card : ℕ) : R) = ((B_orb t).card : R) * (d : R) := by
  have ⟨_, _, _, _, hB_disj, _, _, _⟩ := (isOrbitMatrix_iff _ _ _ _).mp hO
  have ⟨_, hmod_ne⟩ := (hasBlockInterMod_iff _ _ _ _).mp hmod
  have hdisj := hB_disj (Set.mem_univ s) (Set.mem_univ t) hst
  rw [Nat.cast_sum,
    Finset.sum_congr rfl (g := fun _ ↦ (d : R)) fun i' hi' ↦ CharP.natCast_eq_natCast' R p
      (hmod_ne fun h : i = i' ↦ Finset.disjoint_left.mp hdisj hi (h.symm ▸ hi')),
    Finset.sum_const, nsmul_eq_mul]

private lemma sum_card_inter_blockOrbit_cast_self (hO : IsOrbitMatrix blocks P_orb B_orb O)
    {p a d : ℕ} (hmod : HasBlockInterMod blocks p a d) (R : Type*) [CommRing R] [CharP R p]
    {s : S} {i : B} (hi : i ∈ B_orb s) :
    ((∑ i' ∈ B_orb s, (blocks i ∩ blocks i').card : ℕ) : R) =
      (a : R) - (d : R) + ((B_orb s).card : R) * (d : R) := by
  have ⟨hmod_self, hmod_ne⟩ := (hasBlockInterMod_iff _ _ _ _).mp hmod
  rw [← Finset.add_sum_erase _ _ hi, Nat.cast_add, Nat.cast_sum, Finset.inter_self,
    CharP.natCast_eq_natCast' R p (hmod_self i),
    Finset.sum_congr rfl (g := fun _ ↦ (d : R)) fun i' hi' ↦
      CharP.natCast_eq_natCast' R p (hmod_ne (Finset.ne_of_mem_erase hi').symm),
    Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hi,
    Nat.cast_sub (hO.card_blockOrbit_pos s), Nat.cast_one]
  ring

/-- When all point orbits have uniform cardinality `w`, `Fintype.card P = Fintype.card J * w`. -/
theorem card_points_eq_card_mul_of_uniform (hO : IsOrbitMatrix blocks P_orb B_orb O) {w : ℕ}
    (hP : ∀ j : J, (P_orb j).card = w) : Fintype.card P = Fintype.card J * w := by
  have ⟨_, hP_disj, hP_cov, _, _, _, _, _⟩ := (isOrbitMatrix_iff _ _ _ _).mp hO
  calc Fintype.card P = (Finset.univ.biUnion P_orb).card := by rw [hP_cov]; rfl
    _ = ∑ j : J, (P_orb j).card :=
        Finset.card_biUnion fun j₁ _ j₂ _ hne ↦ hP_disj (Set.mem_univ j₁) (Set.mem_univ j₂) hne
    _ = Fintype.card J * w := by
        rw [Finset.sum_congr rfl fun j _ ↦ hP j, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- When all point orbits have uniform positive cardinality `w`,
`Fintype.card P / w = Fintype.card J`. -/
theorem card_points_div_eq_card_of_uniform (hO : IsOrbitMatrix blocks P_orb B_orb O) {w : ℕ}
    (hw_pos : 0 < w) (hP : ∀ j : J, (P_orb j).card = w) : Fintype.card P / w = Fintype.card J := by
  rw [hO.card_points_eq_card_mul_of_uniform hP, Nat.mul_div_cancel _ hw_pos]

private lemma natCast_zmod2_eq_one_of_odd {n : ℕ} (hn : Odd n) : (n : ZMod 2) = 1 :=
  CharP.natCast_eq_natCast' (ZMod 2) 2 (by rw [Nat.ModEq, Nat.odd_iff.mp hn, Nat.one_mod])

/-- $2$-adic binary orthogonality for strictly smaller block-orbit $2$-valuation: if every point
orbit has size `2 ^ u * w'`, every block orbit `B_orb s` has size `2 ^ o * b' s` with `Odd (b' s)`,
and `o < u`, then every pair of rows of `O` reduced modulo `2` has dot product `0` (without any
modular block-intersection hypothesis). -/
theorem row_dotProduct_zmod2_of_lt (hO : IsOrbitMatrix blocks P_orb B_orb O) {u o w' : ℕ}
    {b' : S → ℕ} (hP : ∀ j : J, (P_orb j).card = 2 ^ u * w')
    (hB : ∀ s : S, (B_orb s).card = 2 ^ o * b' s) (hb' : ∀ s : S, Odd (b' s))
    (hou : o < u) (s t : S) :
    O.map (Nat.cast : ℕ → ZMod 2) s ⬝ᵥ O.map (Nat.cast : ℕ → ZMod 2) t = 0 := by
  have ⟨_, _, _, hB_ne, _, _, _, _⟩ := (isOrbitMatrix_iff _ _ _ _).mp hO
  obtain ⟨i, hi⟩ := hB_ne s
  have hmul := hO.sum_orbitEntry_mul_mul_card_blockOrbit hP s t hi
  rw [hB t] at hmul
  have hpow : 2 ^ u = 2 ^ o * 2 ^ (u - o) := by
    rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hou)]
  have hcancel : (∑ j : J, O s j * O t j) * b' t =
      (∑ i' ∈ B_orb t, (blocks i ∩ blocks i').card) * (2 ^ (u - o) * w') := by
    refine Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) o) ?_
    calc 2 ^ o * ((∑ j : J, O s j * O t j) * b' t)
        = (∑ j : J, O s j * O t j) * (2 ^ o * b' t) := by ring
      _ = (∑ i' ∈ B_orb t, (blocks i ∩ blocks i').card) * (2 ^ o * 2 ^ (u - o) * w') := by
          rw [hmul, hpow]
      _ = 2 ^ o * ((∑ i' ∈ B_orb t, (blocks i ∩ blocks i').card) * (2 ^ (u - o) * w')) := by ring
  have hzero : ((2 ^ (u - o) : ℕ) : ZMod 2) = 0 :=
    (CharP.cast_eq_zero_iff (ZMod 2) 2 _).mpr (dvd_pow_self 2 (Nat.sub_ne_zero_of_lt hou))
  have hdot : O.map (Nat.cast : ℕ → ZMod 2) s ⬝ᵥ O.map (Nat.cast : ℕ → ZMod 2) t =
      ((∑ j : J, O s j * O t j : ℕ) : ZMod 2) := by simp [dotProduct]
  rw [hdot]
  simpa [Nat.cast_mul, natCast_zmod2_eq_one_of_odd (hb' t), hzero] using
    congrArg (Nat.cast : ℕ → ZMod 2) hcancel

private lemma row_dotProduct_zmod2_eq_sum_card_inter_of_eq_two_pow
    (hO : IsOrbitMatrix blocks P_orb B_orb O) {u w' : ℕ} {b' : S → ℕ}
    (hP : ∀ j : J, (P_orb j).card = 2 ^ u * w') (hw' : Odd w')
    (hB : ∀ s : S, (B_orb s).card = 2 ^ u * b' s) (hb' : ∀ s : S, Odd (b' s))
    (s t : S) {i : B} (hi : i ∈ B_orb s) :
    O.map (Nat.cast : ℕ → ZMod 2) s ⬝ᵥ O.map (Nat.cast : ℕ → ZMod 2) t =
      ((∑ i' ∈ B_orb t, (blocks i ∩ blocks i').card : ℕ) : ZMod 2) := by
  have hmul := hO.sum_orbitEntry_mul_mul_card_blockOrbit hP s t hi
  rw [hB t] at hmul
  have hcancel : (∑ j : J, O s j * O t j) * b' t =
      (∑ i' ∈ B_orb t, (blocks i ∩ blocks i').card) * w' := by
    refine Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) u) ?_
    calc 2 ^ u * ((∑ j : J, O s j * O t j) * b' t)
        = (∑ j : J, O s j * O t j) * (2 ^ u * b' t) := by ring
      _ = (∑ i' ∈ B_orb t, (blocks i ∩ blocks i').card) * (2 ^ u * w') := hmul
      _ = 2 ^ u * ((∑ i' ∈ B_orb t, (blocks i ∩ blocks i').card) * w') := by ring
  have hdot : O.map (Nat.cast : ℕ → ZMod 2) s ⬝ᵥ O.map (Nat.cast : ℕ → ZMod 2) t =
      ((∑ j : J, O s j * O t j : ℕ) : ZMod 2) := by simp [dotProduct]
  rw [hdot]
  simpa [Nat.cast_mul, natCast_zmod2_eq_one_of_odd (hb' t), natCast_zmod2_eq_one_of_odd hw']
    using congrArg (Nat.cast : ℕ → ZMod 2) hcancel

/-- $2$-adic binary row dot products for odd orbit lengths (`o = u = 0`): when every point orbit
has odd cardinality `w` and every block orbit `B_orb s` has odd cardinality, under
`HasBlockInterMod blocks 2 a d` the rows of `O` modulo `2` satisfy `O₂ s ⬝ᵥ O₂ s = a` and
`O₂ s ⬝ᵥ O₂ t = d` for `s ≠ t`. -/
theorem row_dotProduct_zmod2_of_eq_zero (hO : IsOrbitMatrix blocks P_orb B_orb O) {w a d : ℕ}
    (hP : ∀ j : J, (P_orb j).card = w) (hw : Odd w) (hB : ∀ s : S, Odd (B_orb s).card)
    (hmod : HasBlockInterMod blocks 2 a d) :
    (∀ s : S, O.map (Nat.cast : ℕ → ZMod 2) s ⬝ᵥ O.map (Nat.cast : ℕ → ZMod 2) s = (a : ZMod 2)) ∧
      ∀ ⦃s t : S⦄, s ≠ t →
        O.map (Nat.cast : ℕ → ZMod 2) s ⬝ᵥ O.map (Nat.cast : ℕ → ZMod 2) t = (d : ZMod 2) := by
  have ⟨_, _, _, hB_ne, _, _, _, _⟩ := (isOrbitMatrix_iff _ _ _ _).mp hO
  have hP0 : ∀ j : J, (P_orb j).card = 2 ^ 0 * w := fun j ↦ by simpa using hP j
  have hB0 : ∀ s : S, (B_orb s).card = 2 ^ 0 * (B_orb s).card := fun s ↦ by simp
  refine ⟨fun s ↦ ?_, fun s t hst ↦ ?_⟩
  · obtain ⟨i, hi⟩ := hB_ne s
    rw [hO.row_dotProduct_zmod2_eq_sum_card_inter_of_eq_two_pow hP0 hw hB0 hB s s hi,
      hO.sum_card_inter_blockOrbit_cast_self hmod (ZMod 2) hi,
      natCast_zmod2_eq_one_of_odd (hB s)]
    ring
  · obtain ⟨i, hi⟩ := hB_ne s
    rw [hO.row_dotProduct_zmod2_eq_sum_card_inter_of_eq_two_pow hP0 hw hB0 hB s t hi,
      hO.sum_card_inter_blockOrbit_cast_of_ne hmod (ZMod 2) hst hi,
      natCast_zmod2_eq_one_of_odd (hB t), one_mul]

/-- When `o < u`, `(O.map (Nat.cast : ℕ → ZMod 2)).generatedBy` is Euclidean self-orthogonal. -/
theorem isSelfOrthogonal_generatedBy_zmod2_of_lt (hO : IsOrbitMatrix blocks P_orb B_orb O)
    {u o w' : ℕ} {b' : S → ℕ} (hP : ∀ j : J, (P_orb j).card = 2 ^ u * w')
    (hB : ∀ s : S, (B_orb s).card = 2 ^ o * b' s) (hb' : ∀ s : S, Odd (b' s)) (hou : o < u) :
    (O.map (Nat.cast : ℕ → ZMod 2)).generatedBy.IsSelfOrthogonal :=
  Matrix.isSelfOrthogonal_generatedBy_of_row_dotProduct _
    (hO.row_dotProduct_zmod2_of_lt hP hB hb' hou)

section EqPos

variable (hO : IsOrbitMatrix blocks P_orb B_orb O) {u w' a d : ℕ} {b' : S → ℕ} (hu : 1 ≤ u)
  (hP : ∀ j : J, (P_orb j).card = 2 ^ u * w') (hw' : Odd w')
  (hB : ∀ s : S, (B_orb s).card = 2 ^ u * b' s) (hb' : ∀ s : S, Odd (b' s))
  (hmod : HasBlockInterMod blocks 2 a d)
include hO hu hP hw' hB hb' hmod

/-- $2$-adic binary row dot products for equal positive $2$-valuation (`1 ≤ o = u`): when every
point orbit has size `2 ^ u * w'` (`Odd w'`), every block orbit `B_orb s` has size `2 ^ u * b' s`
(`Odd (b' s)`), and `1 ≤ u`, under `HasBlockInterMod blocks 2 a d` the rows of `O` modulo `2`
satisfy `O₂ s ⬝ᵥ O₂ s = a + d` and `O₂ s ⬝ᵥ O₂ t = 0` for `s ≠ t`. -/
theorem row_dotProduct_zmod2_of_eq_pos :
    (∀ s : S, O.map (Nat.cast : ℕ → ZMod 2) s ⬝ᵥ O.map (Nat.cast : ℕ → ZMod 2) s =
        (a : ZMod 2) + (d : ZMod 2)) ∧
      ∀ ⦃s t : S⦄, s ≠ t →
        O.map (Nat.cast : ℕ → ZMod 2) s ⬝ᵥ O.map (Nat.cast : ℕ → ZMod 2) t = 0 := by
  have ⟨_, _, _, hB_ne, _, _, _, _⟩ := (isOrbitMatrix_iff _ _ _ _).mp hO
  have hBzero : ∀ s : S, ((B_orb s).card : ZMod 2) = 0 := fun s ↦ by
    rw [hB s, Nat.cast_mul, (CharP.cast_eq_zero_iff (ZMod 2) 2 _).mpr
      (dvd_pow_self 2 (Nat.pos_iff_ne_zero.mp hu)), zero_mul]
  refine ⟨fun s ↦ ?_, fun s t hst ↦ ?_⟩
  · obtain ⟨i, hi⟩ := hB_ne s
    rw [hO.row_dotProduct_zmod2_eq_sum_card_inter_of_eq_two_pow hP hw' hB hb' s s hi,
      hO.sum_card_inter_blockOrbit_cast_self hmod (ZMod 2) hi, hBzero s, zero_mul, add_zero,
      sub_eq_add_neg, CharTwo.neg_eq]
  · obtain ⟨i, hi⟩ := hB_ne s
    rw [hO.row_dotProduct_zmod2_eq_sum_card_inter_of_eq_two_pow hP hw' hB hb' s t hi,
      hO.sum_card_inter_blockOrbit_cast_of_ne hmod (ZMod 2) hst hi, hBzero t, zero_mul]

/-- When `1 ≤ u`, `o = u`, and `(a : ZMod 2) = (d : ZMod 2)`, `(O.map Nat.cast).generatedBy` is a
binary Euclidean self-orthogonal code. -/
theorem isSelfOrthogonal_generatedBy_zmod2_of_eq_pos (had : (a : ZMod 2) = (d : ZMod 2)) :
    (O.map (Nat.cast : ℕ → ZMod 2)).generatedBy.IsSelfOrthogonal := by
  have ⟨hdiag, hoff⟩ := hO.row_dotProduct_zmod2_of_eq_pos hu hP hw' hB hb' hmod
  refine Matrix.isSelfOrthogonal_generatedBy_of_row_dotProduct _ fun s t ↦ ?_
  rcases eq_or_ne s t with rfl | hst
  · rw [hdiag s, had, CharTwo.add_self_eq_zero]
  · exact hoff hst

/-- When `1 ≤ u`, `o = u`, and `(a : ZMod 2) + (d : ZMod 2) = 1`, `[I_S | O₂]` generates a binary
self-orthogonal code. -/
theorem isSelfOrthogonal_extendIdLeft_zmod2_of_eq_pos (had : (a : ZMod 2) + (d : ZMod 2) = 1) :
    (Matrix.extendIdLeft 1 (O.map (Nat.cast : ℕ → ZMod 2))).generatedBy.IsSelfOrthogonal := by
  have ⟨hdiag, hoff⟩ := hO.row_dotProduct_zmod2_of_eq_pos hu hP hw' hB hb' hmod
  exact Matrix.isSelfOrthogonal_generatedBy_extendIdLeft 1 _
    (fun s ↦ by rw [hdiag s, had]; decide) hoff

/-- When `1 ≤ u`, `o = u`, `|S| = |J|`, and `(a : ZMod 2) + (d : ZMod 2) = 1`, `[I_S | O₂]`
generates a binary self-dual code. -/
theorem isSelfDual_extendIdLeft_zmod2_of_eq_pos (hcard : Fintype.card S = Fintype.card J)
    (had : (a : ZMod 2) + (d : ZMod 2) = 1) :
    (Matrix.extendIdLeft 1 (O.map (Nat.cast : ℕ → ZMod 2))).generatedBy.IsSelfDual := by
  have ⟨hdiag, hoff⟩ := hO.row_dotProduct_zmod2_of_eq_pos hu hP hw' hB hb' hmod
  exact Matrix.isSelfDual_generatedBy_extendIdLeft one_ne_zero _ hcard
    (fun s ↦ by rw [hdiag s, had]; decide) hoff

end EqPos

end TwoAdicOrbitDotProducts

end IsOrbitMatrix

section FixedOrbitSubmatrixDefs

/-- Fixed-orbit submatrix `OM1 : Matrix F₂ F₁ ℕ` extracting fixed-block rows (`Sum.inl`) and
fixed-point columns (`Sum.inl`) of `O : Matrix (F₂ ⊕ S) (F₁ ⊕ J) ℕ`. -/
def fixedOrbitSubmatrix {F₁ F₂ S J : Type*} (O : Matrix (F₂ ⊕ S) (F₁ ⊕ J) ℕ) : Matrix F₂ F₁ ℕ :=
  O.submatrix Sum.inl Sum.inl

/-- Definitional expansion of `BlockIncidence.fixedOrbitSubmatrix`. -/
lemma fixedOrbitSubmatrix_def {F₁ F₂ S J : Type*} (O : Matrix (F₂ ⊕ S) (F₁ ⊕ J) ℕ) :
    fixedOrbitSubmatrix O = O.submatrix Sum.inl Sum.inl := rfl

/-- Entry evaluation of `BlockIncidence.fixedOrbitSubmatrix`. -/
@[simp, grind =]
lemma fixedOrbitSubmatrix_apply {F₁ F₂ S J : Type*} (O : Matrix (F₂ ⊕ S) (F₁ ⊕ J) ℕ)
    (s : F₂) (j : F₁) : fixedOrbitSubmatrix O s j = O (Sum.inl s) (Sum.inl j) := rfl

/-- Non-fixed-orbit submatrix `OM2 : Matrix S J ℕ` extracting non-fixed-block rows (`Sum.inr`) and
non-fixed-point columns (`Sum.inr`) of `O : Matrix (F₂ ⊕ S) (F₁ ⊕ J) ℕ`. -/
def nonFixedOrbitSubmatrix {F₁ F₂ S J : Type*} (O : Matrix (F₂ ⊕ S) (F₁ ⊕ J) ℕ) : Matrix S J ℕ :=
  O.submatrix Sum.inr Sum.inr

/-- Definitional expansion of `BlockIncidence.nonFixedOrbitSubmatrix`. -/
lemma nonFixedOrbitSubmatrix_def {F₁ F₂ S J : Type*} (O : Matrix (F₂ ⊕ S) (F₁ ⊕ J) ℕ) :
    nonFixedOrbitSubmatrix O = O.submatrix Sum.inr Sum.inr := rfl

/-- Entry evaluation of `BlockIncidence.nonFixedOrbitSubmatrix`. -/
@[simp, grind =]
lemma nonFixedOrbitSubmatrix_apply {F₁ F₂ S J : Type*} (O : Matrix (F₂ ⊕ S) (F₁ ⊕ J) ℕ)
    (s : S) (j : J) : nonFixedOrbitSubmatrix O s j = O (Sum.inr s) (Sum.inr j) := rfl

end FixedOrbitSubmatrixDefs

namespace IsOrbitMatrix

section FixedAndNonFixedOrbits

variable {P B S J : Type*} [Fintype P] [Fintype B] [Fintype S] [Fintype J]
  [DecidableEq P] [DecidableEq B]
  {blocks : B → Finset P} {P_orb : J → Finset P} {B_orb : S → Finset B} {O : Matrix S J ℕ}

/-- If a block orbit `B_orb s` is a singleton (`#(B_orb s) = 1`), every entry `O s j` is either `0`
or `#(P_orb j)`. -/
theorem orbitEntry_eq_zero_or_card_of_card_blockOrbit_eq_one
    (hO : IsOrbitMatrix blocks P_orb B_orb O) {s : S} (hs : (B_orb s).card = 1) (j : J) :
    O s j = 0 ∨ O s j = (P_orb j).card := by
  have ⟨hP_ne, _, _, _, _, _, _, h_filter⟩ := (isOrbitMatrix_iff _ _ _ _).mp hO
  obtain ⟨x, hx⟩ := hP_ne j
  have hmul := h_filter s j x hx; rw [hs, mul_one] at hmul
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp
      ((Finset.card_filter_le (B_orb s) (x ∈ blocks ·)).trans_eq hs) with h0 | h1
  · left; rw [← hmul, h0, zero_mul]
  · right; rw [← hmul, h1, one_mul]

/-- If a point orbit `P_orb j` is a singleton (`#(P_orb j) = 1`), every entry `O s j` is either `0`
or `1`. -/
theorem orbitEntry_eq_zero_or_one_of_card_pointOrbit_eq_one
    (hO : IsOrbitMatrix blocks P_orb B_orb O) (s : S) {j : J} (hj : (P_orb j).card = 1) :
    O s j = 0 ∨ O s j = 1 := by
  have ⟨_, _, _, hB_ne, _, _, h_entry, _⟩ := (isOrbitMatrix_iff _ _ _ _).mp hO
  obtain ⟨i, hi⟩ := hB_ne s
  exact Nat.le_one_iff_eq_zero_or_eq_one.mp
    (h_entry s j i hi ▸ (Finset.card_le_card Finset.inter_subset_right).trans_eq hj)

/-- Every fixed block (`i ∈ B_orb s` with `#(B_orb s) = 1`) is a union of point orbits: for every
`j : J`, either `P_orb j ⊆ blocks i` or `Disjoint (blocks i) (P_orb j)`. -/
theorem pointOrbit_subset_or_disjoint_of_card_blockOrbit_eq_one
    (hO : IsOrbitMatrix blocks P_orb B_orb O) {s : S} (hs : (B_orb s).card = 1)
    {i : B} (hi : i ∈ B_orb s) (j : J) :
    P_orb j ⊆ blocks i ∨ Disjoint (blocks i) (P_orb j) := by
  have ⟨_, _, _, _, _, _, h_entry, _⟩ := (isOrbitMatrix_iff _ _ _ _).mp hO
  rcases hO.orbitEntry_eq_zero_or_card_of_card_blockOrbit_eq_one hs j with h0 | hcard
  · exact Or.inr (Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.card_eq_zero.mp ((h_entry s j i hi).trans h0)))
  · have heq : blocks i ∩ P_orb j = P_orb j :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right ((h_entry s j i hi).trans hcard).ge
    exact Or.inl (heq ▸ Finset.inter_subset_left)

/-- The intersection of any two fixed blocks (`#(B_orb s₁) = 1`, `#(B_orb s₂) = 1`) is a union of
point orbits. -/
theorem pointOrbit_subset_or_disjoint_inter_of_card_blockOrbit_eq_one
    (hO : IsOrbitMatrix blocks P_orb B_orb O) {s₁ s₂ : S} (hs₁ : (B_orb s₁).card = 1)
    (hs₂ : (B_orb s₂).card = 1) {i₁ i₂ : B} (hi₁ : i₁ ∈ B_orb s₁) (hi₂ : i₂ ∈ B_orb s₂) (j : J) :
    P_orb j ⊆ blocks i₁ ∩ blocks i₂ ∨ Disjoint (blocks i₁ ∩ blocks i₂) (P_orb j) := by
  rcases hO.pointOrbit_subset_or_disjoint_of_card_blockOrbit_eq_one hs₁ hi₁ j with h₁ | h₁
  · rcases hO.pointOrbit_subset_or_disjoint_of_card_blockOrbit_eq_one hs₂ hi₂ j with h₂ | h₂
    · exact Or.inl (Finset.subset_inter h₁ h₂)
    · exact Or.inr (h₂.mono_left Finset.inter_subset_right)
  · exact Or.inr (h₁.mono_left Finset.inter_subset_left)

private lemma card_inter_inter_singleton_pointOrbit_eq_mul
    (hO : IsOrbitMatrix blocks P_orb B_orb O) {s₁ s₂ : S} {j : J} (hj : (P_orb j).card = 1)
    {i₁ i₂ : B} (hi₁ : i₁ ∈ B_orb s₁) (hi₂ : i₂ ∈ B_orb s₂) :
    ((blocks i₁ ∩ blocks i₂) ∩ P_orb j).card = O s₁ j * O s₂ j := by
  have ⟨_, _, _, _, _, _, h_entry, _⟩ := (isOrbitMatrix_iff _ _ _ _).mp hO
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hj
  rw [← h_entry s₁ j i₁ hi₁, ← h_entry s₂ j i₂ hi₂, hx]
  by_cases h1 : x ∈ blocks i₁ <;> by_cases h2 : x ∈ blocks i₂ <;> simp [h1, h2]

end FixedAndNonFixedOrbits

section FixedPlusUniformSubmatrices

variable {P B F₁ F₂ S J : Type*} [Fintype P] [Fintype B] [Fintype F₁] [Fintype F₂]
  [Fintype S] [Fintype J] [DecidableEq P] [DecidableEq B]
  {blocks : B → Finset P} {P_orb : F₁ ⊕ J → Finset P} {B_orb : F₂ ⊕ S → Finset B}
  {O : Matrix (F₂ ⊕ S) (F₁ ⊕ J) ℕ}

/-- Every entry of `fixedOrbitSubmatrix O` is `0` or `1` when fixed point orbits are singletons. -/
theorem fixedOrbitSubmatrix_eq_zero_or_one (hO : IsOrbitMatrix blocks P_orb B_orb O)
    (hP_fix : ∀ j : F₁, (P_orb (Sum.inl j)).card = 1) (s : F₂) (j : F₁) :
    fixedOrbitSubmatrix O s j = 0 ∨ fixedOrbitSubmatrix O s j = 1 :=
  hO.orbitEntry_eq_zero_or_one_of_card_pointOrbit_eq_one (Sum.inl s) (hP_fix j)

/-- Row-sum congruence for `fixedOrbitSubmatrix O`: `∑ j₁, OM1 s₁ j₁ ≡ #(blocks i₁) [MOD w]` for
`i₁ ∈ B_orb (Sum.inl s₁)`. -/
theorem sum_fixedOrbitSubmatrix_row_modeq (hO : IsOrbitMatrix blocks P_orb B_orb O) {w : ℕ}
    (hP_non : ∀ j : J, (P_orb (Sum.inr j)).card = w)
    (hB_fix : ∀ s : F₂, (B_orb (Sum.inl s)).card = 1) (s₁ : F₂) {i₁ : B}
    (hi₁ : i₁ ∈ B_orb (Sum.inl s₁)) :
    (∑ j₁ : F₁, fixedOrbitSubmatrix O s₁ j₁) ≡ (blocks i₁).card [MOD w] := by
  have hrow := hO.sum_orbitEntry_row_eq_card_block (Sum.inl s₁) hi₁
  rw [Fintype.sum_sum_type] at hrow
  have hdvd : w ∣ ∑ j₂ : J, O (Sum.inl s₁) (Sum.inr j₂) :=
    Finset.dvd_sum fun j₂ _ ↦ by
      rcases hO.orbitEntry_eq_zero_or_card_of_card_blockOrbit_eq_one (hB_fix s₁) (Sum.inr j₂) with
        h0 | hcard
      · rw [h0]; exact dvd_zero w
      · rw [hcard, hP_non j₂]
  obtain ⟨q, hq⟩ := hdvd
  rw [← hrow, hq]
  simp [fixedOrbitSubmatrix_apply]

/-- Row dot-product congruence for `fixedOrbitSubmatrix O`:
`∑ j₁, OM1 s₁ j₁ * OM1 s₂ j₁ ≡ #(blocks i₁ ∩ blocks i₂) [MOD w]` for `i₁ ∈ B_orb (Sum.inl s₁)` and
`i₂ ∈ B_orb (Sum.inl s₂)`. -/
theorem fixedOrbitSubmatrix_row_dotProduct_modeq (hO : IsOrbitMatrix blocks P_orb B_orb O) {w : ℕ}
    (hP_fix : ∀ j : F₁, (P_orb (Sum.inl j)).card = 1)
    (hP_non : ∀ j : J, (P_orb (Sum.inr j)).card = w)
    (hB_fix : ∀ s : F₂, (B_orb (Sum.inl s)).card = 1) (s₁ s₂ : F₂) {i₁ i₂ : B}
    (hi₁ : i₁ ∈ B_orb (Sum.inl s₁)) (hi₂ : i₂ ∈ B_orb (Sum.inl s₂)) :
    (∑ j₁ : F₁, fixedOrbitSubmatrix O s₁ j₁ * fixedOrbitSubmatrix O s₂ j₁) ≡
      (blocks i₁ ∩ blocks i₂).card [MOD w] := by
  have hdecomp := hO.card_eq_sum_card_inter_pointOrbits (blocks i₁ ∩ blocks i₂)
  rw [Fintype.sum_sum_type] at hdecomp
  have hleft : ∑ j₁ : F₁, ((blocks i₁ ∩ blocks i₂) ∩ P_orb (Sum.inl j₁)).card =
      ∑ j₁ : F₁, fixedOrbitSubmatrix O s₁ j₁ * fixedOrbitSubmatrix O s₂ j₁ :=
    Finset.sum_congr rfl fun j₁ _ ↦
      hO.card_inter_inter_singleton_pointOrbit_eq_mul (hP_fix j₁) hi₁ hi₂
  have hdvd : w ∣ ∑ j₂ : J, ((blocks i₁ ∩ blocks i₂) ∩ P_orb (Sum.inr j₂)).card :=
    Finset.dvd_sum fun j₂ _ ↦ by
      rcases hO.pointOrbit_subset_or_disjoint_inter_of_card_blockOrbit_eq_one (hB_fix s₁)
          (hB_fix s₂) hi₁ hi₂ (Sum.inr j₂) with hsub | hdisj
      · rw [Finset.inter_eq_right.mpr hsub, hP_non j₂]
      · rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty]; exact dvd_zero w
  obtain ⟨q, hq⟩ := hdvd
  rw [hdecomp, hleft, hq]
  simp

/-- Over `[NonAssocSemiring R] [CharP R p]` with `p ∣ w` and `HasBlockInterMod blocks p a d`, every
row of `(fixedOrbitSubmatrix O).map (Nat.cast : ℕ → R)` sums to `(a : R)`. -/
theorem sum_fixedOrbitSubmatrix_row_eq (hO : IsOrbitMatrix blocks P_orb B_orb O) {w p a d : ℕ}
    (hP_non : ∀ j : J, (P_orb (Sum.inr j)).card = w)
    (hB_fix : ∀ s : F₂, (B_orb (Sum.inl s)).card = 1) (hpw : p ∣ w)
    (hmod : HasBlockInterMod blocks p a d) (R : Type*) [NonAssocSemiring R] [CharP R p] (s : F₂) :
    ∑ j₁ : F₁, (fixedOrbitSubmatrix O).map (Nat.cast : ℕ → R) s j₁ = (a : R) := by
  have ⟨_, _, _, hB_ne, _, _, _, _⟩ := (isOrbitMatrix_iff _ _ _ _).mp hO
  have ⟨hmod_self, _⟩ := (hasBlockInterMod_iff _ _ _ _).mp hmod
  obtain ⟨i, hi⟩ := hB_ne (Sum.inl s)
  calc ∑ j₁ : F₁, (fixedOrbitSubmatrix O).map (Nat.cast : ℕ → R) s j₁
      = ((∑ j₁ : F₁, fixedOrbitSubmatrix O s j₁ : ℕ) : R) := by simp
    _ = (a : R) := CharP.natCast_eq_natCast' R p
        (((hO.sum_fixedOrbitSubmatrix_row_modeq hP_non hB_fix s hi).of_dvd hpw).trans
          (hmod_self i))

/-- Dimension formula for `[OM1_F | c 1]` over `[Field F] [CharP F p]`: when `p ∣ w` and
`(a : F) = 0 → c = 0`, the code generated by `[OM1_F | c 1]` has dimension `OM1_F.rank`. -/
theorem finrank_extendOnesRight_fixedOrbitSubmatrix (hO : IsOrbitMatrix blocks P_orb B_orb O)
    {w p a d : ℕ} (hP_non : ∀ j : J, (P_orb (Sum.inr j)).card = w)
    (hB_fix : ∀ s : F₂, (B_orb (Sum.inl s)).card = 1) (hpw : p ∣ w)
    (hmod : HasBlockInterMod blocks p a d) {F : Type*} [Field F] [CharP F p] (c : F)
    (hsc : (a : F) = 0 → c = 0) :
    Module.finrank F
        (Matrix.extendOnesRight c ((fixedOrbitSubmatrix O).map (Nat.cast : ℕ → F))).generatedBy =
      ((fixedOrbitSubmatrix O).map (Nat.cast : ℕ → F)).rank := by
  rw [Matrix.finrank_generatedBy_extendOnesRight c _
      (hO.sum_fixedOrbitSubmatrix_row_eq hP_non hB_fix hpw hmod F) hsc,
    Matrix.finrank_generatedBy]

section FixedRowCodes

variable (hO : IsOrbitMatrix blocks P_orb B_orb O) {w p a d : ℕ}
  (hP_fix : ∀ j : F₁, (P_orb (Sum.inl j)).card = 1)
  (hP_non : ∀ j : J, (P_orb (Sum.inr j)).card = w)
  (hB_fix : ∀ s : F₂, (B_orb (Sum.inl s)).card = 1) (hpw : p ∣ w)
  (hmod : HasBlockInterMod blocks p a d)
include hO hP_fix hP_non hB_fix hpw hmod

/-- Over `[NonAssocSemiring R] [CharP R p]` with `p ∣ w` and `HasBlockInterMod blocks p a d`, every
row of `(fixedOrbitSubmatrix O).map (Nat.cast : ℕ → R)` has self dot product `(a : R)`. -/
theorem fixedOrbitSubmatrix_row_dotProduct_self_eq (R : Type*) [NonAssocSemiring R] [CharP R p]
    (s : F₂) :
    (fixedOrbitSubmatrix O).map (Nat.cast : ℕ → R) s ⬝ᵥ
      (fixedOrbitSubmatrix O).map (Nat.cast : ℕ → R) s = (a : R) := by
  have ⟨_, _, _, hB_ne, _, _, _, _⟩ := (isOrbitMatrix_iff _ _ _ _).mp hO
  have ⟨hmod_self, _⟩ := (hasBlockInterMod_iff _ _ _ _).mp hmod
  obtain ⟨i, hi⟩ := hB_ne (Sum.inl s)
  have h1 := (hO.fixedOrbitSubmatrix_row_dotProduct_modeq hP_fix hP_non hB_fix s s hi hi).of_dvd hpw
  rw [Finset.inter_self] at h1
  calc (fixedOrbitSubmatrix O).map (Nat.cast : ℕ → R) s ⬝ᵥ
        (fixedOrbitSubmatrix O).map (Nat.cast : ℕ → R) s
      = ((∑ j₁ : F₁, fixedOrbitSubmatrix O s j₁ * fixedOrbitSubmatrix O s j₁ : ℕ) : R) := by
        simp [dotProduct]
    _ = (a : R) := CharP.natCast_eq_natCast' R p (h1.trans (hmod_self i))

/-- Over `[NonAssocSemiring R] [CharP R p]` with `p ∣ w` and `HasBlockInterMod blocks p a d`,
distinct rows `s₁ ≠ s₂` of `(fixedOrbitSubmatrix O).map (Nat.cast : ℕ → R)` have dot product
`(d : R)`. -/
theorem fixedOrbitSubmatrix_row_dotProduct_eq_of_ne (R : Type*) [NonAssocSemiring R] [CharP R p]
    {s₁ s₂ : F₂} (hne : s₁ ≠ s₂) :
    (fixedOrbitSubmatrix O).map (Nat.cast : ℕ → R) s₁ ⬝ᵥ
      (fixedOrbitSubmatrix O).map (Nat.cast : ℕ → R) s₂ = (d : R) := by
  have ⟨_, _, _, hB_ne, hB_disj, _, _, _⟩ := (isOrbitMatrix_iff _ _ _ _).mp hO
  have ⟨_, hmod_ne⟩ := (hasBlockInterMod_iff _ _ _ _).mp hmod
  obtain ⟨i₁, hi₁⟩ := hB_ne (Sum.inl s₁); obtain ⟨i₂, hi₂⟩ := hB_ne (Sum.inl s₂)
  have hi_ne : i₁ ≠ i₂ := fun h ↦
    Finset.disjoint_left.mp
      (hB_disj (Set.mem_univ (Sum.inl s₁)) (Set.mem_univ (Sum.inl s₂)) (Sum.inl_injective.ne hne))
      hi₁ (h.symm ▸ hi₂)
  calc (fixedOrbitSubmatrix O).map (Nat.cast : ℕ → R) s₁ ⬝ᵥ
        (fixedOrbitSubmatrix O).map (Nat.cast : ℕ → R) s₂
      = ((∑ j₁ : F₁, fixedOrbitSubmatrix O s₁ j₁ * fixedOrbitSubmatrix O s₂ j₁ : ℕ) : R) := by
        simp [dotProduct]
    _ = (d : R) := CharP.natCast_eq_natCast' R p
        (((hO.fixedOrbitSubmatrix_row_dotProduct_modeq hP_fix hP_non hB_fix s₁ s₂ hi₁ hi₂).of_dvd
          hpw).trans (hmod_ne hi_ne))

/-- Self-orthogonality of `OM1_F` over `[Field F] [CharP F p]` when `p ∣ w` and
`(a : F) = 0 = (d : F)`. -/
theorem isSelfOrthogonal_fixedOrbitSubmatrix (F : Type*) [Field F] [CharP F p]
    (ha : (a : F) = 0) (hd : (d : F) = 0) :
    ((fixedOrbitSubmatrix O).map (Nat.cast : ℕ → F)).generatedBy.IsSelfOrthogonal := by
  refine Matrix.isSelfOrthogonal_generatedBy_of_row_dotProduct _ fun s₁ s₂ ↦ ?_
  rcases eq_or_ne s₁ s₂ with rfl | hne
  · rw [hO.fixedOrbitSubmatrix_row_dotProduct_self_eq hP_fix hP_non hB_fix hpw hmod F s₁, ha]
  · rw [hO.fixedOrbitSubmatrix_row_dotProduct_eq_of_ne hP_fix hP_non hB_fix hpw hmod F hne, hd]

/-- Self-orthogonality of `[OM1_F | c 1]` over `[Field F] [CharP F p]` when `p ∣ w`,
`(a : F) + c ^ 2 = 0`, and `(d : F) + c ^ 2 = 0`. -/
theorem isSelfOrthogonal_extendOnesRight_fixedOrbitSubmatrix {F : Type*} [Field F] [CharP F p]
    (c : F) (ha : (a : F) + c ^ 2 = 0) (hd : (d : F) + c ^ 2 = 0) :
    (Matrix.extendOnesRight c
      ((fixedOrbitSubmatrix O).map (Nat.cast : ℕ → F))).generatedBy.IsSelfOrthogonal := by
  refine Matrix.isSelfOrthogonal_generatedBy_extendOnesRight c _ fun s₁ s₂ ↦ ?_
  rcases eq_or_ne s₁ s₂ with rfl | hne
  · rw [hO.fixedOrbitSubmatrix_row_dotProduct_self_eq hP_fix hP_non hB_fix hpw hmod F s₁, ha]
  · rw [hO.fixedOrbitSubmatrix_row_dotProduct_eq_of_ne hP_fix hP_non hB_fix hpw hmod F hne, hd]

/-- Self-orthogonality of `[c I | OM1_F]` over `[Field F] [CharP F p]` when `p ∣ w`,
`c ^ 2 + (a : F) = 0`, and `(d : F) = 0`. -/
theorem isSelfOrthogonal_extendIdLeft_fixedOrbitSubmatrix {F : Type*} [Field F] [CharP F p]
    (c : F) (hdiag : c ^ 2 + (a : F) = 0) (hd : (d : F) = 0) :
    (Matrix.extendIdLeft c
      ((fixedOrbitSubmatrix O).map (Nat.cast : ℕ → F))).generatedBy.IsSelfOrthogonal :=
  Matrix.isSelfOrthogonal_generatedBy_extendIdLeft c _
    (fun s ↦ by
      rw [hO.fixedOrbitSubmatrix_row_dotProduct_self_eq hP_fix hP_non hB_fix hpw hmod F s, hdiag])
    (fun _ _ hne ↦ by
      rw [hO.fixedOrbitSubmatrix_row_dotProduct_eq_of_ne hP_fix hP_non hB_fix hpw hmod F hne, hd])

/-- Self-duality of `[c I | OM1_F]` over `[Field F] [CharP F p]` when `|F₂| = |F₁|`, `p ∣ w`,
`c ≠ 0`, `c ^ 2 + (a : F) = 0`, and `(d : F) = 0`. -/
theorem isSelfDual_extendIdLeft_fixedOrbitSubmatrix {F : Type*} [Field F] [CharP F p]
    (hcard : Fintype.card F₂ = Fintype.card F₁) {c : F} (hc_ne : c ≠ 0)
    (hdiag : c ^ 2 + (a : F) = 0) (hd : (d : F) = 0) :
    (Matrix.extendIdLeft c
      ((fixedOrbitSubmatrix O).map (Nat.cast : ℕ → F))).generatedBy.IsSelfDual :=
  Matrix.isSelfDual_generatedBy_extendIdLeft hc_ne _ hcard
    (fun s ↦ by
      rw [hO.fixedOrbitSubmatrix_row_dotProduct_self_eq hP_fix hP_non hB_fix hpw hmod F s, hdiag])
    (fun _ _ hne ↦ by
      rw [hO.fixedOrbitSubmatrix_row_dotProduct_eq_of_ne hP_fix hP_non hB_fix hpw hmod F hne, hd])

/-- Self-orthogonality of `[c₁ I | OM1_F | c₂ 1]` over `[Field F] [CharP F p]` when `p ∣ w`,
`c₁ ^ 2 + (a : F) + c₂ ^ 2 = 0`, and `(d : F) + c₂ ^ 2 = 0`. -/
theorem isSelfOrthogonal_extendIdLeftOnesRight_fixedOrbitSubmatrix {F : Type*} [Field F]
    [CharP F p] (c₁ c₂ : F) (hdiag : c₁ ^ 2 + (a : F) + c₂ ^ 2 = 0) (hoff : (d : F) + c₂ ^ 2 = 0) :
    (Matrix.extendIdLeftOnesRight c₁ c₂
      ((fixedOrbitSubmatrix O).map (Nat.cast : ℕ → F))).generatedBy.IsSelfOrthogonal :=
  Matrix.isSelfOrthogonal_generatedBy_extendIdLeftOnesRight c₁ c₂ _
    (fun s ↦ by
      rw [hO.fixedOrbitSubmatrix_row_dotProduct_self_eq hP_fix hP_non hB_fix hpw hmod F s, hdiag])
    (fun _ _ hne ↦ by
      rw [hO.fixedOrbitSubmatrix_row_dotProduct_eq_of_ne hP_fix hP_non hB_fix hpw hmod F hne, hoff])

end FixedRowCodes

/-- Split double-counting identity for `nonFixedOrbitSubmatrix O`: when fixed point orbits have
size `1` and non-fixed point and block orbits have positive size `w`, for `s, t : S` and
`i ∈ B_orb (Sum.inr s)`, `∑ i' ∈ B_orb (Sum.inr t), #(blocks i ∩ blocks i')` equals
`w * ∑ j₁, O (inr s) (inl j₁) * O (inr t) (inl j₁) + ∑ j₂, OM2 s j₂ * OM2 t j₂`. -/
theorem sum_card_inter_nonFixed_blockOrbit_eq (hO : IsOrbitMatrix blocks P_orb B_orb O) {w : ℕ}
    (hw_pos : 0 < w) (hP_fix : ∀ j : F₁, (P_orb (Sum.inl j)).card = 1)
    (hP_non : ∀ j : J, (P_orb (Sum.inr j)).card = w)
    (hB_non : ∀ s : S, (B_orb (Sum.inr s)).card = w) (s t : S) {i : B}
    (hi : i ∈ B_orb (Sum.inr s)) :
    ∑ i' ∈ B_orb (Sum.inr t), (blocks i ∩ blocks i').card =
      w * (∑ j₁ : F₁, O (Sum.inr s) (Sum.inl j₁) * O (Sum.inr t) (Sum.inl j₁)) +
        ∑ j₂ : J, nonFixedOrbitSubmatrix O s j₂ * nonFixedOrbitSubmatrix O t j₂ := by
  have hdecomp : ∑ i' ∈ B_orb (Sum.inr t), (blocks i ∩ blocks i').card =
      ∑ j : F₁ ⊕ J, ∑ i' ∈ B_orb (Sum.inr t), ((blocks i ∩ P_orb j) ∩ blocks i').card := by
    calc ∑ i' ∈ B_orb (Sum.inr t), (blocks i ∩ blocks i').card
        = ∑ i' ∈ B_orb (Sum.inr t), ∑ j : F₁ ⊕ J, ((blocks i ∩ blocks i') ∩ P_orb j).card :=
          Finset.sum_congr rfl fun i' _ ↦
            hO.card_eq_sum_card_inter_pointOrbits (blocks i ∩ blocks i')
      _ = ∑ j : F₁ ⊕ J, ∑ i' ∈ B_orb (Sum.inr t), ((blocks i ∩ P_orb j) ∩ blocks i').card := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.inter_right_comm]
  rw [hdecomp, Fintype.sum_sum_type]; congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    have hloc := hO.sum_card_inter_blockOrbit_inter_pointOrbit (Sum.inr s) (Sum.inr t)
      (Sum.inl j₁) hi
    rw [hP_fix j₁, mul_one, hB_non t, mul_comm] at hloc; exact hloc
  · refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    have hloc := hO.sum_card_inter_blockOrbit_inter_pointOrbit (Sum.inr s) (Sum.inr t)
      (Sum.inr j₂) hi
    rw [hP_non j₂, hB_non t] at hloc; exact Nat.eq_of_mul_eq_mul_right hw_pos hloc

section NonFixedRowCodes

variable (hO : IsOrbitMatrix blocks P_orb B_orb O) {w p a d : ℕ} (hw_pos : 0 < w)
  (hP_fix : ∀ j : F₁, (P_orb (Sum.inl j)).card = 1)
  (hP_non : ∀ j : J, (P_orb (Sum.inr j)).card = w)
  (hB_non : ∀ s : S, (B_orb (Sum.inr s)).card = w) (hpw : p ∣ w)
  (hmod : HasBlockInterMod blocks p a d)
include hO hw_pos hP_fix hP_non hB_non hpw hmod

/-- Over `[CommRing R] [CharP R p]` with `0 < w`, `p ∣ w`, and `HasBlockInterMod blocks p a d`,
distinct rows `s ≠ t` of `(nonFixedOrbitSubmatrix O).map (Nat.cast : ℕ → R)` are orthogonal. -/
theorem nonFixedOrbitSubmatrix_row_dotProduct_eq_of_ne (R : Type*) [CommRing R] [CharP R p]
    {s t : S} (hst : s ≠ t) :
    (nonFixedOrbitSubmatrix O).map (Nat.cast : ℕ → R) s ⬝ᵥ
      (nonFixedOrbitSubmatrix O).map (Nat.cast : ℕ → R) t = 0 := by
  have ⟨_, _, _, hB_ne, _, _, _, _⟩ := (isOrbitMatrix_iff _ _ _ _).mp hO
  obtain ⟨i, hi⟩ := hB_ne (Sum.inr s)
  have hw0 : (w : R) = 0 := (CharP.cast_eq_zero_iff R p w).mpr hpw
  have hcast := congrArg (Nat.cast : ℕ → R)
    (hO.sum_card_inter_nonFixed_blockOrbit_eq hw_pos hP_fix hP_non hB_non s t hi)
  rw [hO.sum_card_inter_blockOrbit_cast_of_ne hmod R (Sum.inr_injective.ne hst) hi, hB_non t,
    hw0, zero_mul, Nat.cast_add, Nat.cast_mul, hw0, zero_mul, zero_add] at hcast
  simpa [dotProduct] using hcast.symm

/-- Over `[CommRing R] [CharP R p]` with `0 < w`, `p ∣ w`, and `HasBlockInterMod blocks p a d`,
every row `s` of `(nonFixedOrbitSubmatrix O).map (Nat.cast : ℕ → R)` has self dot product
`(a : R) - (d : R)`. -/
theorem nonFixedOrbitSubmatrix_row_dotProduct_self_eq (R : Type*) [CommRing R] [CharP R p]
    (s : S) :
    (nonFixedOrbitSubmatrix O).map (Nat.cast : ℕ → R) s ⬝ᵥ
      (nonFixedOrbitSubmatrix O).map (Nat.cast : ℕ → R) s = (a : R) - (d : R) := by
  have ⟨_, _, _, hB_ne, _, _, _, _⟩ := (isOrbitMatrix_iff _ _ _ _).mp hO
  obtain ⟨i, hi⟩ := hB_ne (Sum.inr s)
  have hw0 : (w : R) = 0 := (CharP.cast_eq_zero_iff R p w).mpr hpw
  have hcast := congrArg (Nat.cast : ℕ → R)
    (hO.sum_card_inter_nonFixed_blockOrbit_eq hw_pos hP_fix hP_non hB_non s s hi)
  rw [hO.sum_card_inter_blockOrbit_cast_self hmod R hi, hB_non s, hw0, zero_mul, add_zero,
    Nat.cast_add, Nat.cast_mul, hw0, zero_mul, zero_add] at hcast
  simpa [dotProduct] using hcast.symm

/-- Self-orthogonality of `OM2_F` over `[Field F] [CharP F p]` when `0 < w`, `p ∣ w`, and
`(a : F) = (d : F)`. -/
theorem isSelfOrthogonal_nonFixedOrbitSubmatrix (F : Type*) [Field F] [CharP F p]
    (had : (a : F) = (d : F)) :
    ((nonFixedOrbitSubmatrix O).map (Nat.cast : ℕ → F)).generatedBy.IsSelfOrthogonal := by
  refine Matrix.isSelfOrthogonal_generatedBy_of_row_dotProduct _ fun s t ↦ ?_
  rcases eq_or_ne s t with rfl | hst
  · rw [hO.nonFixedOrbitSubmatrix_row_dotProduct_self_eq hw_pos hP_fix hP_non hB_non hpw hmod F s,
      had, sub_self]
  · exact hO.nonFixedOrbitSubmatrix_row_dotProduct_eq_of_ne hw_pos hP_fix hP_non hB_non hpw hmod
      F hst

/-- Self-orthogonality of `[c I_S | OM2_F]` over `[Field F] [CharP F p]` when `0 < w`, `p ∣ w`,
and `c ^ 2 = (d : F) - (a : F)`. -/
theorem isSelfOrthogonal_extendIdLeft_nonFixedOrbitSubmatrix {F : Type*} [Field F] [CharP F p]
    {c : F} (hc : c ^ 2 = (d : F) - (a : F)) :
    (Matrix.extendIdLeft c
      ((nonFixedOrbitSubmatrix O).map (Nat.cast : ℕ → F))).generatedBy.IsSelfOrthogonal :=
  Matrix.isSelfOrthogonal_generatedBy_extendIdLeft c _
    (fun s ↦ by
      rw [hO.nonFixedOrbitSubmatrix_row_dotProduct_self_eq hw_pos hP_fix hP_non hB_non hpw hmod F s,
        hc]; ring)
    (fun _ _ hst ↦
      hO.nonFixedOrbitSubmatrix_row_dotProduct_eq_of_ne hw_pos hP_fix hP_non hB_non hpw hmod F hst)

/-- Self-duality of `[c I_S | OM2_F]` over `[Field F] [CharP F p]` when `|S| = |J|`, `0 < w`,
`p ∣ w`, `c ≠ 0`, and `c ^ 2 = (d : F) - (a : F)`. -/
theorem isSelfDual_extendIdLeft_nonFixedOrbitSubmatrix {F : Type*} [Field F] [CharP F p]
    (hcard : Fintype.card S = Fintype.card J) {c : F} (hc_ne : c ≠ 0)
    (hc : c ^ 2 = (d : F) - (a : F)) :
    (Matrix.extendIdLeft c
      ((nonFixedOrbitSubmatrix O).map (Nat.cast : ℕ → F))).generatedBy.IsSelfDual :=
  Matrix.isSelfDual_generatedBy_extendIdLeft hc_ne _ hcard
    (fun s ↦ by
      rw [hO.nonFixedOrbitSubmatrix_row_dotProduct_self_eq hw_pos hP_fix hP_non hB_non hpw hmod F s,
        hc]; ring)
    (fun _ _ hst ↦
      hO.nonFixedOrbitSubmatrix_row_dotProduct_eq_of_ne hw_pos hP_fix hP_non hB_non hpw hmod F hst)

end NonFixedRowCodes

end FixedPlusUniformSubmatrices

end IsOrbitMatrix

section StabilizerOrbitUnionDesigns

/-- Orbit-stabilizer comparison between `orbitBlocks G Δ` and a transitive action of `G` on `X`:
`#(orbitBlocks G Δ) * |G_Δ| = |X| * |G_α|`. -/
theorem card_orbitBlocks_mul_stabilizer_eq (G : Type*) [Group G] [Fintype G] {X : Type*}
    [Fintype X] [DecidableEq X] [MulAction G X] [MulAction.IsPretransitive G X]
    (α : X) (Δ : Finset X) :
    (orbitBlocks G Δ).card * Nat.card (MulAction.stabilizer G Δ) =
      Fintype.card X * Nat.card (MulAction.stabilizer G α) :=
  (card_orbitBlocks_mul_natCard_stabilizer G Δ).trans (card_mul_natCard_stabilizer G α).symm

/-- Exact divisibility of `|X| * |G_α|` by `|G_Δ|` for any transitive finite group action on `X`. -/
theorem natCard_stabilizer_dvd_card_mul_natCard_stabilizer (G : Type*) [Group G] [Finite G]
    {X : Type*} [Fintype X] [DecidableEq X] [MulAction G X] [MulAction.IsPretransitive G X]
    (α : X) (Δ : Finset X) :
    Nat.card (MulAction.stabilizer G Δ) ∣ Fintype.card X * Nat.card (MulAction.stabilizer G α) := by
  cases nonempty_fintype G
  exact ⟨(orbitBlocks G Δ).card,
    by rw [mul_comm (Nat.card _), card_orbitBlocks_mul_stabilizer_eq G α Δ]⟩

/-- Exact block-count division formula `#(orbitBlocks G Δ) = |X| * |G_α| / |G_Δ|`. -/
theorem card_orbitBlocks_eq_card_mul_natCard_stabilizer_div (G : Type*) [Group G] [Fintype G]
    {X : Type*} [Fintype X] [DecidableEq X] [MulAction G X] [MulAction.IsPretransitive G X]
    (α : X) (Δ : Finset X) :
    (orbitBlocks G Δ).card =
      Fintype.card X * Nat.card (MulAction.stabilizer G α) /
        Nat.card (MulAction.stabilizer G Δ) := by
  rw [← card_orbitBlocks_mul_stabilizer_eq G α Δ, Nat.mul_div_cancel _ Nat.card_pos]

/-- Cardinality of a pairwise disjoint union of point-stabilizer orbits `G_α(δᵢ)` via transitive
stabilizer-orbit reciprocity: `#(⋃ᵢ G_α(δᵢ)) = ∑ i, #(G_{δᵢ}(α))`. -/
theorem card_biUnion_stabilizerOrbit_eq_sum_comm (G : Type*) [Group G] [Fintype G] {X I : Type*}
    [DecidableEq X] [Fintype I] [MulAction G X] [MulAction.IsPretransitive G X]
    (α : X) (δ : I → X)
    (hdisj : (Set.univ : Set I).PairwiseDisjoint (fun i ↦ stabilizerOrbit G α (δ i))) :
    (Finset.univ.biUnion (fun i : I ↦ stabilizerOrbit G α (δ i))).card =
      ∑ i : I, (stabilizerOrbit G (δ i) α).card := by
  rw [Finset.card_biUnion fun i _ j _ hij ↦ hdisj (Set.mem_univ i) (Set.mem_univ j) hij]
  exact Finset.sum_congr rfl fun i _ ↦ card_stabilizerOrbit_comm G α (δ i)

/-- The point stabilizer `MulAction.stabilizer G α` stabilizes any union of `G_α`-orbits. -/
theorem stabilizer_le_stabilizer_biUnion_stabilizerOrbit (G : Type*) [Group G] [Fintype G]
    {X I : Type*} [DecidableEq X] [Fintype I] [MulAction G X] (α : X) (δ : I → X) :
    MulAction.stabilizer G α ≤
      MulAction.stabilizer G (Finset.univ.biUnion (fun i : I ↦ stabilizerOrbit G α (δ i))) := by
  intro g hg
  rw [MulAction.mem_stabilizer_iff] at hg ⊢
  ext y
  simp only [Finset.mem_smul_finset, Finset.mem_biUnion, Finset.mem_univ, true_and,
    mem_stabilizerOrbit_iff]
  constructor
  · rintro ⟨x, ⟨i, h, hα, rfl⟩, rfl⟩
    exact ⟨i, g * h, by rw [mul_smul, hα, hg], by rw [mul_smul]⟩
  · rintro ⟨i, h, hα, rfl⟩
    refine ⟨(g⁻¹ * h) • δ i, ⟨i, g⁻¹ * h, ?_, rfl⟩, by rw [← mul_smul, mul_inv_cancel_left]⟩
    rw [mul_smul, hα]
    simpa [inv_smul_smul] using congrArg (g⁻¹ • ·) hg.symm

/-- For any finite subset `Δ : Finset X` (empty or nonempty) under a transitive finite group action
of `G` on `X` with base point `α : X`, `orbitBlocks G Δ` forms a `1`-design with replication number
`|G_α| * |Δ| / |G_Δ|` and exact divisibility `|G_Δ| ∣ |G_α| * |Δ|`. -/
theorem isOneDesign_orbitBlocks_of_stabilizer (G : Type*) [Group G] [Fintype G] {X : Type*}
    [Fintype X] [DecidableEq X] [MulAction G X] [MulAction.IsPretransitive G X]
    (α : X) (Δ : Finset X) :
    IsOneDesign (fun B : orbitBlocks G Δ ↦ B.1) (Fintype.card X) Δ.card
        (Nat.card (MulAction.stabilizer G α) * Δ.card / Nat.card (MulAction.stabilizer G Δ)) ∧
      Nat.card (MulAction.stabilizer G Δ) ∣ Nat.card (MulAction.stabilizer G α) * Δ.card := by
  by_cases hΔ : Δ.Nonempty
  · have hD := (isOneDesign_orbitBlocks G hΔ).1
    have hcnt := hD.card_blocks_mul_eq; rw [Fintype.card_coe] at hcnt
    set r := (orbitBlocks G Δ).card * Δ.card / Fintype.card X
    have hmul : Fintype.card X * (r * Nat.card (MulAction.stabilizer G Δ)) =
        Fintype.card X * (Nat.card (MulAction.stabilizer G α) * Δ.card) := by
      calc Fintype.card X * (r * Nat.card (MulAction.stabilizer G Δ))
          = (Fintype.card X * r) * Nat.card (MulAction.stabilizer G Δ) := by ring
        _ = ((orbitBlocks G Δ).card * Nat.card (MulAction.stabilizer G Δ)) * Δ.card := by
            rw [← hcnt]; ring
        _ = Fintype.card X * (Nat.card (MulAction.stabilizer G α) * Δ.card) := by
            rw [card_orbitBlocks_mul_stabilizer_eq G α Δ]; ring
    have hr_mul : r * Nat.card (MulAction.stabilizer G Δ) =
        Nat.card (MulAction.stabilizer G α) * Δ.card :=
      Nat.eq_of_mul_eq_mul_left (Fintype.card_pos_iff.mpr ⟨α⟩) hmul
    have hr_eq : r = Nat.card (MulAction.stabilizer G α) * Δ.card /
        Nat.card (MulAction.stabilizer G Δ) := by
      rw [← hr_mul, Nat.mul_div_cancel _ Nat.card_pos]
    exact ⟨hr_eq ▸ hD, ⟨r, by rw [← hr_mul, mul_comm]⟩⟩
  · have hΔ_eq : Δ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hΔ
    subst hΔ_eq
    refine ⟨?_, by simp⟩
    rw [Finset.card_empty, mul_zero, Nat.zero_div, isOneDesign_iff]
    refine ⟨rfl, fun ⟨B, hB⟩ ↦ ?_, fun x ↦ ?_⟩
    · rcases (mem_orbitBlocks_iff G).mp hB with ⟨g, rfl⟩; simp
    · refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun ⟨B, hB⟩ hmem ↦ ?_)
      rcases (mem_orbitBlocks_iff G).mp hB with ⟨g, rfl⟩
      simp [mem_pointPencil] at hmem

/-- **Transitive Stabilizer-Orbit Union Design Theorem**: for a pairwise disjoint union
`Δ = ⋃ i : I, G_α(δ i)` under a transitive finite group action of `G` on `X`, `orbitBlocks G Δ` is
a `1`-design with point count `|X|`, block size `|Δ| = ∑ i, |G_{δ i}(α)|`, replication number
`|G_α| * (∑ i, |G_{δ i}(α)|) / |G_Δ|`, and exact divisibility
`|G_Δ| ∣ |G_α| * ∑ i, |G_{δ i}(α)|` (for both `Δ.Nonempty` and `Δ = ∅`). -/
theorem isOneDesign_orbitBlocks_biUnion_stabilizerOrbit (G : Type*) [Group G] [Fintype G]
    {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I] [MulAction G X]
    [MulAction.IsPretransitive G X] (α : X) (δ : I → X)
    (hdisj : (Set.univ : Set I).PairwiseDisjoint (fun i ↦ stabilizerOrbit G α (δ i))) :
    let Δ := Finset.univ.biUnion (fun i : I ↦ stabilizerOrbit G α (δ i))
    IsOneDesign (fun B : orbitBlocks G Δ ↦ B.1) (Fintype.card X) Δ.card
        (Nat.card (MulAction.stabilizer G α) *
          (∑ i : I, (stabilizerOrbit G (δ i) α).card) /
          Nat.card (MulAction.stabilizer G Δ)) ∧
      Nat.card (MulAction.stabilizer G Δ) ∣
        Nat.card (MulAction.stabilizer G α) * ∑ i : I, (stabilizerOrbit G (δ i) α).card := by
  dsimp only
  rw [← card_biUnion_stabilizerOrbit_eq_sum_comm G α δ hdisj]
  exact isOneDesign_orbitBlocks_of_stabilizer G α _

end StabilizerOrbitUnionDesigns

section FixedOrbitWitnesses

/-- The four `3`-element blocks `{1, 2, 3}, {0, 2, 3}, {0, 1, 2}, {0, 1, 3}` on `Fin 4`, realizing
a simple symmetric `(4, 3, 2)` design with `HasBlockInterMod _ 2 1 0`. -/
def completeTripleBlocksFin4 : Fin 4 → Finset (Fin 4)
  | 0 => {1, 2, 3} | 1 => {0, 2, 3} | 2 => {0, 1, 2} | 3 => {0, 1, 3}

/-- Definitional expansion of `BlockIncidence.completeTripleBlocksFin4`. -/
lemma completeTripleBlocksFin4_def (i : Fin 4) :
    completeTripleBlocksFin4 i = match i with
      | 0 => {1, 2, 3} | 1 => {0, 2, 3} | 2 => {0, 1, 2} | 3 => {0, 1, 3} := by
  fin_cases i <;> rfl

/-- Orbit partition `{0}, {1}, {2, 3}` of `Fin 4` under the involution `(2 3)`, used for both point
and block orbits of `completeTripleBlocksFin4`. -/
def completeTripleOrbitsFin4 : Fin 2 ⊕ Fin 1 → Finset (Fin 4)
  | Sum.inl 0 => {0} | Sum.inl 1 => {1} | Sum.inr 0 => {2, 3}

/-- Definitional expansion of `BlockIncidence.completeTripleOrbitsFin4`. -/
lemma completeTripleOrbitsFin4_def (k : Fin 2 ⊕ Fin 1) :
    completeTripleOrbitsFin4 k = match k with
      | Sum.inl 0 => {0} | Sum.inl 1 => {1} | Sum.inr 0 => {2, 3} := by
  rcases k with (k | k) <;> fin_cases k <;> rfl

/-- Concrete `(Fin 2 ⊕ Fin 1) × (Fin 2 ⊕ Fin 1)` orbit matrix of `completeTripleBlocksFin4` under
`(2 3)`, with `OM1 = [[0, 1], [1, 0]]` and `OM2 = [[1]]`. -/
def completeTripleOrbitMatrixFin4 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℕ :=
  Matrix.of fun s j ↦ match s, j with
    | Sum.inl 0, Sum.inl 0 | Sum.inl 1, Sum.inl 1 => 0
    | Sum.inl 0, Sum.inr 0 | Sum.inl 1, Sum.inr 0 => 2
    | _, _ => 1

/-- Definitional expansion of `BlockIncidence.completeTripleOrbitMatrixFin4`. -/
lemma completeTripleOrbitMatrixFin4_def :
    completeTripleOrbitMatrixFin4 = Matrix.of fun s j ↦ match s, j with
      | Sum.inl 0, Sum.inl 0 | Sum.inl 1, Sum.inl 1 => 0
      | Sum.inl 0, Sum.inr 0 | Sum.inl 1, Sum.inr 0 => 2
      | _, _ => 1 := rfl

/-- Positive `[Nontrivial]` witness on `Fin 4`: `completeTripleOrbitMatrixFin4` is an orbit matrix
of `completeTripleBlocksFin4` with `HasBlockInterMod completeTripleBlocksFin4 2 1 0`. -/
theorem isOrbitMatrix_completeTripleFin4 :
    IsOrbitMatrix completeTripleBlocksFin4 completeTripleOrbitsFin4
        completeTripleOrbitsFin4 completeTripleOrbitMatrixFin4 ∧
      HasBlockInterMod completeTripleBlocksFin4 2 1 0 := by
  refine ⟨?_, ?_⟩
  · rw [isOrbitMatrix_iff]
    refine ⟨by decide, ?_, by decide, by decide, ?_, by decide, by decide, by decide⟩
    · intro j₁ _ j₂ _ hne; revert j₁ j₂ hne; decide
    · intro s₁ _ s₂ _ hne; revert s₁ s₂ hne; decide
  · rw [hasBlockInterMod_iff]
    exact ⟨by decide, fun i j hij ↦ by revert i j hij; decide⟩

/-- Witness of binary self-duality for `[I₂ | OM1]` on `completeTripleOrbitMatrixFin4`. -/
theorem isSelfDual_extendIdLeft_fixedOrbitSubmatrix_completeTripleFin4 :
    (Matrix.extendIdLeft 1
      ((fixedOrbitSubmatrix completeTripleOrbitMatrixFin4).map
        (Nat.cast : ℕ → ZMod 2))).generatedBy.IsSelfDual :=
  isOrbitMatrix_completeTripleFin4.1.isSelfDual_extendIdLeft_fixedOrbitSubmatrix (w := 2)
    (by decide) (by decide) (by decide) dvd_rfl isOrbitMatrix_completeTripleFin4.2 rfl
    one_ne_zero (by decide) rfl

/-- Witness of binary self-duality for `[I₁ | OM2]` on `completeTripleOrbitMatrixFin4`. -/
theorem isSelfDual_extendIdLeft_nonFixedOrbitSubmatrix_completeTripleFin4 :
    (Matrix.extendIdLeft 1
      ((nonFixedOrbitSubmatrix completeTripleOrbitMatrixFin4).map
        (Nat.cast : ℕ → ZMod 2))).generatedBy.IsSelfDual :=
  isOrbitMatrix_completeTripleFin4.1.isSelfDual_extendIdLeft_nonFixedOrbitSubmatrix (w := 2)
    (by decide) (by decide) (by decide) (by decide) dvd_rfl isOrbitMatrix_completeTripleFin4.2 rfl
    one_ne_zero (by decide)

/-- Positive witness: `autToPointPerm` is injective on `completeTripleBlocksFin4`. -/
theorem autToPointPerm_injective_completeTripleBlocksFin4 :
    Function.Injective (autToPointPerm completeTripleBlocksFin4) :=
  autToPointPerm_injective_of_injective (by intro i j hij; revert i j hij; decide)

private lemma repeatedBlocksFin4_swapAut_ne_one :
    Aut.mkOfEquivs (blocks := fun _ : Fin 2 ↦ ({0, 1} : Finset (Fin 4)))
      (Equiv.refl (Fin 4)) (Equiv.swap (0 : Fin 2) 1) (fun _ _ ↦ Iff.rfl) ≠ 1 := by
  intro h1
  have hblk_g := Aut.blockEquiv_mkOfEquivs (blocks := fun _ : Fin 2 ↦ ({0, 1} : Finset (Fin 4)))
    (Equiv.refl (Fin 4)) (Equiv.swap (0 : Fin 2) 1) (fun _ _ ↦ Iff.rfl)
  have hblk := Equiv.congr_fun (congrArg Aut.blockEquiv h1) (0 : Fin 2)
  rw [hblk_g, Aut.one_blockEquiv] at hblk
  exact (show (1 : Fin 2) ≠ 0 by decide) hblk

/-- Negative sharpness witness: on repeated blocks `fun _ : Fin 2 ↦ {0, 1}` on `Fin 4`,
`autToPointPerm` is not injective. -/
theorem not_injective_autToPointPerm_repeatedBlocksFin4 :
    ¬ Function.Injective (autToPointPerm (fun _ : Fin 2 ↦ ({0, 1} : Finset (Fin 4)))) :=
  fun hinj ↦ repeatedBlocksFin4_swapAut_ne_one <|
    hinj (by rw [autToPointPerm_apply, autToPointPerm_apply]; rfl)

/-- Negative sharpness witness: on repeated blocks `fun _ : Fin 2 ↦ {0, 1}` on `Fin 4`,
`autToCodePermAut (ZMod 2)` is not injective. -/
theorem not_injective_autToCodePermAut_repeatedBlocksFin4 :
    ¬ Function.Injective (autToCodePermAut (ZMod 2)
      (fun _ : Fin 2 ↦ ({0, 1} : Finset (Fin 4)))) :=
  fun hinj ↦ repeatedBlocksFin4_swapAut_ne_one <| hinj <| Subtype.ext <| by
    rw [coe_autToCodePermAut_apply, coe_autToCodePermAut_apply]; rfl

/-- Negative witness on `Fin 4`: the zero matrix fails `IsOrbitMatrix` for
`completeTripleBlocksFin4`. -/
theorem not_isOrbitMatrix_completeTripleFin4_zero :
    ¬ IsOrbitMatrix completeTripleBlocksFin4 completeTripleOrbitsFin4
        completeTripleOrbitsFin4 (0 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℕ) := by
  rw [isOrbitMatrix_iff]
  intro h
  have h0 := h.2.2.2.2.2.2.1 (Sum.inl 0) (Sum.inl 1) 0 (by decide)
  revert h0; decide

/-- Existential `[Nontrivial]` positive witness exhibiting nonzero `fixedOrbitSubmatrix` and
nonzero `nonFixedOrbitSubmatrix` on `Fin 4`. -/
theorem exists_nontrivial_fixedOrbitSubmatrix_and_nonFixedOrbitSubmatrix :
    ∃ (P B F₁ F₂ S J : Type) (_ : Nontrivial P) (_ : Fintype P) (_ : Fintype B) (_ : Fintype F₁)
      (_ : Fintype F₂) (_ : Fintype S) (_ : Fintype J) (_ : DecidableEq P) (_ : DecidableEq B)
      (blocks : B → Finset P) (P_orb : F₁ ⊕ J → Finset P) (B_orb : F₂ ⊕ S → Finset B)
      (O : Matrix (F₂ ⊕ S) (F₁ ⊕ J) ℕ),
      IsOrbitMatrix blocks P_orb B_orb O ∧
        fixedOrbitSubmatrix O ≠ 0 ∧ nonFixedOrbitSubmatrix O ≠ 0 := by
  refine ⟨Fin 4, Fin 4, Fin 2, Fin 2, Fin 1, Fin 1, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    completeTripleBlocksFin4, completeTripleOrbitsFin4, completeTripleOrbitsFin4,
    completeTripleOrbitMatrixFin4, isOrbitMatrix_completeTripleFin4.1, ?_, ?_⟩
  · intro h; have h01 := congrFun (congrFun h (0 : Fin 2)) (1 : Fin 2); revert h01; decide
  · intro h; have h00 := congrFun (congrFun h (0 : Fin 1)) (0 : Fin 1); revert h00; decide

/-- Existential `[Nontrivial]` negative witness showing faithfulness of `autToPointPerm` requires
injectivity of `blocks`. -/
theorem exists_nontrivial_not_injective_autToPointPerm :
    ∃ (P B : Type) (_ : Nontrivial P) (_ : Fintype P) (_ : Fintype B) (blocks : B → Finset P),
      ¬ Function.Injective (autToPointPerm blocks) :=
  ⟨Fin 4, Fin 2, inferInstance, inferInstance, inferInstance,
    fun _ : Fin 2 ↦ ({0, 1} : Finset (Fin 4)), not_injective_autToPointPerm_repeatedBlocksFin4⟩

end FixedOrbitWitnesses

end BlockIncidence
