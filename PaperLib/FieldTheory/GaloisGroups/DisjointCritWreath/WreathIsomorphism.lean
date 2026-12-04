module

public import PaperLib.FieldTheory.GaloisGroups.DisjointCritWreath.CoherentLabeling

/-!
# Arboreal Galois Wreath Isomorphisms under Disjoint Critical Orbits

Let $K$ be a field and $(p, q) \in K[X]^2$ a coprime rational map pair of formal degree $d \ge 1$
with $W(p, q) \ne 0$. Combining constant-field descent
(`PaperLib.FieldTheory.GaloisGroups.DisjointCritWreath.ConstantDescent`) with coherent
preimage-tree labelings (`PaperLib.FieldTheory.GaloisGroups.DisjointCritWreath.CoherentLabeling`)
and finite-depth truncation cardinality matching, this module proves the Juul–Tucker iterated wreath
product theorem ($\mathrm{Gal}(L_\infty / F(t)) \simeq W_{\mathcal{Q}}$) in full generality:

1. **Projective critical-orbit wreath theorem (arbitrary characteristic)**:
   For any rational map pair $(p, q)$ of formal degree $d \ge 1$ with $W(p, q) \ne 0$ whose
   projective critical orbits on $\mathbb{P}^1(\overline{K})$ are pairwise disjoint and injective,
   along `Polynomial.coherentPreimageTreeLabeling` the image of
   `Ft.fixingSubgroup` under `Polynomial.arborealGalHom` equals
   `TreeAut.iteratedWreathSubgroup (Fin d) (preimageFirstLevelGalSubgroup d p q e₁)`, giving
   $\mathrm{Aut}_{F(t)}(E) \simeq W_{\mathcal{Q}}$ over `RatFunc K`, over `iteratedPreimageField`,
   and over any purely transcendental extension $L = K(t)$ (`RatFunc` interface included).
2. **Tame affine critical-orbit polynomial wreath theorem**:
   For a polynomial $p \in K[X]$ of degree $d \ge 2$ with $(d : K) \ne 0$ whose affine critical
   orbits in $\overline{K}$ are pairwise disjoint and injective,
   $\mathrm{Aut}_{F(t)}(E) \simeq W_{\mathcal{Q}}$ holds unconditionally.

## Main declarations

* `Polynomial.range_fixingSubgroup_arborealGalHom_of_disjoint_critOrbits`
* `Polynomial.exists_preimageTreeLabeling_wreath_of_disjoint_critOrbits`
* `Polynomial.exists_iteratedPreimageField_wreath_of_disjoint_critOrbits`
* `Polynomial.exists_wreath_of_adjoin_eq_top_of_disjoint_critOrbits`
* `RatFunc.exists_wreath_of_disjoint_critOrbits`
* `RatFunc.exists_wreath_of_adjoin_eq_top_of_disjoint_critOrbits`
* `RatFunc.exists_iteratedPreimageField_wreath_of_disjoint_critOrbits`
* `Polynomial.wronskian_one_right_ne_zero`
* `Polynomial.range_fixingSubgroup_arborealGalHom_one_right_of_disjoint_affineCritOrbits`
* `Polynomial.exists_wreath_of_adjoin_eq_top_one_right_of_disjoint_affineCritOrbits`
* `Polynomial.exists_iteratedPreimageField_one_right_wreath_of_disjoint_affineCritOrbits`
-/

@[expose] public section

open Polynomial IntermediateField Module

namespace Polynomial

/-! ### 1. Unified Truncation Squeeze and Projective Rational Map Wreath Theorems -/

section SqueezeAndRatFunc

private lemma fixingSubgroup_map_arborealGalHom_eq_iteratedWreathSubgroup_of_le_and_pow_le
    {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra (RatFunc K) E]
    [IsScalarTower K (RatFunc K) E]
    {d : ℕ} (hd : 1 ≤ d) {p q : K[X]} (h : IsRationalMapPair d p q) (hW : wronskian p q ≠ 0)
    (hsplit : ∀ n : ℕ, ((iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits)
    (hgen : IntermediateField.adjoin (RatFunc K)
      (⋃ n : ℕ, (iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).rootSet E) = ⊤)
    (e₁ : Fin d ≃ (iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet E)
    (hpow : ∀ n : ℕ, (hn : 1 ≤ n) →
      (Module.finrank (preimageConstFunctionField d p q E)
          (IntermediateField.extendScalars
            (preimageConstFunctionField_le_adjoin_rootSet_one d p q E))) ^
          (∑ k ∈ Finset.range n, d ^ k) ≤
        Module.finrank (preimageConstFunctionField d p q E)
          (IntermediateField.extendScalars
            (preimageConstFunctionField_le_adjoin_rootSet hd h hW hn (hsplit n)))) :
    (preimageConstFunctionField d p q E).fixingSubgroup.map
        (arborealGalHom (coherentPreimageTreeLabeling hd h hW hsplit e₁)) =
      TreeAut.iteratedWreathSubgroup (Fin d) (preimageFirstLevelGalSubgroup d p q e₁) := by
  classical
  set T := coherentPreimageTreeLabeling hd h hW hsplit e₁
  set Ft := preimageConstFunctionField d p q E
  set Q := preimageFirstLevelGalSubgroup d p q e₁
  set H := Ft.fixingSubgroup.map (arborealGalHom T)
  set G := TreeAut.iteratedWreathSubgroup (Fin d) Q
  have hle : H ≤ G := fixingSubgroup_map_arborealGalHom_coherent_le hd h hW hsplit hgen e₁
  have _ : Normal (RatFunc K) E :=
    normal_of_adjoin_iUnion_iteratedPreimagePoly_eq_top p q RatFunc.X hsplit hgen
  have _ : Normal Ft E := Normal.tower_top_of_normal (RatFunc K) Ft E
  let _ : Algebra K Ft := ((algebraMap (RatFunc K) Ft).comp (algebraMap K (RatFunc K))).toAlgebra
  have _ : IsScalarTower K (RatFunc K) Ft := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K Ft E := IsScalarTower.of_algebraMap_eq fun c ↦
    IsScalarTower.algebraMap_apply K (RatFunc K) E c
  let t_Ft : Ft := algebraMap (RatFunc K) Ft RatFunc.X
  have ht_Ft : Transcendental K t_Ft := by
    have htE : Transcendental K (algebraMap Ft E t_Ft) := by
      have heq : algebraMap Ft E t_Ft = algebraMap (RatFunc K) E RatFunc.X := rfl
      rw [heq]
      exact (transcendental_algebraMap_iff (algebraMap (RatFunc K) E).injective).mpr
        (RatFunc.transcendental_X (K := K))
    exact (transcendental_algebraMap_iff (algebraMap Ft E).injective).mp htE
  have hpoly_Ft : ∀ n : ℕ,
      (iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).map (algebraMap (RatFunc K) Ft) =
        iteratedPreimagePoly d p q n t_Ft := fun n ↦
    map_iteratedPreimagePoly d p q n RatFunc.X
  have hroot_Ft : ∀ n : ℕ,
      (iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).rootSet E =
        (iteratedPreimagePoly d p q n t_Ft).rootSet E := fun n ↦ by
    ext z
    have hmap : (iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).map
        (algebraMap (RatFunc K) E) =
        (iteratedPreimagePoly d p q n t_Ft).map (algebraMap Ft E) := by
      rw [← hpoly_Ft n, Polynomial.map_map]; rfl
    rw [mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero h n (RatFunc.transcendental_X (K := K))),
      mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero h n ht_Ft),
      aeval_def, eval₂_eq_eval_map, aeval_def, eval₂_eq_eval_map, hmap]
  let T_Ft : PreimageTreeLabeling h ht_Ft E :=
    { levelEquiv := fun n ↦
        (T.levelEquiv n).trans (Equiv.subtypeEquivRight fun z ↦ by rw [hroot_Ft n])
      parent_levelEquiv := fun n v x ↦ Subtype.ext (by
        rw [coe_iteratedPreimageParent]
        exact congrArg Subtype.val (T.parent_levelEquiv n v x)) }
  have hgen_Ft : IntermediateField.adjoin Ft
      (⋃ n : ℕ, (iteratedPreimagePoly d p q n t_Ft).rootSet E) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hsub : IntermediateField.adjoin (RatFunc K)
        (⋃ n : ℕ, (iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).rootSet E) ≤
        { carrier := (IntermediateField.adjoin Ft
            (⋃ n : ℕ, (iteratedPreimagePoly d p q n t_Ft).rootSet E) : Set E)
          add_mem' := add_mem
          zero_mem' := zero_mem _
          mul_mem' := mul_mem
          one_mem' := one_mem _
          inv_mem' := fun {_} hx ↦ inv_mem hx
          algebraMap_mem' := fun r ↦ by
            have hr : algebraMap (RatFunc K) E r =
                algebraMap Ft E (algebraMap (RatFunc K) Ft r) := rfl
            rw [hr]
            exact IntermediateField.algebraMap_mem _ _ } :=
      IntermediateField.adjoin_le_iff.mpr fun y hy ↦ by
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
        exact IntermediateField.subset_adjoin Ft _
          (Set.mem_iUnion.mpr ⟨n, (hroot_Ft n) ▸ hn⟩)
    exact hsub (hgen ▸ IntermediateField.mem_top)
  have hhom : ∀ σ : E ≃ₐ[Ft] E,
      arborealGalHom T (Ft.fixingSubgroupEquiv.symm σ).1 = arborealGalHom T_Ft σ := fun σ ↦ by
    refine TreeAut.ext fun w ↦ ?_
    have h1 : TreeAut.levelHom w.length
          (arborealGalHom T (Ft.fixingSubgroupEquiv.symm σ).1) ⟨w, rfl⟩ =
        TreeAut.levelHom w.length (arborealGalHom T_Ft σ) ⟨w, rfl⟩ := by
      apply (T.levelEquiv w.length).injective
      apply Subtype.ext
      have hL := congrArg Subtype.val
        (levelHom_arborealGalHom T w.length (Ft.fixingSubgroupEquiv.symm σ).1 ⟨w, rfl⟩)
      have hR := congrArg Subtype.val (levelHom_arborealGalHom T_Ft w.length σ ⟨w, rfl⟩)
      have hT : (T_Ft.levelEquiv w.length (TreeAut.levelHom w.length (arborealGalHom T_Ft σ)
          ⟨w, rfl⟩) : E) =
          (T.levelEquiv w.length (TreeAut.levelHom w.length (arborealGalHom T_Ft σ)
            ⟨w, rfl⟩) : E) := rfl
      have hT0 : (T_Ft.levelEquiv w.length ⟨w, rfl⟩ : E) = (T.levelEquiv w.length ⟨w, rfl⟩ : E) :=
        rfl
      have hσ_eq : ((Ft.fixingSubgroupEquiv.symm σ).1 : E → E)
          (T.levelEquiv w.length ⟨w, rfl⟩ : E) = σ (T_Ft.levelEquiv w.length ⟨w, rfl⟩ : E) := by
        rw [hT0]; rfl
      exact hL.trans (hσ_eq.trans (hR.symm.trans hT))
    have h2 := congrArg List.Vector.toList h1
    exact (TreeAut.levelHom_toList w.length _ ⟨w, rfl⟩).symm.trans
      (h2.trans (TreeAut.levelHom_toList w.length _ ⟨w, rfl⟩))
  have hH_range : (arborealGalHom T_Ft).range = H := by
    ext g
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨(Ft.fixingSubgroupEquiv.symm σ).1, (Ft.fixingSubgroupEquiv.symm σ).2, hhom σ⟩
    · rintro ⟨σ, hσ, rfl⟩
      refine ⟨Ft.fixingSubgroupEquiv ⟨σ, hσ⟩, ?_⟩
      simpa using (hhom (Ft.fixingSubgroupEquiv ⟨σ, hσ⟩)).symm
  have hH_closed : IsClosed (H : Set (TreeAut (Fin d))) :=
    hH_range ▸ isClosed_range_arborealGalHom (by omega) T_Ft hgen_Ft
  refine le_antisymm hle fun g hg ↦ ?_
  have hg_cl : g ∈ H.topologicalClosure := by
    rw [TreeAut.mem_topologicalClosure_subgroup_iff]
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have h1 : TreeAut.truncHom 0 g = 1 := Subsingleton.elim _ _
      rw [h1]; exact Subgroup.one_mem _
    · have hmap_le : H.map (TreeAut.truncHom n) ≤ G.map (TreeAut.truncHom n) :=
        Subgroup.map_mono hle
      set Fn := iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)
      set Ln' := IntermediateField.extendScalars
        (preimageConstFunctionField_le_adjoin_rootSet hd h hW hn_pos (hsplit n))
      have hpair := isSplittingField_extendScalars_of_splits hd h hW hn_pos (hsplit n)
      have _ : IsSplittingField Ft Ln' (Fn.map (algebraMap (RatFunc K) Ft)) := hpair.1
      have _ : IsGalois Ft Ln' := hpair.2
      have _ : Normal Ft Ln' := hpair.2.to_normal
      have _ : FiniteDimensional Ft Ln' :=
        IsSplittingField.finiteDimensional Ln' (Fn.map (algebraMap (RatFunc K) Ft))
      let res : (E ≃ₐ[Ft] E) →* (Ln' ≃ₐ[Ft] Ln') := AlgEquiv.restrictNormalHom Ln'
      have hres_surj : Function.Surjective res := AlgEquiv.restrictNormalHom_surjective E
      let tr : (E ≃ₐ[Ft] E) →* TruncatedTreeAut (Fin d) n :=
        (TreeAut.truncHom n).comp (arborealGalHom T_Ft)
      have hker_eq : res.ker = tr.ker := by
        ext σ
        dsimp only [res]
        rw [AlgEquiv.ker_restrictNormalHom, IntermediateField.mem_fixingSubgroup_iff,
          MonoidHom.mem_ker]
        constructor
        · intro hfix
          apply TruncatedTreeAut.bottomHom_injective
          ext1 v
          apply (T_Ft.levelEquiv n).injective
          dsimp only [tr]
          rw [MonoidHom.comp_apply, TruncatedTreeAut.bottomHom_truncHom, levelHom_arborealGalHom,
            map_one, Equiv.Perm.one_apply]
          have hmem_Ln : (T_Ft.levelEquiv n v : E) ∈ Ln' :=
            IntermediateField.subset_adjoin (RatFunc K) _ ((hroot_Ft n).symm ▸
              (T_Ft.levelEquiv n v).2)
          exact Subtype.ext (hfix _ ⟨⟨_, hmem_Ln⟩, rfl⟩)
        · rintro htr1 _ ⟨⟨x, hx⟩, rfl⟩
          let σ₀ : E ≃ₐ[RatFunc K] E := σ.restrictScalars (RatFunc K)
          have heqF : IntermediateField.adjoin (RatFunc K) (Fn.rootSet E) ≤
              IntermediateField.fixedField (Subgroup.zpowers σ₀) := by
            refine IntermediateField.adjoin_le_iff.mpr fun y hy ↦ ?_
            change ∀ τ : Subgroup.zpowers σ₀, τ.1 y = y
            rintro ⟨τ, hτ⟩
            obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hτ
            have hfix_y : σ₀ y = y := by
              have hy' : y ∈ (iteratedPreimagePoly d p q n t_Ft).rootSet E :=
                (hroot_Ft n) ▸ hy
              obtain ⟨v, hv⟩ := (T_Ft.levelEquiv n).surjective ⟨y, hy'⟩
              have hbot := congrArg (fun u : TruncatedTreeAut (Fin d) n ↦
                TruncatedTreeAut.bottomHom u v) htr1
              dsimp only [tr] at hbot
              rw [MonoidHom.comp_apply, TruncatedTreeAut.bottomHom_truncHom, map_one,
                Equiv.Perm.one_apply] at hbot
              have hval := congrArg Subtype.val
                ((levelHom_arborealGalHom T_Ft n σ v).symm.trans
                  (congrArg (T_Ft.levelEquiv n) hbot))
              simpa [σ₀, congrArg Subtype.val hv] using hval
            have hpow_m : ∀ m : ℤ, (σ₀ ^ m) y = y := fun m ↦ by
              induction m using Int.induction_on with
              | zero => simp
              | succ m ih => rw [zpow_add_one, AlgEquiv.mul_apply, hfix_y, ih]
              | pred m ih =>
                have hinv : σ₀⁻¹ y = y :=
                  σ₀.injective (by
                    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, hfix_y])
                rw [zpow_sub_one, AlgEquiv.mul_apply, hinv, ih]
            exact hpow_m k
          exact (heqF hx) ⟨σ₀, Subgroup.mem_zpowers σ₀⟩
      have hcard_H : Nat.card (H.map (TreeAut.truncHom n)) = Module.finrank Ft Ln' := by
        have hrange : H.map (TreeAut.truncHom n) = tr.range := by
          rw [← hH_range]
          ext p
          simp [tr]
        rw [hrange]
        let e1 := QuotientGroup.quotientKerEquivRange tr
        let e2 := QuotientGroup.quotientKerEquivOfSurjective res hres_surj
        let e3 := QuotientGroup.quotientMulEquivOfEq hker_eq
        rw [← Nat.card_congr e1.toEquiv, ← Nat.card_congr e3.toEquiv, Nat.card_congr e2.toEquiv,
          IsGalois.card_aut_eq_finrank Ft Ln']
      have hcard_G : Nat.card (G.map (TreeAut.truncHom n)) =
          (Module.finrank Ft (IntermediateField.extendScalars
            (preimageConstFunctionField_le_adjoin_rootSet_one d p q E))) ^
            (∑ k ∈ Finset.range n, d ^ k) := by
        change Nat.card (TruncatedTreeAut.iteratedWreathSubgroup (Fin d) Q n) = _
        rw [TruncatedTreeAut.card_iteratedWreathSubgroup, Fintype.card_fin,
          card_preimageFirstLevelGalSubgroup hd h hW (hsplit 1) e₁]
      have hmap_eq : H.map (TreeAut.truncHom n) = G.map (TreeAut.truncHom n) := by
        have hfin : (G.map (TreeAut.truncHom n) : Set (TruncatedTreeAut (Fin d) n)).Finite :=
          Set.toFinite _
        exact SetLike.coe_injective (Set.eq_of_subset_of_ncard_le hmap_le (by
          change Nat.card ↥(G.map (TreeAut.truncHom n)) ≤ Nat.card ↥(H.map (TreeAut.truncHom n))
          rw [hcard_H, hcard_G]
          exact hpow n hn_pos) hfin)
      rw [hmap_eq]
      exact ⟨g, hg, rfl⟩
  have hcl_eq : (H.topologicalClosure : Set (TreeAut (Fin d))) = (H : Set (TreeAut (Fin d))) := by
    rw [Subgroup.topologicalClosure_coe, hH_closed.closure_eq]
  exact (Set.ext_iff.mp hcl_eq g).mp hg_cl

/-- **Exact arboreal wreath image for disjoint projective critical orbits over `RatFunc K`**:
for any field $K$ (arbitrary characteristic), any rational map pair $(p, q)$ of degree $d \ge 1$
with $W(p, q) \ne 0$ and pairwise disjoint injective projective critical orbits on
$\mathbb{P}^1(\overline{K})$, along `Polynomial.coherentPreimageTreeLabeling` the image of
`Ft.fixingSubgroup` equals `TreeAut.iteratedWreathSubgroup (Fin d) Q`. -/
theorem range_fixingSubgroup_arborealGalHom_of_disjoint_critOrbits
    {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra (RatFunc K) E]
    [IsScalarTower K (RatFunc K) E]
    {d : ℕ} (hd : 1 ≤ d) {p q : K[X]} (h : IsRationalMapPair d p q) (hW : wronskian p q ≠ 0)
    (hdisj : ∀ a ∈ criticalPointsP1 d p q (AlgebraicClosure K),
      ∀ b ∈ criticalPointsP1 d p q (AlgebraicClosure K),
      ∀ m n : ℕ, (evalP1 (AlgebraicClosure K) d p q)^[m] a =
        (evalP1 (AlgebraicClosure K) d p q)^[n] b ↔ m = n ∧ a = b)
    (hsplit : ∀ n : ℕ, ((iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits)
    (hgen : IntermediateField.adjoin (RatFunc K)
      (⋃ n : ℕ, (iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).rootSet E) = ⊤)
    (e₁ : Fin d ≃ (iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet E) :
    (preimageConstFunctionField d p q E).fixingSubgroup.map
        (arborealGalHom (coherentPreimageTreeLabeling hd h hW hsplit e₁)) =
      TreeAut.iteratedWreathSubgroup (Fin d) (preimageFirstLevelGalSubgroup d p q e₁) :=
  fixingSubgroup_map_arborealGalHom_eq_iteratedWreathSubgroup_of_le_and_pow_le hd h hW hsplit hgen
    e₁ fun _ hn ↦ pow_sum_finrank_le_finrank_of_disjoint_critOrbits hd h hW hdisj hn (hsplit _)

/-- **Full Juul–Tucker wreath isomorphism over `RatFunc K`** for any splitting extension $E$
generated by $\bigcup_{n \ge 0} f^{-n}(t)$ and any chosen level-$1$ root bijection `e₁`. -/
theorem exists_preimageTreeLabeling_wreath_of_disjoint_critOrbits
    {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra (RatFunc K) E]
    [IsScalarTower K (RatFunc K) E]
    {d : ℕ} (hd : 1 ≤ d) {p q : K[X]} (h : IsRationalMapPair d p q) (hW : wronskian p q ≠ 0)
    (hdisj : ∀ a ∈ criticalPointsP1 d p q (AlgebraicClosure K),
      ∀ b ∈ criticalPointsP1 d p q (AlgebraicClosure K),
      ∀ m n : ℕ, (evalP1 (AlgebraicClosure K) d p q)^[m] a =
        (evalP1 (AlgebraicClosure K) d p q)^[n] b ↔ m = n ∧ a = b)
    (hsplit : ∀ n : ℕ, ((iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits)
    (hgen : IntermediateField.adjoin (RatFunc K)
      (⋃ n : ℕ, (iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).rootSet E) = ⊤)
    (e₁ : Fin d ≃ (iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet E) :
    let Ft := preimageConstFunctionField d p q E
    let L1' :=
      IntermediateField.extendScalars (preimageConstFunctionField_le_adjoin_rootSet_one d p q E)
    ∃ (T : PreimageTreeLabeling h (RatFunc.transcendental_X (K := K)) E)
      (Q : Subgroup (Equiv.Perm (Fin d))),
      (∀ i : Fin d, T.levelEquiv 1 ⟨[i], List.length_singleton⟩ = e₁ i) ∧
      Nonempty ((L1' ≃ₐ[Ft] L1') ≃* Q) ∧
      Ft.fixingSubgroup.map (arborealGalHom T) = TreeAut.iteratedWreathSubgroup (Fin d) Q ∧
      Nonempty ((E ≃ₐ[Ft] E) ≃* TreeAut.iteratedWreathSubgroup (Fin d) Q) := by
  intro Ft L1'
  have _ : Normal (RatFunc K) E :=
    normal_of_adjoin_iUnion_iteratedPreimagePoly_eq_top p q RatFunc.X hsplit hgen
  have hrange := range_fixingSubgroup_arborealGalHom_of_disjoint_critOrbits hd h hW hdisj hsplit
    hgen e₁
  refine ⟨coherentPreimageTreeLabeling hd h hW hsplit e₁, preimageFirstLevelGalSubgroup d p q e₁,
    fun i ↦ coherentPreimageTreeLabeling_levelOne hd h hW hsplit e₁ i,
    ⟨preimageFirstLevelGalEquiv hd h hW (hsplit 1) e₁⟩, hrange, ⟨?_⟩⟩
  exact (Ft.fixingSubgroupEquiv.symm).trans <|
    (Subgroup.equivMapOfInjective Ft.fixingSubgroup
      (arborealGalHom (coherentPreimageTreeLabeling hd h hW hsplit e₁))
      (arborealGalHom_injective _ hgen)).trans (MulEquiv.subgroupCongr hrange)

/-- **`iteratedPreimageField` specialization** of the disjoint projective critical-orbit wreath
theorem for a rational map pair $(p, q)$ over any field $K$. -/
theorem exists_iteratedPreimageField_wreath_of_disjoint_critOrbits
    {K : Type*} [Field K] {d : ℕ} (hd : 1 ≤ d) {p q : K[X]} (h : IsRationalMapPair d p q)
    (hW : wronskian p q ≠ 0)
    (hdisj : ∀ a ∈ criticalPointsP1 d p q (AlgebraicClosure K),
      ∀ b ∈ criticalPointsP1 d p q (AlgebraicClosure K),
      ∀ m n : ℕ, (evalP1 (AlgebraicClosure K) d p q)^[m] a =
        (evalP1 (AlgebraicClosure K) d p q)^[n] b ↔ m = n ∧ a = b) :
    let E : IntermediateField (RatFunc K) (AlgebraicClosure (RatFunc K)) :=
      iteratedPreimageField d p q (RatFunc.X : RatFunc K)
    let Ft := preimageConstFunctionField d p q E
    let L1' :=
      IntermediateField.extendScalars (preimageConstFunctionField_le_adjoin_rootSet_one d p q E)
    ∃ (T : PreimageTreeLabeling h (RatFunc.transcendental_X (K := K)) E)
      (Q : Subgroup (Equiv.Perm (Fin d))),
      Nonempty ((L1' ≃ₐ[Ft] L1') ≃* Q) ∧
      Ft.fixingSubgroup.map (arborealGalHom T) = TreeAut.iteratedWreathSubgroup (Fin d) Q ∧
      Nonempty ((E ≃ₐ[Ft] E) ≃* TreeAut.iteratedWreathSubgroup (Fin d) Q) := by
  classical
  intro E Ft L1'
  have hsplit : ∀ n : ℕ, ((iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits :=
    splits_iteratedPreimagePoly_iteratedPreimageField d p q (RatFunc.X : RatFunc K)
  have hgen : IntermediateField.adjoin (RatFunc K)
      (⋃ n : ℕ, (iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).rootSet E) = ⊤ :=
    adjoin_iUnion_rootSet_iteratedPreimageField_eq_top d p q (RatFunc.X : RatFunc K)
  have hsep1 := separable_iteratedPreimagePoly_of_wronskian_ne_zero hd h hW 1
    (RatFunc.transcendental_X (K := K))
  have hcard : Nat.card ((iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet E) = d := by
    rw [card_rootSet_iteratedPreimagePoly h 1 RatFunc.transcendental_X hsep1 (hsplit 1), pow_one]
  let _ : Fintype ((iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet E) :=
    Polynomial.rootSetFintype _ E
  let e₁ : Fin d ≃ (iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet E :=
    (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, hcard])).symm
  obtain ⟨T, Q, _, hQeq, hrange, heq⟩ :=
    exists_preimageTreeLabeling_wreath_of_disjoint_critOrbits hd h hW hdisj hsplit hgen e₁
  exact ⟨T, Q, hQeq, hrange, heq⟩

end SqueezeAndRatFunc

/-! ### 2. Transport to Arbitrary Purely Transcendental Extensions $L = K(t)$ and `RatFunc` -/

section TranscendentalTransport

private lemma transport_adjoin_eq_top_wreath
    {K L E : Type*} [Field K] [Field L] [Algebra K L] [Field E] [Algebra K E] [Algebra L E]
    [IsScalarTower K L E]
    {d : ℕ} (hd : 1 ≤ d) {p q : K[X]} (h : IsRationalMapPair d p q) (hW : wronskian p q ≠ 0)
    {t : L} (ht : Transcendental K t) (htop : IntermediateField.adjoin K ({t} : Set L) = ⊤)
    (hsplit : ∀ n : ℕ, ((iteratedPreimagePoly d p q n t).map (algebraMap L E)).Splits)
    (hgen : IntermediateField.adjoin L
      (⋃ n : ℕ, (iteratedPreimagePoly d p q n t).rootSet E) = ⊤)
    (e₁ : Fin d ≃ (iteratedPreimagePoly d p q 1 t).rootSet E)
    (hrange_rf : ∀ [Algebra (RatFunc K) E] [IsScalarTower K (RatFunc K) E]
      (hsplit_rf : ∀ n : ℕ, ((iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).map
        (algebraMap (RatFunc K) E)).Splits)
      (_hgen_rf : IntermediateField.adjoin (RatFunc K)
        (⋃ n : ℕ, (iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).rootSet E) = ⊤)
      (e₁_rf : Fin d ≃ (iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet E),
      (preimageConstFunctionField d p q E).fixingSubgroup.map
          (arborealGalHom (coherentPreimageTreeLabeling hd h hW hsplit_rf e₁_rf)) =
        TreeAut.iteratedWreathSubgroup (Fin d) (preimageFirstLevelGalSubgroup d p q e₁_rf)) :
    let Ft : IntermediateField L E := IntermediateField.adjoin L
      {x : E | x ∈ IntermediateField.adjoin L ((iteratedPreimagePoly d p q 1 t).rootSet E) ∧
        IsAlgebraic K x}
    let L1' := IntermediateField.extendScalars
      (show Ft ≤ IntermediateField.adjoin L ((iteratedPreimagePoly d p q 1 t).rootSet E) from
        IntermediateField.adjoin_le_iff.mpr fun _ hx ↦ hx.1)
    ∃ (T : PreimageTreeLabeling h ht E) (Q : Subgroup (Equiv.Perm (Fin d))),
      (∀ i : Fin d, T.levelEquiv 1 ⟨[i], List.length_singleton⟩ = e₁ i) ∧
      Nonempty ((L1' ≃ₐ[Ft] L1') ≃* Q) ∧
      Ft.fixingSubgroup.map (arborealGalHom T) = TreeAut.iteratedWreathSubgroup (Fin d) Q ∧
      Nonempty ((E ≃ₐ[Ft] E) ≃* TreeAut.iteratedWreathSubgroup (Fin d) Q) := by
  intro Ft L1'
  let F_const : Set E :=
    {x : E | x ∈ IntermediateField.adjoin L ((iteratedPreimagePoly d p q 1 t).rootSet E) ∧
      IsAlgebraic K x}
  let hle : Ft ≤ IntermediateField.adjoin L ((iteratedPreimagePoly d p q 1 t).rootSet E) :=
    IntermediateField.adjoin_le_iff.mpr fun _ hx ↦ hx.1
  let eL : RatFunc K ≃ₐ[K] L :=
    (RatFunc.algEquivOfTranscendental t ht).trans
      ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv)
  have heL_X : eL (RatFunc.X : RatFunc K) = t := by
    change ((RatFunc.algEquivOfTranscendental t ht RatFunc.X :
      IntermediateField.adjoin K ({t} : Set L)) : L) = t
    exact RatFunc.algEquivOfTranscendental_X t ht
  let _ : Algebra (RatFunc K) E := ((algebraMap L E).comp eL.toRingHom).toAlgebra
  have _ : IsScalarTower K (RatFunc K) E := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change algebraMap K E a = algebraMap L E (eL (algebraMap K (RatFunc K) a))
    rw [eL.commutes a, IsScalarTower.algebraMap_apply K L E]
  have hpoly_map : ∀ n : ℕ,
      (iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).map eL.toRingHom =
        iteratedPreimagePoly d p q n t := fun n ↦ by
    have hcomp : eL.toRingHom.comp (algebraMap K (RatFunc K)) = algebraMap K L :=
      RingHom.ext fun a ↦ eL.commutes a
    rw [iteratedPreimagePoly_def, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_map, Polynomial.map_map, hcomp,
      show (eL.toRingHom : RatFunc K →+* L) RatFunc.X = t from heL_X,
      iteratedPreimagePoly_def]
  have hroot_eq : ∀ n : ℕ,
      (iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).rootSet E =
        (iteratedPreimagePoly d p q n t).rootSet E := fun n ↦ by
    ext z
    have hmapE : (iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).map
        (algebraMap (RatFunc K) E) =
        (iteratedPreimagePoly d p q n t).map (algebraMap L E) := by
      rw [← hpoly_map n, Polynomial.map_map]; rfl
    rw [mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero h n (RatFunc.transcendental_X (K := K))),
      mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero h n ht),
      aeval_def, eval₂_eq_eval_map, aeval_def, eval₂_eq_eval_map, hmapE]
  have hadjoin_eq : ∀ S : Set E,
      (IntermediateField.adjoin (RatFunc K) S : Set E) = (IntermediateField.adjoin L S : Set E) :=
    fun S ↦ by
      apply le_antisymm
      · intro x hx
        let M : IntermediateField (RatFunc K) E :=
          { carrier := (IntermediateField.adjoin L S : Set E)
            add_mem' := add_mem
            zero_mem' := zero_mem _
            mul_mem' := mul_mem
            one_mem' := one_mem _
            inv_mem' := fun {_} h0 ↦ inv_mem h0
            algebraMap_mem' := fun r ↦ by
              change algebraMap L E (eL r) ∈ IntermediateField.adjoin L S
              exact IntermediateField.algebraMap_mem _ _ }
        exact (IntermediateField.adjoin_le_iff.mpr fun y hy ↦
          IntermediateField.subset_adjoin L S hy :
          IntermediateField.adjoin (RatFunc K) S ≤ M) hx
      · intro x hx
        let M : IntermediateField L E :=
          { carrier := (IntermediateField.adjoin (RatFunc K) S : Set E)
            add_mem' := add_mem
            zero_mem' := zero_mem _
            mul_mem' := mul_mem
            one_mem' := one_mem _
            inv_mem' := fun {_} h0 ↦ inv_mem h0
            algebraMap_mem' := fun y ↦ by
              have hy : algebraMap L E y = algebraMap (RatFunc K) E (eL.symm y) := by
                change algebraMap L E y = algebraMap L E (eL (eL.symm y))
                rw [eL.apply_symm_apply]
              rw [hy]
              exact IntermediateField.algebraMap_mem _ _ }
        exact (IntermediateField.adjoin_le_iff.mpr fun y hy ↦
          IntermediateField.subset_adjoin (RatFunc K) S hy :
          IntermediateField.adjoin L S ≤ M) hx
  have hsplit_rf : ∀ n : ℕ, ((iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits := fun n ↦ by
    have hmapE : (iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).map
        (algebraMap (RatFunc K) E) =
        (iteratedPreimagePoly d p q n t).map (algebraMap L E) := by
      rw [← hpoly_map n, Polynomial.map_map]; rfl
    exact hmapE.symm ▸ hsplit n
  have hgen_rf : IntermediateField.adjoin (RatFunc K)
      (⋃ n : ℕ, (iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).rootSet E) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hsub : IntermediateField.adjoin L
        (⋃ n : ℕ, (iteratedPreimagePoly d p q n t).rootSet E) ≤
        { carrier := (IntermediateField.adjoin (RatFunc K)
            (⋃ n : ℕ, (iteratedPreimagePoly d p q n
              (RatFunc.X : RatFunc K)).rootSet E) : Set E)
          add_mem' := add_mem
          zero_mem' := zero_mem _
          mul_mem' := mul_mem
          one_mem' := one_mem _
          inv_mem' := fun {_} hx ↦ inv_mem hx
          algebraMap_mem' := fun y ↦ by
            have hy : algebraMap L E y = algebraMap (RatFunc K) E (eL.symm y) := by
              change algebraMap L E y = algebraMap L E (eL (eL.symm y))
              rw [eL.apply_symm_apply]
            rw [hy]
            exact IntermediateField.algebraMap_mem _ _ } :=
      IntermediateField.adjoin_le_iff.mpr fun y hy ↦ by
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
        exact IntermediateField.subset_adjoin (RatFunc K) _
          (Set.mem_iUnion.mpr ⟨n, (hroot_eq n).symm ▸ hn⟩)
    exact hsub (hgen ▸ IntermediateField.mem_top)
  let e₁_rf : Fin d ≃ (iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet E :=
    e₁.trans (Equiv.subtypeEquivRight fun z ↦ by rw [hroot_eq 1])
  set T_rf := coherentPreimageTreeLabeling hd h hW hsplit_rf e₁_rf
  set Ft_rf := preimageConstFunctionField d p q E
  set Q := preimageFirstLevelGalSubgroup d p q e₁_rf
  have hrange_rf_eq := hrange_rf hsplit_rf hgen_rf e₁_rf
  have hk0_car : (preimageConstField d p q E : Set E) = F_const := by
    ext x
    have hL1_car := hadjoin_eq ((iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet E)
    rw [SetLike.mem_coe, mem_preimageConstField_iff, Set.mem_ofPred_eq, ← hroot_eq 1,
      ← SetLike.mem_coe, hL1_car, SetLike.mem_coe]
  have hFt_car : (Ft_rf : Set E) = (Ft : Set E) := by
    change (IntermediateField.adjoin (RatFunc K) (preimageConstField d p q E : Set E) : Set E) =
      (IntermediateField.adjoin L F_const : Set E)
    rw [hk0_car, hadjoin_eq]
  have hL1_car :
      (IntermediateField.extendScalars
        (preimageConstFunctionField_le_adjoin_rootSet_one d p q E) : Set E) = (L1' : Set E) := by
    change (IntermediateField.adjoin (RatFunc K)
      ((iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet E) : Set E) =
      (IntermediateField.adjoin L ((iteratedPreimagePoly d p q 1 t).rootSet E) : Set E)
    rw [hroot_eq 1, hadjoin_eq]
  let T : PreimageTreeLabeling h ht E :=
    { levelEquiv := fun n ↦
        (T_rf.levelEquiv n).trans (Equiv.subtypeEquivRight fun z ↦ by rw [hroot_eq n])
      parent_levelEquiv := fun n v x ↦ Subtype.ext (by
        rw [coe_iteratedPreimageParent]
        exact congrArg Subtype.val (T_rf.parent_levelEquiv n v x)) }
  have hT_one : ∀ i : Fin d, T.levelEquiv 1 ⟨[i], List.length_singleton⟩ = e₁ i := fun i ↦ by
    apply Subtype.ext
    have h0 := congrArg Subtype.val
      (coherentPreimageTreeLabeling_levelOne hd h hW hsplit_rf e₁_rf i)
    exact h0
  have _ : Normal (RatFunc K) E :=
    normal_of_adjoin_iUnion_iteratedPreimagePoly_eq_top p q RatFunc.X hsplit_rf hgen_rf
  let L1_rf' := IntermediateField.extendScalars
    (preimageConstFunctionField_le_adjoin_rootSet_one d p q E)
  let eL1_aut : (L1' ≃ₐ[Ft] L1') ≃* (L1_rf' ≃ₐ[Ft_rf] L1_rf') :=
    { toFun := fun τ ↦
        { toFun := fun x ↦ ⟨(τ ⟨x.1, (Set.ext_iff.mp hL1_car x.1).mp x.2⟩ : E),
            (Set.ext_iff.mp hL1_car _).mpr (τ ⟨x.1, _⟩).2⟩
          invFun := fun x ↦ ⟨(τ.symm ⟨x.1, (Set.ext_iff.mp hL1_car x.1).mp x.2⟩ : E),
            (Set.ext_iff.mp hL1_car _).mpr (τ.symm ⟨x.1, _⟩).2⟩
          left_inv := fun x ↦ Subtype.ext (by
            change (τ.symm (τ ⟨x.1, _⟩) : E) = x.1; simp)
          right_inv := fun x ↦ Subtype.ext (by
            change (τ (τ.symm ⟨x.1, _⟩) : E) = x.1; simp)
          map_mul' := fun x y ↦ Subtype.ext (by
            have hm : (⟨(x * y).1, (Set.ext_iff.mp hL1_car (x * y).1).mp (x * y).2⟩ : L1') =
                ⟨x.1, (Set.ext_iff.mp hL1_car x.1).mp x.2⟩ *
                ⟨y.1, (Set.ext_iff.mp hL1_car y.1).mp y.2⟩ := Subtype.ext rfl
            change (τ ⟨(x * y).1, _⟩ : E) = (τ ⟨x.1, _⟩ : E) * (τ ⟨y.1, _⟩ : E)
            rw [hm, map_mul]; rfl)
          map_add' := fun x y ↦ Subtype.ext (by
            have ha : (⟨(x + y).1, (Set.ext_iff.mp hL1_car (x + y).1).mp (x + y).2⟩ : L1') =
                ⟨x.1, (Set.ext_iff.mp hL1_car x.1).mp x.2⟩ +
                ⟨y.1, (Set.ext_iff.mp hL1_car y.1).mp y.2⟩ := Subtype.ext rfl
            change (τ ⟨(x + y).1, _⟩ : E) = (τ ⟨x.1, _⟩ : E) + (τ ⟨y.1, _⟩ : E)
            rw [ha, map_add]; rfl)
          commutes' := fun c ↦ Subtype.ext (by
            have hc := congrArg Subtype.val (τ.commutes ⟨c.1, (Set.ext_iff.mp hFt_car c.1).mp c.2⟩)
            exact hc) }
      invFun := fun τ ↦
        { toFun := fun x ↦ ⟨(τ ⟨x.1, (Set.ext_iff.mp hL1_car x.1).mpr x.2⟩ : E),
            (Set.ext_iff.mp hL1_car _).mp (τ ⟨x.1, _⟩).2⟩
          invFun := fun x ↦ ⟨(τ.symm ⟨x.1, (Set.ext_iff.mp hL1_car x.1).mpr x.2⟩ : E),
            (Set.ext_iff.mp hL1_car _).mp (τ.symm ⟨x.1, _⟩).2⟩
          left_inv := fun x ↦ Subtype.ext (by
            change (τ.symm (τ ⟨x.1, _⟩) : E) = x.1; simp)
          right_inv := fun x ↦ Subtype.ext (by
            change (τ (τ.symm ⟨x.1, _⟩) : E) = x.1; simp)
          map_mul' := fun x y ↦ Subtype.ext (by
            have hm :
                (⟨(x * y).1, (Set.ext_iff.mp hL1_car (x * y).1).mpr (x * y).2⟩ : L1_rf') =
                ⟨x.1, (Set.ext_iff.mp hL1_car x.1).mpr x.2⟩ *
                ⟨y.1, (Set.ext_iff.mp hL1_car y.1).mpr y.2⟩ := Subtype.ext rfl
            change (τ ⟨(x * y).1, _⟩ : E) = (τ ⟨x.1, _⟩ : E) * (τ ⟨y.1, _⟩ : E)
            rw [hm, map_mul]; rfl)
          map_add' := fun x y ↦ Subtype.ext (by
            have ha :
                (⟨(x + y).1, (Set.ext_iff.mp hL1_car (x + y).1).mpr (x + y).2⟩ : L1_rf') =
                ⟨x.1, (Set.ext_iff.mp hL1_car x.1).mpr x.2⟩ +
                ⟨y.1, (Set.ext_iff.mp hL1_car y.1).mpr y.2⟩ := Subtype.ext rfl
            change (τ ⟨(x + y).1, _⟩ : E) = (τ ⟨x.1, _⟩ : E) + (τ ⟨y.1, _⟩ : E)
            rw [ha, map_add]; rfl)
          commutes' := fun c ↦ Subtype.ext (by
            have hc := congrArg Subtype.val (τ.commutes ⟨c.1, (Set.ext_iff.mp hFt_car c.1).mpr c.2⟩)
            exact hc) }
      left_inv := fun τ ↦ AlgEquiv.ext fun x ↦ Subtype.ext rfl
      right_inv := fun τ ↦ AlgEquiv.ext fun x ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ AlgEquiv.ext fun _ ↦ Subtype.ext rfl }
  have hQ_equiv : (L1' ≃ₐ[Ft] L1') ≃* Q :=
    eL1_aut.trans (preimageFirstLevelGalEquiv hd h hW (hsplit_rf 1) e₁_rf)
  have hhom_eq : ∀ (σ : E ≃ₐ[L] E) (σ' : E ≃ₐ[RatFunc K] E),
      (∀ x : E, σ x = σ' x) → arborealGalHom T σ = arborealGalHom T_rf σ' := fun σ σ' hσ ↦ by
    refine TreeAut.ext fun w ↦ ?_
    have h1 : TreeAut.levelHom w.length (arborealGalHom T σ) ⟨w, rfl⟩ =
        TreeAut.levelHom w.length (arborealGalHom T_rf σ') ⟨w, rfl⟩ := by
      apply (T_rf.levelEquiv w.length).injective
      apply Subtype.ext
      have hL := congrArg Subtype.val (levelHom_arborealGalHom T w.length σ ⟨w, rfl⟩)
      have hR := congrArg Subtype.val (levelHom_arborealGalHom T_rf w.length σ' ⟨w, rfl⟩)
      exact hL.trans ((hσ _).trans hR.symm)
    have h2 := congrArg List.Vector.toList h1
    exact (TreeAut.levelHom_toList w.length _ ⟨w, rfl⟩).symm.trans
      (h2.trans (TreeAut.levelHom_toList w.length _ ⟨w, rfl⟩))
  have hrange : Ft.fixingSubgroup.map (arborealGalHom T) =
      TreeAut.iteratedWreathSubgroup (Fin d) Q := by
    rw [← hrange_rf_eq]
    ext g
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      let σ' : E ≃ₐ[RatFunc K] E :=
        { σ.toRingEquiv with
          commutes' := fun r ↦ by
            change σ (algebraMap L E (eL r)) = algebraMap L E (eL r)
            exact σ.commutes (eL r) }
      have hσ' : σ' ∈ Ft_rf.fixingSubgroup := fun x ↦ by
        change σ x.1 = x.1
        exact hσ ⟨x.1, (Set.ext_iff.mp hFt_car x.1).mp x.2⟩
      exact ⟨σ', hσ', (hhom_eq σ σ' fun _ ↦ rfl).symm⟩
    · rintro ⟨σ', hσ', rfl⟩
      let σ : E ≃ₐ[L] E :=
        { σ'.toRingEquiv with
          commutes' := fun y ↦ by
            have hy : algebraMap L E y = algebraMap (RatFunc K) E (eL.symm y) := by
              change algebraMap L E y = algebraMap L E (eL (eL.symm y))
              rw [eL.apply_symm_apply]
            rw [hy]
            exact σ'.commutes (eL.symm y) }
      have hσ : σ ∈ Ft.fixingSubgroup := fun x ↦ by
        change σ' x.1 = x.1
        exact hσ' ⟨x.1, (Set.ext_iff.mp hFt_car x.1).mpr x.2⟩
      exact ⟨σ, hσ, hhom_eq σ σ' fun _ ↦ rfl⟩
  have hinj_T : Function.Injective (arborealGalHom T) := arborealGalHom_injective T hgen
  have heq : (E ≃ₐ[Ft] E) ≃* TreeAut.iteratedWreathSubgroup (Fin d) Q :=
    (Ft.fixingSubgroupEquiv.symm).trans <|
      (Subgroup.equivMapOfInjective Ft.fixingSubgroup (arborealGalHom T) hinj_T).trans
        (MulEquiv.subgroupCongr hrange)
  exact ⟨T, Q, hT_one, ⟨hQ_equiv⟩, hrange, ⟨heq⟩⟩

/-- **General $L = K(t)$ Juul–Tucker wreath theorem** for a rational map pair $(p, q)$ of degree
$d \ge 1$ with $W(p, q) \ne 0$ and disjoint projective critical orbits over any field $K$. -/
theorem exists_wreath_of_adjoin_eq_top_of_disjoint_critOrbits
    {K L E : Type*} [Field K] [Field L] [Algebra K L] [Field E] [Algebra K E] [Algebra L E]
    [IsScalarTower K L E]
    {d : ℕ} (hd : 1 ≤ d) {p q : K[X]} (h : IsRationalMapPair d p q) (hW : wronskian p q ≠ 0)
    (hdisj : ∀ a ∈ criticalPointsP1 d p q (AlgebraicClosure K),
      ∀ b ∈ criticalPointsP1 d p q (AlgebraicClosure K),
      ∀ m n : ℕ, (evalP1 (AlgebraicClosure K) d p q)^[m] a =
        (evalP1 (AlgebraicClosure K) d p q)^[n] b ↔ m = n ∧ a = b)
    {t : L} (ht : Transcendental K t) (htop : IntermediateField.adjoin K ({t} : Set L) = ⊤)
    (hsplit : ∀ n : ℕ, ((iteratedPreimagePoly d p q n t).map (algebraMap L E)).Splits)
    (hgen : IntermediateField.adjoin L
      (⋃ n : ℕ, (iteratedPreimagePoly d p q n t).rootSet E) = ⊤)
    (e₁ : Fin d ≃ (iteratedPreimagePoly d p q 1 t).rootSet E) :
    let F_const : Set E :=
      {x : E | x ∈ IntermediateField.adjoin L ((iteratedPreimagePoly d p q 1 t).rootSet E) ∧
        IsAlgebraic K x}
    let Ft : IntermediateField L E := IntermediateField.adjoin L F_const
    let hle : Ft ≤ IntermediateField.adjoin L ((iteratedPreimagePoly d p q 1 t).rootSet E) :=
      IntermediateField.adjoin_le_iff.mpr fun _ hx ↦ hx.1
    let L1' := IntermediateField.extendScalars hle
    ∃ (T : PreimageTreeLabeling h ht E) (Q : Subgroup (Equiv.Perm (Fin d))),
      (∀ i : Fin d, T.levelEquiv 1 ⟨[i], List.length_singleton⟩ = e₁ i) ∧
      Nonempty ((L1' ≃ₐ[Ft] L1') ≃* Q) ∧
      Ft.fixingSubgroup.map (arborealGalHom T) = TreeAut.iteratedWreathSubgroup (Fin d) Q ∧
      Nonempty ((E ≃ₐ[Ft] E) ≃* TreeAut.iteratedWreathSubgroup (Fin d) Q) :=
  transport_adjoin_eq_top_wreath hd h hW ht htop hsplit hgen e₁ fun hsplit_rf hgen_rf e₁_rf ↦
    range_fixingSubgroup_arborealGalHom_of_disjoint_critOrbits hd h hW hdisj hsplit_rf hgen_rf
      e₁_rf

end TranscendentalTransport

end Polynomial

namespace RatFunc

section RationalFunctionWreath

/-- **Juul–Tucker rational-function wreath theorem over `RatFunc K`**: for any field $K$ and
rational function $f \in K(X)$ of formal degree $d \ge 2$ with $f' \ne 0$ whose projective critical
orbits on $\mathbb{P}^1(\overline{K})$ are pairwise disjoint and injective, over any splitting
extension $E / \mathrm{RatFunc}\,K$ generated by all iterated preimages of $t$,
$\mathrm{Aut}_{F(t)}(E) \simeq W_{\mathcal{Q}}$ where $F = L_1 \cap \overline{K}$ and
$\mathcal{Q} \simeq \mathrm{Gal}(L_1 / F(t))$. -/
theorem exists_wreath_of_disjoint_critOrbits
    {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra (RatFunc K) E]
    [IsScalarTower K (RatFunc K) E]
    (f : RatFunc K) (hf_deg : 2 ≤ f.formalDegree) (hf_deriv : f.deriv ≠ 0)
    (hdisj : ∀ a ∈ f.criticalPointsP1 (AlgebraicClosure K),
      ∀ b ∈ f.criticalPointsP1 (AlgebraicClosure K),
      ∀ m n : ℕ, (f.evalOnP1 (AlgebraicClosure K))^[m] a =
        (f.evalOnP1 (AlgebraicClosure K))^[n] b ↔ m = n ∧ a = b)
    (hsplit : ∀ n : ℕ,
      ((Polynomial.iteratedPreimagePoly f.formalDegree f.num f.denom n
        (RatFunc.X : RatFunc K)).map (algebraMap (RatFunc K) E)).Splits)
    (hgen : IntermediateField.adjoin (RatFunc K)
      (⋃ n : ℕ, (Polynomial.iteratedPreimagePoly f.formalDegree f.num f.denom n
        (RatFunc.X : RatFunc K)).rootSet E) = ⊤)
    (e₁ : Fin f.formalDegree ≃
      (Polynomial.iteratedPreimagePoly f.formalDegree f.num f.denom 1
        (RatFunc.X : RatFunc K)).rootSet E) :
    let Ft := Polynomial.preimageConstFunctionField f.formalDegree f.num f.denom E
    let L1' := IntermediateField.extendScalars
      (Polynomial.preimageConstFunctionField_le_adjoin_rootSet_one f.formalDegree f.num f.denom E)
    ∃ (T : Polynomial.PreimageTreeLabeling f.isRationalMapPair_formalDegree
        (RatFunc.transcendental_X (K := K)) E)
      (Q : Subgroup (Equiv.Perm (Fin f.formalDegree))),
      (∀ i : Fin f.formalDegree, T.levelEquiv 1 ⟨[i], List.length_singleton⟩ = e₁ i) ∧
      Nonempty ((L1' ≃ₐ[Ft] L1') ≃* Q) ∧
      Ft.fixingSubgroup.map (Polynomial.arborealGalHom T) =
        TreeAut.iteratedWreathSubgroup (Fin f.formalDegree) Q ∧
      Nonempty ((E ≃ₐ[Ft] E) ≃* TreeAut.iteratedWreathSubgroup (Fin f.formalDegree) Q) :=
  Polynomial.exists_preimageTreeLabeling_wreath_of_disjoint_critOrbits (by omega)
    f.isRationalMapPair_formalDegree ((RatFunc.deriv_ne_zero_iff_wronskian_ne_zero f).mp hf_deriv)
    hdisj hsplit hgen e₁

/-- **Juul–Tucker rational-function wreath theorem over arbitrary $L = K(t)$**: for any field $K$,
any rational function $f \in K(X)$ of formal degree $d \ge 2$ with $f' \ne 0$ and disjoint
injective projective critical orbits, any purely transcendental extension $L = K(t)$, and any
splitting extension $E / L$ generated by $\bigcup_{n \ge 0} f^{-n}(t)$,
$\mathrm{Aut}_{F(t)}(E) \simeq W_{\mathcal{Q}}$. -/
theorem exists_wreath_of_adjoin_eq_top_of_disjoint_critOrbits
    {K L E : Type*} [Field K] [Field L] [Algebra K L] [Field E] [Algebra K E] [Algebra L E]
    [IsScalarTower K L E]
    (f : RatFunc K) (hf_deg : 2 ≤ f.formalDegree) (hf_deriv : f.deriv ≠ 0)
    (hdisj : ∀ a ∈ f.criticalPointsP1 (AlgebraicClosure K),
      ∀ b ∈ f.criticalPointsP1 (AlgebraicClosure K),
      ∀ m n : ℕ, (f.evalOnP1 (AlgebraicClosure K))^[m] a =
        (f.evalOnP1 (AlgebraicClosure K))^[n] b ↔ m = n ∧ a = b)
    {t : L} (ht : Transcendental K t) (htop : IntermediateField.adjoin K ({t} : Set L) = ⊤)
    (hsplit : ∀ n : ℕ, ((Polynomial.iteratedPreimagePoly f.formalDegree f.num f.denom n t).map
      (algebraMap L E)).Splits)
    (hgen : IntermediateField.adjoin L
      (⋃ n : ℕ, (Polynomial.iteratedPreimagePoly f.formalDegree f.num f.denom n t).rootSet E) = ⊤)
    (e₁ : Fin f.formalDegree ≃
      (Polynomial.iteratedPreimagePoly f.formalDegree f.num f.denom 1 t).rootSet E) :
    let F_const : Set E :=
      {x : E | x ∈ IntermediateField.adjoin L
          ((Polynomial.iteratedPreimagePoly f.formalDegree f.num f.denom 1 t).rootSet E) ∧
        IsAlgebraic K x}
    let Ft : IntermediateField L E := IntermediateField.adjoin L F_const
    let hle : Ft ≤ IntermediateField.adjoin L
        ((Polynomial.iteratedPreimagePoly f.formalDegree f.num f.denom 1 t).rootSet E) :=
      IntermediateField.adjoin_le_iff.mpr fun _ hx ↦ hx.1
    let L1' := IntermediateField.extendScalars hle
    ∃ (T : Polynomial.PreimageTreeLabeling f.isRationalMapPair_formalDegree ht E)
      (Q : Subgroup (Equiv.Perm (Fin f.formalDegree))),
      (∀ i : Fin f.formalDegree, T.levelEquiv 1 ⟨[i], List.length_singleton⟩ = e₁ i) ∧
      Nonempty ((L1' ≃ₐ[Ft] L1') ≃* Q) ∧
      Ft.fixingSubgroup.map (Polynomial.arborealGalHom T) =
        TreeAut.iteratedWreathSubgroup (Fin f.formalDegree) Q ∧
      Nonempty ((E ≃ₐ[Ft] E) ≃* TreeAut.iteratedWreathSubgroup (Fin f.formalDegree) Q) :=
  Polynomial.exists_wreath_of_adjoin_eq_top_of_disjoint_critOrbits (by omega)
    f.isRationalMapPair_formalDegree ((RatFunc.deriv_ne_zero_iff_wronskian_ne_zero f).mp hf_deriv)
    hdisj ht htop hsplit hgen e₁

attribute [-instance] RatFunc.liftAlgebra in
/-- **`iteratedPreimageField` specialization of the Juul–Tucker rational-function wreath theorem**
for a rational function $f \in K(X)$ with `2 ≤ f.formalDegree`, `f.deriv ≠ 0`, and disjoint
projective critical orbits. -/
theorem exists_iteratedPreimageField_wreath_of_disjoint_critOrbits
    {K : Type*} [Field K] (f : RatFunc K) (hf_deg : 2 ≤ f.formalDegree) (hf_deriv : f.deriv ≠ 0)
    (hdisj : ∀ a ∈ f.criticalPointsP1 (AlgebraicClosure K),
      ∀ b ∈ f.criticalPointsP1 (AlgebraicClosure K),
      ∀ m n : ℕ, (f.evalOnP1 (AlgebraicClosure K))^[m] a =
        (f.evalOnP1 (AlgebraicClosure K))^[n] b ↔ m = n ∧ a = b) :
    let d := f.formalDegree
    let p := f.num
    let q := f.denom
    let E : IntermediateField (RatFunc K) (AlgebraicClosure (RatFunc K)) :=
      Polynomial.iteratedPreimageField d p q (RatFunc.X : RatFunc K)
    ∃ (T : Polynomial.PreimageTreeLabeling f.isRationalMapPair_formalDegree
        (RatFunc.transcendental_X (K := K)) E)
      (Q : Subgroup (Equiv.Perm (Fin d))),
      let Ft := Polynomial.preimageConstFunctionField d p q E
      let L1' := IntermediateField.extendScalars
        (Polynomial.preimageConstFunctionField_le_adjoin_rootSet_one d p q E)
      Nonempty ((L1' ≃ₐ[Ft] L1') ≃* Q) ∧
      Ft.fixingSubgroup.map (Polynomial.arborealGalHom T) =
        TreeAut.iteratedWreathSubgroup (Fin d) Q ∧
      Nonempty ((E ≃ₐ[Ft] E) ≃* TreeAut.iteratedWreathSubgroup (Fin d) Q) :=
  Polynomial.exists_iteratedPreimageField_wreath_of_disjoint_critOrbits (by omega)
    f.isRationalMapPair_formalDegree ((RatFunc.deriv_ne_zero_iff_wronskian_ne_zero f).mp hf_deriv)
    hdisj

end RationalFunctionWreath

end RatFunc

namespace Polynomial

/-! ### 3. Tame Polynomial Affine-Critical-Orbit Wreath Theorems -/

section TamePolynomial

/-- For a polynomial $p \in K[X]$ of degree $d \ge 2$ with $(d : K) \ne 0$, the Wronskian
$W(p, 1) = -p'$ is nonzero. -/
theorem wronskian_one_right_ne_zero {K : Type*} [Field K] {d : ℕ} (hd : 2 ≤ d) {p : K[X]}
    (hp_deg : p.natDegree = d) (hd_cast : (d : K) ≠ 0) :
    wronskian p 1 ≠ 0 := by
  rw [show (1 : K[X]) = C 1 from C_1.symm, wronskian_C_right, C_1, one_mul, neg_ne_zero]
  intro h0
  have hp_ne : p ≠ 0 := ne_zero_of_natDegree_gt (hp_deg ▸ (by omega : 0 < d))
  have hcoeff := congrArg (fun f : K[X] ↦ f.coeff (d - 1)) h0
  rw [coeff_zero, coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ d),
    Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, sub_add_cancel, mul_eq_zero] at hcoeff
  rcases hcoeff with hdc | hdlc
  · exact (leadingCoeff_ne_zero.mpr hp_ne) (by rw [leadingCoeff, hp_deg]; exact hdc)
  · exact hd_cast hdlc

/-- **Tame polynomial wreath image over `RatFunc K`**: for a polynomial $p \in K[X]$ of degree
$d \ge 2$ with $(d : K) \ne 0$ whose affine critical orbits in $\overline{K}$ are pairwise
disjoint and injective, the `coherentPreimageTreeLabeling` image of `Ft.fixingSubgroup` equals
`TreeAut.iteratedWreathSubgroup (Fin d) (preimageFirstLevelGalSubgroup d p 1 e₁)`. -/
theorem range_fixingSubgroup_arborealGalHom_one_right_of_disjoint_affineCritOrbits
    {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra (RatFunc K) E]
    [IsScalarTower K (RatFunc K) E]
    {d : ℕ} (hd : 2 ≤ d) {p : K[X]} (hp_deg : p.natDegree = d) (hd_cast : (d : K) ≠ 0)
    (hdisj : ∀ a : AlgebraicClosure K, aeval a p.derivative = 0 →
      ∀ b : AlgebraicClosure K, aeval b p.derivative = 0 →
      ∀ m n : ℕ, (fun y ↦ aeval y p)^[m] a = (fun y ↦ aeval y p)^[n] b ↔ m = n ∧ a = b)
    (hsplit : ∀ n : ℕ, ((iteratedPreimagePoly d p 1 n (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits)
    (hgen : IntermediateField.adjoin (RatFunc K)
      (⋃ n : ℕ, (iteratedPreimagePoly d p 1 n (RatFunc.X : RatFunc K)).rootSet E) = ⊤)
    (e₁ : Fin d ≃ (iteratedPreimagePoly d p 1 1 (RatFunc.X : RatFunc K)).rootSet E) :
    let h : IsRationalMapPair d p 1 := ⟨Or.inr one_ne_zero, by simp [hp_deg], isCoprime_one_right⟩
    let hW := wronskian_one_right_ne_zero hd hp_deg hd_cast
    (preimageConstFunctionField d p 1 E).fixingSubgroup.map
        (arborealGalHom (coherentPreimageTreeLabeling (by omega) h hW hsplit e₁)) =
      TreeAut.iteratedWreathSubgroup (Fin d) (preimageFirstLevelGalSubgroup d p 1 e₁) := by
  intro h hW
  exact fixingSubgroup_map_arborealGalHom_eq_iteratedWreathSubgroup_of_le_and_pow_le (by omega) h
    hW hsplit hgen e₁ fun _ hn ↦
      pow_sum_finrank_le_finrank_one_right_of_disjoint_affineCritOrbits hd hp_deg hd_cast hdisj hn
        (hsplit _)

/-- **Tame polynomial wreath isomorphism over arbitrary $L = K(t)$**: for $p \in K[X]$ of degree
$d \ge 2$ with $(d : K) \ne 0$ and disjoint injective affine critical orbits in $\overline{K}$,
$\mathrm{Aut}_{F(t)}(E) \simeq W_{\mathcal{Q}}$. -/
theorem exists_wreath_of_adjoin_eq_top_one_right_of_disjoint_affineCritOrbits
    {K L E : Type*} [Field K] [Field L] [Algebra K L] [Field E] [Algebra K E] [Algebra L E]
    [IsScalarTower K L E]
    {d : ℕ} (hd : 2 ≤ d) {p : K[X]} (hp_deg : p.natDegree = d) (hd_cast : (d : K) ≠ 0)
    (hdisj : ∀ a : AlgebraicClosure K, aeval a p.derivative = 0 →
      ∀ b : AlgebraicClosure K, aeval b p.derivative = 0 →
      ∀ m n : ℕ, (fun y ↦ aeval y p)^[m] a = (fun y ↦ aeval y p)^[n] b ↔ m = n ∧ a = b)
    {t : L} (ht : Transcendental K t) (htop : IntermediateField.adjoin K ({t} : Set L) = ⊤)
    (hsplit : ∀ n : ℕ, ((iteratedPreimagePoly d p 1 n t).map (algebraMap L E)).Splits)
    (hgen : IntermediateField.adjoin L
      (⋃ n : ℕ, (iteratedPreimagePoly d p 1 n t).rootSet E) = ⊤)
    (e₁ : Fin d ≃ (iteratedPreimagePoly d p 1 1 t).rootSet E) :
    let h : IsRationalMapPair d p 1 := ⟨Or.inr one_ne_zero, by simp [hp_deg], isCoprime_one_right⟩
    let F_const : Set E :=
      {x : E | x ∈ IntermediateField.adjoin L ((iteratedPreimagePoly d p 1 1 t).rootSet E) ∧
        IsAlgebraic K x}
    let Ft : IntermediateField L E := IntermediateField.adjoin L F_const
    let hle : Ft ≤ IntermediateField.adjoin L ((iteratedPreimagePoly d p 1 1 t).rootSet E) :=
      IntermediateField.adjoin_le_iff.mpr fun _ hx ↦ hx.1
    let L1' := IntermediateField.extendScalars hle
    ∃ (T : PreimageTreeLabeling h ht E) (Q : Subgroup (Equiv.Perm (Fin d))),
      (∀ i : Fin d, T.levelEquiv 1 ⟨[i], List.length_singleton⟩ = e₁ i) ∧
      Nonempty ((L1' ≃ₐ[Ft] L1') ≃* Q) ∧
      Ft.fixingSubgroup.map (arborealGalHom T) = TreeAut.iteratedWreathSubgroup (Fin d) Q ∧
      Nonempty ((E ≃ₐ[Ft] E) ≃* TreeAut.iteratedWreathSubgroup (Fin d) Q) := by
  intro h F_const Ft hle L1'
  exact transport_adjoin_eq_top_wreath (by omega) h
    (wronskian_one_right_ne_zero hd hp_deg hd_cast) ht htop hsplit hgen e₁
    fun hsplit_rf hgen_rf e₁_rf ↦
      range_fixingSubgroup_arborealGalHom_one_right_of_disjoint_affineCritOrbits hd hp_deg hd_cast
        hdisj hsplit_rf hgen_rf e₁_rf

/-- **`iteratedPreimageField` specialization** of the tame polynomial wreath theorem. -/
theorem exists_iteratedPreimageField_one_right_wreath_of_disjoint_affineCritOrbits
    {K : Type*} [Field K] {d : ℕ} (hd : 2 ≤ d) {p : K[X]} (hp_deg : p.natDegree = d)
    (hd_cast : (d : K) ≠ 0)
    (hdisj : ∀ a : AlgebraicClosure K, aeval a p.derivative = 0 →
      ∀ b : AlgebraicClosure K, aeval b p.derivative = 0 →
      ∀ m n : ℕ, (fun y ↦ aeval y p)^[m] a = (fun y ↦ aeval y p)^[n] b ↔ m = n ∧ a = b) :
    let h : IsRationalMapPair d p 1 := ⟨Or.inr one_ne_zero, by simp [hp_deg], isCoprime_one_right⟩
    let E : IntermediateField (RatFunc K) (AlgebraicClosure (RatFunc K)) :=
      iteratedPreimageField d p 1 (RatFunc.X : RatFunc K)
    let Ft := preimageConstFunctionField d p 1 E
    let L1' :=
      IntermediateField.extendScalars (preimageConstFunctionField_le_adjoin_rootSet_one d p 1 E)
    ∃ (T : PreimageTreeLabeling h (RatFunc.transcendental_X (K := K)) E)
      (Q : Subgroup (Equiv.Perm (Fin d))),
      Nonempty ((L1' ≃ₐ[Ft] L1') ≃* Q) ∧
      Ft.fixingSubgroup.map (arborealGalHom T) = TreeAut.iteratedWreathSubgroup (Fin d) Q ∧
      Nonempty ((E ≃ₐ[Ft] E) ≃* TreeAut.iteratedWreathSubgroup (Fin d) Q) := by
  classical
  intro h E Ft L1'
  have hW := wronskian_one_right_ne_zero hd hp_deg hd_cast
  have hsplit : ∀ n : ℕ, ((iteratedPreimagePoly d p 1 n (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits :=
    splits_iteratedPreimagePoly_iteratedPreimageField d p 1 (RatFunc.X : RatFunc K)
  have hgen : IntermediateField.adjoin (RatFunc K)
      (⋃ n : ℕ, (iteratedPreimagePoly d p 1 n (RatFunc.X : RatFunc K)).rootSet E) = ⊤ :=
    adjoin_iUnion_rootSet_iteratedPreimageField_eq_top d p 1 (RatFunc.X : RatFunc K)
  have hsep1 := separable_iteratedPreimagePoly_of_wronskian_ne_zero (by omega) h hW 1
    (RatFunc.transcendental_X (K := K))
  have hcard : Nat.card ((iteratedPreimagePoly d p 1 1 (RatFunc.X : RatFunc K)).rootSet E) = d := by
    rw [card_rootSet_iteratedPreimagePoly h 1 RatFunc.transcendental_X hsep1 (hsplit 1), pow_one]
  let _ : Fintype ((iteratedPreimagePoly d p 1 1 (RatFunc.X : RatFunc K)).rootSet E) :=
    Polynomial.rootSetFintype _ E
  let e₁ : Fin d ≃ (iteratedPreimagePoly d p 1 1 (RatFunc.X : RatFunc K)).rootSet E :=
    (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, hcard])).symm
  have hnorm : Normal (RatFunc K) E :=
    normal_of_adjoin_iUnion_iteratedPreimagePoly_eq_top p 1 RatFunc.X hsplit hgen
  have hrange := range_fixingSubgroup_arborealGalHom_one_right_of_disjoint_affineCritOrbits hd
    hp_deg hd_cast hdisj hsplit hgen e₁
  refine ⟨coherentPreimageTreeLabeling (by omega) h hW hsplit e₁,
    preimageFirstLevelGalSubgroup d p 1 e₁, ⟨preimageFirstLevelGalEquiv (by omega) h hW (hsplit 1)
    e₁⟩, hrange, ⟨?_⟩⟩
  exact (Ft.fixingSubgroupEquiv.symm).trans <|
    (Subgroup.equivMapOfInjective Ft.fixingSubgroup
      (arborealGalHom (coherentPreimageTreeLabeling (by omega) h hW hsplit e₁))
      (arborealGalHom_injective _ hgen)).trans (MulEquiv.subgroupCongr hrange)

end TamePolynomial

end Polynomial
