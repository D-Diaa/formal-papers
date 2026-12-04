module

public import PaperLib.GroupTheory.AsymptoticRigidity.TreeProductLattice.Action
public import PaperLib.GroupTheory.AsymptoticRigidity.TreeProductLattice.Rigidity
public import PaperLib.Meta.Megatheorem

import PaperLib.GroupTheory.AsymptoticRigidity.BurgerMozesSimple
import PaperLib.GroupTheory.AsymptoticRigidity.GromovGrowth
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Burger--Mozes Simple Tree-Product Lattices and Rigidity Corollaries

This pillar leaf module proves the canonical **Burger--Mozes Simple Tree-Product Lattice
Theorem** (`Group.burgerMozes_simpleTreeLattice`) under standard Lean axioms and derives its
universe-polymorphic
consequences under standard Lean axioms (`Group.burgerMozesSimpleTreeLattice`,
`Group.exists_burgerMozes_simple_free_amalgam`, `Group.exists_burgerMozes_not_residuallyFinite`,
`Group.exists_burgerMozes_trivial_linear_unitary_reps`) and Gromov-combined
`@[megatheorem_corollary]` consequences together with unmarked (under standard Lean axioms)
base-case
witnesses
(reducible $F_2 \times F_2$ tree-product lattice on $T_4 \times T_4$; index-$4$, rank-$5$ free
amalgam $F_2 *_G F_2$ with positive rational $H_2^{\mathrm{MV}}$) and hypothesis-sharpness
counterexamples (index-$3$ boundary with vanishing $H_2^{\mathrm{MV}}$, trivial non-vertex-free
action on $T_4 \times T_4$, and residual finiteness / torsion of nontrivial finite groups).

## Main declarations

- `Group.burgerMozes_baseCase_reducible_freeGroupProd`,
  `Group.burgerMozes_baseCase_freeAmalgam_index_four`: unmarked (under standard Lean axioms)
  base-case witnesses.
- `Group.burgerMozes_sharpness_index_three`,
  `Group.burgerMozes_sharpness_trivial_action_treeProduct`,
  `Group.burgerMozes_sharpness_finite_group`: unmarked (under standard Lean axioms)
  hypothesis-sharpness
  counterexamples.
- `Group.burgerMozes_simpleTreeLattice`: pure-proof under standard Lean axioms of the
  Burger--Mozes Simple Tree-Product
  Lattice Theorem (Burger--Mozes 2000, *Publ. Math. IHÉS* 92, Theorem 1.1 & Theorem 5.5).
- `Group.burgerMozesSimpleTreeLattice`, `Group.exists_burgerMozes_simple_free_amalgam`,
  `Group.exists_burgerMozes_not_residuallyFinite`,
  `Group.exists_burgerMozes_trivial_linear_unitary_reps`: consequences under standard Lean axioms.
- `Group.exists_burgerMozes_superpolynomial_growth`,
  `Group.exists_burgerMozes_simple_lattice_rigidity`: Gromov-combined `@[megatheorem_corollary]`
  consequences.
-/

@[expose] public section

namespace Group

/-! ### 1. Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness Counterexamples
-/

section BaseCasesAndSharpness

/-- Under standard Lean axioms, reducible cocompact tree-product lattice base case: the product
`FreeGroup (Fin 2) × FreeGroup (Fin 2)` is infinite, finitely generated, torsion-free, acts freely
and cocompactly on the product $T_4 \times T_4$ of two $4$-regular Cayley trees with finite orbit
quotient, and fails simplicity (`¬ IsSimpleGroup`), showing that simplicity is the genuine deep
phenomenon beyond reducible tree-product lattices. -/
theorem burgerMozes_baseCase_reducible_freeGroupProd :
    let T := SimpleGraph.mulCayley (Set.range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)))
    let α₁ := (SimpleGraph.mulCayleyLeftIsoHom
      (Set.range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)))).comp
      (MonoidHom.fst (FreeGroup (Fin 2)) (FreeGroup (Fin 2)))
    let α₂ := (SimpleGraph.mulCayleyLeftIsoHom
      (Set.range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)))).comp
      (MonoidHom.snd (FreeGroup (Fin 2)) (FreeGroup (Fin 2)))
    Infinite (FreeGroup (Fin 2) × FreeGroup (Fin 2)) ∧
      Group.FG (FreeGroup (Fin 2) × FreeGroup (Fin 2)) ∧
      IsMulTorsionFree (FreeGroup (Fin 2) × FreeGroup (Fin 2)) ∧
      IsFreeCocompactTreeProductAction T T 4 4 α₁ α₂ ∧
      Finite (@MulAction.orbitRel.Quotient (FreeGroup (Fin 2) × FreeGroup (Fin 2))
        (FreeGroup (Fin 2) × FreeGroup (Fin 2)) _ (treeProductMulAction α₁ α₂)) ∧
      ¬ IsSimpleGroup (FreeGroup (Fin 2) × FreeGroup (Fin 2)) := by
  have hact := isFreeCocompactTreeProductAction_freeGroupProd
  have hnotSimple : ¬ IsSimpleGroup (FreeGroup (Fin 2) × FreeGroup (Fin 2)) := by
    intro hS
    let K := (MonoidHom.fst (FreeGroup (Fin 2)) (FreeGroup (Fin 2))).ker
    have : K.Normal := MonoidHom.normal_ker _
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K with hbot | htop
    · have hmem : ((1 : FreeGroup (Fin 2)), FreeGroup.of (0 : Fin 2)) ∈ K := rfl
      rw [hbot, Subgroup.mem_bot] at hmem
      exact FreeGroup.of_ne_one (0 : Fin 2) (Prod.mk.inj hmem).2
    · have hmem : (FreeGroup.of (0 : Fin 2), (1 : FreeGroup (Fin 2))) ∈ K :=
        htop.symm ▸ Subgroup.mem_top _
      exact FreeGroup.of_ne_one (0 : Fin 2) hmem
  have : Infinite (FreeGroup (Fin 2)) :=
    Infinite.of_injective (fun n : ℕ ↦ FreeGroup.of (0 : Fin 2) ^ n) fun _ _ h ↦
      (IsMulTorsionFree.pow_right_inj (FreeGroup.of_ne_one (0 : Fin 2))).mp h
  exact ⟨inferInstance, inferInstance, inferInstance, hact, hact.finite_orbitQuotient, hnotSimple⟩

/-- Under standard Lean axioms, positive homology base case at index $4$: in `FreeGroup (Fin 2)`,
the index-$4$ kernel
$G = \ker(F_2 \twoheadrightarrow \mathbb{Z}/4\mathbb{Z})$ has rank $5 > 2\,\mathrm{rank}(F_2)$,
forms a universal group amalgam $F_2 *_G F_2$, and satisfies
$0 < \dim_{\mathbb{Q}} H_2^{\mathrm{MV}}(\mathrm{incl}, \mathrm{incl}; \mathbb{Q})$. -/
theorem burgerMozes_baseCase_freeAmalgam_index_four :
    ∃ (G : Subgroup (FreeGroup (Fin 2))) (_ : G.FiniteIndex),
      G.index = 4 ∧ Group.rank G = 5 ∧ 2 * Group.rank (FreeGroup (Fin 2)) < Group.rank G ∧
        IsGroupAmalgam.{0} G.subtype (G.subtype.comp (MulEquiv.refl G).toMonoidHom)
          (Subgroup.amalgamInl (MulEquiv.refl G)) (Subgroup.amalgamInr (MulEquiv.refl G)) ∧
        0 < Module.finrank ℚ
          (AmalgamSecondRatHomology G.subtype (G.subtype.comp (MulEquiv.refl G).toMonoidHom)) := by
  let π : FreeGroup (Fin 2) →* Multiplicative (ZMod 4) :=
    FreeGroup.lift fun i ↦ if i = 0 then Multiplicative.ofAdd (1 : ZMod 4) else 1
  have hsurj : Function.Surjective π := fun y ↦
    ⟨FreeGroup.of 0 ^ y.toAdd.val, by
      rw [map_pow]
      have h0 : π (FreeGroup.of 0) = Multiplicative.ofAdd (1 : ZMod 4) := by simp [π]
      rw [h0]
      exact Multiplicative.toAdd.injective (by simp [toAdd_pow, toAdd_ofAdd])⟩
  let G : Subgroup (FreeGroup (Fin 2)) := π.ker
  have hind : G.index = 4 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top_of_surjective _ hsurj]
    have e : (⊤ : Subgroup (Multiplicative (ZMod 4))) ≃ Multiplicative (ZMod 4) := Equiv.Set.univ _
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hfi : G.FiniteIndex := ⟨by rw [hind]; decide⟩
  have hfgG : Group.FG G := Subgroup.fg_of_index_ne_zero G
  have hrankF : Group.rank (FreeGroup (Fin 2)) = 2 := by
    rw [FreeGroup.rank_eq_card, Nat.card_fin]
  have hrankG : Group.rank G = 5 := by
    rw [IsFreeGroup.rank_subgroup_eq_of_pos G (by omega), hind,
      FreeGroup.reducedRank_eq_card_sub_one, Nat.card_fin]
  have hge := finrank_amalgamSecondRatHomology_ge G.subtype
    (G.subtype.comp (MulEquiv.refl G).toMonoidHom)
  exact ⟨G, hfi, hind, hrankG, by omega,
    Subgroup.isGroupAmalgam_amalgamatedProduct (MulEquiv.refl G), by omega⟩

/-- Under standard Lean axioms, hypothesis-sharpness counterexample for the index threshold `4 ≤
G₁.index`: at
`G₁.index = G₂.index = 3` in `FreeGroup (Fin 2)`, the twisted isomorphism `Group.f2ModThreeKerIso`
realizes the boundary equality `Group.rank G₁ = 2 * Group.rank F` ($4 = 2 \cdot 2$) and yields a
universal group amalgam with vanishing rational $H_2^{\mathrm{MV}}$ ($\dim_{\mathbb{Q}} = 0$). -/
theorem burgerMozes_sharpness_index_three :
    ∃ (G₁ G₂ : Subgroup (FreeGroup (Fin 2))) (_ : G₁.FiniteIndex) (_ : G₂.FiniteIndex)
      (ϕ : G₁ ≃* G₂),
      G₁.index = 3 ∧ G₂.index = 3 ∧
        Group.rank G₁ = 2 * Group.rank (FreeGroup (Fin 2)) ∧
        IsGroupAmalgam.{0} G₁.subtype (G₂.subtype.comp ϕ.toMonoidHom)
          (Subgroup.amalgamInl ϕ) (Subgroup.amalgamInr ϕ) ∧
        Module.finrank ℚ (AmalgamSecondRatHomology G₁.subtype (G₂.subtype.comp ϕ.toMonoidHom)) =
          0 := by
  have hrankF : Group.rank (FreeGroup (Fin 2)) = 2 := by rw [FreeGroup.rank_eq_card, Nat.card_fin]
  have := subsingleton_amalgamSecondRatHomology_f2ModThree
  refine ⟨f2ModThreeKer, f2ModThreeSwapKer, inferInstance, inferInstance, f2ModThreeKerIso,
    index_f2ModThreeKer, index_f2ModThreeSwapKer, by rw [rank_f2ModThreeKer, hrankF],
    Subgroup.isGroupAmalgam_amalgamatedProduct f2ModThreeKerIso,
    Module.finrank_zero_of_subsingleton⟩

/-- Under standard Lean axioms, hypothesis-sharpness counterexample for vertex-freeness: on $T_4
\times T_4$ (two
$4$-regular Cayley trees with $3 \le 4$), the trivial action of `Multiplicative ℤ` is
edge-inversion-free on both factors yet fails `Group.IsFreeCocompactTreeProductAction`. -/
theorem burgerMozes_sharpness_trivial_action_treeProduct :
    let T := SimpleGraph.mulCayley (Set.range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)))
    T.IsTree ∧ (∀ v : FreeGroup (Fin 2), (T.neighborSet v).Finite ∧ (T.neighborSet v).ncard = 4) ∧
      T.IsInversionFreeAction (1 : Multiplicative ℤ →* (T ≃g T)) ∧
      ¬ IsFreeCocompactTreeProductAction T T 4 4
        (1 : Multiplicative ℤ →* (T ≃g T)) (1 : Multiplicative ℤ →* (T ≃g T)) := by
  refine ⟨SimpleGraph.isTree_mulCayley_freeGroup (Fin 2),
    fun v ↦ by simpa using SimpleGraph.finite_and_ncard_neighborSet_mulCayley_freeGroup v,
    fun _ u v huv ⟨h1, _⟩ ↦ huv.ne (by simpa using h1),
    not_isFreeCocompactTreeProductAction_trivial_int⟩

/-- Under standard Lean axioms, hypothesis-sharpness counterexample for `Infinite Γ`: every
nontrivial finite group
`Γ` is residually finite (`Group.ResiduallyFinite Γ`) and fails torsion-freeness
(`¬ IsMulTorsionFree Γ`), showing why `Infinite Γ` is indispensable for Burger--Mozes lattices. -/
theorem burgerMozes_sharpness_finite_group {Γ : Type*} [Group Γ] [Finite Γ] [Nontrivial Γ] :
    Group.ResiduallyFinite Γ ∧ ¬ IsMulTorsionFree Γ := by
  refine ⟨Group.residuallyFinite_of_forall_exists_finite_monoidHom fun g hg ↦
    ⟨Γ, inferInstance, inferInstance, MonoidHom.id Γ, hg⟩, fun htf ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : Γ)
  have hfin : Fintype Γ := Fintype.ofFinite Γ
  exact hg (IsMulTorsionFree.eq_of_pow_eq_pow_of_commute Fintype.card_ne_zero (Commute.one_right g)
    (by rw [pow_card_eq_one, one_pow]))

end BaseCasesAndSharpness

/-! ### 2. standard Lean axioms Amalgam Homology Extraction Helper -/

section AmalgamHomologyHelper

private lemma exists_amalgam_homology_of_burgerMozesSimpleTreeLattice.{u}
    (hBM : BurgerMozesSimpleTreeLattice.{u}) {f₀ : ℕ} (hf₀ : 3 ≤ f₀) :
    ∃ (F Γ V₁ V₂ : Type u) (_ : Group F) (_ : IsFreeGroup F) (_ : Group.FG F) (_ : Group Γ)
      (_ : Infinite Γ) (_ : Group.FG Γ) (_ : IsMulTorsionFree Γ) (_ : IsSimpleGroup Γ)
      (G₁ G₂ : Subgroup F) (_ : G₁.FiniteIndex) (_ : G₂.FiniteIndex) (ϕ : G₁ ≃* G₂)
      (j₁ j₂ : F →* Γ) (ψ : Subgroup.AmalgamatedProduct F F G₁ G₂ ϕ ≃* Γ)
      (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂) (d₁ d₂ : ℕ)
      (α₁ : Γ →* (T₁ ≃g T₁)) (α₂ : Γ →* (T₂ ≃g T₂)),
      f₀ ≤ Group.rank F ∧ 4 ≤ G₁.index ∧ G₁.index = G₂.index ∧
        2 * Group.rank F < Group.rank G₁ ∧
        ψ.toMonoidHom.comp (Subgroup.amalgamInl ϕ) = j₁ ∧
        ψ.toMonoidHom.comp (Subgroup.amalgamInr ϕ) = j₂ ∧
        IsGroupAmalgam.{u} G₁.subtype (G₂.subtype.comp ϕ.toMonoidHom) j₁ j₂ ∧
        IsFreeCocompactTreeProductAction T₁ T₂ d₁ d₂ α₁ α₂ ∧
        Module.finrank ℚ
          (AmalgamSecondRatHomology G₁.subtype (G₂.subtype.comp ϕ.toMonoidHom)) =
            (G₁.index - 2) * (Group.rank F - 1) - 1 ∧
        3 ≤ Module.finrank ℚ
          (AmalgamSecondRatHomology G₁.subtype (G₂.subtype.comp ϕ.toMonoidHom)) ∧
        0 < Module.finrank ℚ
          (AmalgamSecondRatHomology G₁.subtype (G₂.subtype.comp ϕ.toMonoidHom)) := by
  obtain ⟨F, Γ, V₁, V₂, _, _, _, _, _, _, _, _, G₁, G₂, _, _, ϕ, T₁, T₂, d₁, d₂, α₁, α₂,
    hf, hd, ⟨ψ⟩, hact⟩ := hBM f₀ hf₀
  let j₁ : F →* Γ := ψ.toMonoidHom.comp (Subgroup.amalgamInl ϕ)
  let j₂ : F →* Γ := ψ.toMonoidHom.comp (Subgroup.amalgamInr ϕ)
  have hf2 : 2 ≤ Group.rank F := by omega
  have : Group.FG G₁ := Subgroup.fg_of_index_ne_zero G₁
  have hind_eq : G₁.index = G₂.index := IsFreeGroup.index_eq_of_mulEquiv hf2 ϕ
  have hgt : 2 * Group.rank F < Group.rank G₁ :=
    IsFreeGroup.rank_subgroup_gt_two_mul_of_four_le_index G₁ hf2 hd
  have hamalg₀ : IsGroupAmalgam.{0} G₁.subtype (G₂.subtype.comp ϕ.toMonoidHom) j₁ j₂ :=
    IsGroupAmalgam.of_mulEquiv ψ rfl rfl
  have hamalgu : IsGroupAmalgam.{u} G₁.subtype (G₂.subtype.comp ϕ.toMonoidHom) j₁ j₂ :=
    IsGroupAmalgam.of_mulEquiv ψ rfl rfl
  have : Subsingleton (RatAbelianization Γ) :=
    subsingleton_ratAbelianization_of_commutator_eq_top
      (commutator_eq_top_of_infinite_of_isSimpleGroup Γ)
  have hdim_add := finrank_amalgamSecondRatHomology_eq_of_subsingleton_ratAbelianization
    hamalg₀.isPushoutSquare
  have hschreier := IsFreeGroup.rank_subgroup_eq_of_pos G₁ (by omega)
  rw [Group.reducedRank_def] at hschreier
  have hd' : G₁.index = (G₁.index - 2) + 2 := by omega
  have hsplit : G₁.index * (Group.rank F - 1) =
      (G₁.index - 2) * (Group.rank F - 1) + 2 * (Group.rank F - 1) := by
    conv_lhs => rw [hd']
    rw [Nat.add_mul]
  have hmul : 4 ≤ (G₁.index - 2) * (Group.rank F - 1) :=
    Nat.mul_le_mul (by omega : 2 ≤ G₁.index - 2) (by omega : 2 ≤ Group.rank F - 1)
  exact ⟨F, Γ, V₁, V₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, G₁, G₂, inferInstance, inferInstance, ϕ, j₁, j₂,
    ψ, T₁, T₂, d₁, d₂, α₁, α₂, hf, hd, hind_eq, hgt, rfl, rfl, hamalgu, hact,
    by omega, by omega, by omega⟩

end AmalgamHomologyHelper

/-! ### 3. Canonical Burger--Mozes Megatheorem and Unconditional Corollaries -/

section CanonicalMegatheorem

/-- **Burger--Mozes Simple Tree-Product Lattice Theorem** (Burger--Mozes 2000, *Publ. Math. IHÉS*
92, Theorem 1.1 & Theorem 5.5): for every rank threshold $f_0 \ge 3$, there exist a finitely
generated free group $F$ of rank $\mathrm{rank}(F) \ge f_0$, finite-index subgroups
$G_1, G_2 \le F$ with $[F : G_1] \ge 4$ and an isomorphism $\phi : G_1 \simeq^* G_2$, an infinite
finitely generated torsion-free simple group $\Gamma$ isomorphic to
$F *_{G_1 \cong_\phi G_2} F$ (`Subgroup.AmalgamatedProduct`), and a free cocompact
$(d_1, d_2)$-regular tree-product lattice action of $\Gamma$
(`Group.IsFreeCocompactTreeProductAction`). -/
theorem burgerMozes_simpleTreeLattice {f₀ : ℕ} (hf₀ : 3 ≤ f₀) :
    ∃ (F Γ V₁ V₂ : Type) (_ : Group F) (_ : IsFreeGroup F) (_ : Group.FG F) (_ : Group Γ)
      (_ : Infinite Γ) (_ : Group.FG Γ) (_ : IsMulTorsionFree Γ) (_ : IsSimpleGroup Γ)
      (G₁ G₂ : Subgroup F) (_ : G₁.FiniteIndex) (_ : G₂.FiniteIndex) (ϕ : G₁ ≃* G₂)
      (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂) (d₁ d₂ : ℕ)
      (α₁ : Γ →* (T₁ ≃g T₁)) (α₂ : Γ →* (T₂ ≃g T₂)),
      f₀ ≤ Group.rank F ∧ 4 ≤ G₁.index ∧
        Nonempty (Subgroup.AmalgamatedProduct F F G₁ G₂ ϕ ≃* Γ) ∧
        IsFreeCocompactTreeProductAction T₁ T₂ d₁ d₂ α₁ α₂ :=
  BurgerMozes.burgerMozes_simpleTreeLattice_proof hf₀

/-- The Burger--Mozes simple tree-product lattice property (`Group.BurgerMozesSimpleTreeLattice`)
in every universe `u`. -/
theorem burgerMozesSimpleTreeLattice.{u} : BurgerMozesSimpleTreeLattice.{u} :=
  burgerMozesSimpleTreeLattice_lift.{u} fun _ hf₀ ↦ burgerMozes_simpleTreeLattice hf₀

/-- **Burger--Mozes Simple Free Amalgams with Positive Rational $H_2$**: for every rank threshold
$f_0 \ge 3$ and universe `u`, there exists a torsion-free, infinite, finitely generated simple free
amalgam $\psi : F *_{G_1 \cong_\phi G_2} F \simeq^* \Gamma$ with $\mathrm{rank}(F) \ge f_0$,
$[F : G_1] = [F : G_2] \ge 4$, $\mathrm{rank}(G_1) > 2\,\mathrm{rank}(F)$, universal
`Group.IsGroupAmalgam`, and
$\dim_{\mathbb{Q}} H_2^{\mathrm{MV}}(\mathrm{incl}_1, \mathrm{incl}_2 \circ \phi; \mathbb{Q}) =
([F : G_1] - 2)(\mathrm{rank}(F) - 1) - 1 \ge 3 > 0$. -/
theorem exists_burgerMozes_simple_free_amalgam.{u} {f₀ : ℕ} (hf₀ : 3 ≤ f₀) :
    ∃ (F Γ : Type u) (_ : Group F) (_ : IsFreeGroup F) (_ : Group.FG F) (_ : Group Γ)
      (_ : Infinite Γ) (_ : Group.FG Γ) (_ : IsMulTorsionFree Γ) (_ : IsSimpleGroup Γ)
      (G₁ G₂ : Subgroup F) (_ : G₁.FiniteIndex) (_ : G₂.FiniteIndex) (ϕ : G₁ ≃* G₂)
      (j₁ j₂ : F →* Γ) (ψ : Subgroup.AmalgamatedProduct F F G₁ G₂ ϕ ≃* Γ),
      f₀ ≤ Group.rank F ∧ 4 ≤ G₁.index ∧ G₁.index = G₂.index ∧
        2 * Group.rank F < Group.rank G₁ ∧
        ψ.toMonoidHom.comp (Subgroup.amalgamInl ϕ) = j₁ ∧
        ψ.toMonoidHom.comp (Subgroup.amalgamInr ϕ) = j₂ ∧
        IsGroupAmalgam.{u} G₁.subtype (G₂.subtype.comp ϕ.toMonoidHom) j₁ j₂ ∧
        Module.finrank ℚ
          (AmalgamSecondRatHomology G₁.subtype (G₂.subtype.comp ϕ.toMonoidHom)) =
            (G₁.index - 2) * (Group.rank F - 1) - 1 ∧
        3 ≤ Module.finrank ℚ
          (AmalgamSecondRatHomology G₁.subtype (G₂.subtype.comp ϕ.toMonoidHom)) ∧
        0 < Module.finrank ℚ
          (AmalgamSecondRatHomology G₁.subtype (G₂.subtype.comp ϕ.toMonoidHom)) := by
  obtain ⟨F, Γ, _, _, _, _, _, _, _, _, _, _, G₁, G₂, _, _, ϕ, j₁, j₂, ψ, _, _, _, _, _, _,
    hf, hd, hind, hgt, hj₁, hj₂, hamalg, -, hfinrank, hge3, hpos⟩ :=
    exists_amalgam_homology_of_burgerMozesSimpleTreeLattice burgerMozesSimpleTreeLattice.{u} hf₀
  exact ⟨F, Γ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, G₁, G₂, inferInstance, inferInstance, ϕ, j₁, j₂,
    ψ, hf, hd, hind, hgt, hj₁, hj₂, hamalg, hfinrank, hge3, hpos⟩

/-- **Non-Residually-Finite Simple Cocompact Tree-Product Lattice**: in every universe `u`, there
exists an infinite, finitely generated, torsion-free, simple cocompact tree-product lattice
$\Gamma \cong F *_{G_1 \cong_\phi G_2} F$ that fails `Group.ResiduallyFinite`. -/
theorem exists_burgerMozes_not_residuallyFinite.{u} :
    ∃ (F Γ V₁ V₂ : Type u) (_ : Group F) (_ : IsFreeGroup F) (_ : Group.FG F) (_ : Group Γ)
      (_ : Infinite Γ) (_ : Group.FG Γ) (_ : IsMulTorsionFree Γ) (_ : IsSimpleGroup Γ)
      (G₁ G₂ : Subgroup F) (_ : G₁.FiniteIndex) (_ : G₂.FiniteIndex) (ϕ : G₁ ≃* G₂)
      (j₁ j₂ : F →* Γ) (ψ : Subgroup.AmalgamatedProduct F F G₁ G₂ ϕ ≃* Γ)
      (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂) (d₁ d₂ : ℕ)
      (α₁ : Γ →* (T₁ ≃g T₁)) (α₂ : Γ →* (T₂ ≃g T₂)),
      ψ.toMonoidHom.comp (Subgroup.amalgamInl ϕ) = j₁ ∧
        ψ.toMonoidHom.comp (Subgroup.amalgamInr ϕ) = j₂ ∧
        IsGroupAmalgam.{u} G₁.subtype (G₂.subtype.comp ϕ.toMonoidHom) j₁ j₂ ∧
        IsFreeCocompactTreeProductAction T₁ T₂ d₁ d₂ α₁ α₂ ∧
        ¬ Group.ResiduallyFinite Γ := by
  obtain ⟨F, Γ, V₁, V₂, _, _, _, _, _, _, _, _, G₁, G₂, _, _, ϕ, j₁, j₂, ψ, T₁, T₂, d₁, d₂,
    α₁, α₂, -, -, -, -, hj₁, hj₂, hamalg, hact, -, -, -⟩ :=
    exists_amalgam_homology_of_burgerMozesSimpleTreeLattice burgerMozesSimpleTreeLattice.{u} le_rfl
  exact ⟨F, Γ, V₁, V₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, G₁, G₂, inferInstance, inferInstance, ϕ, j₁, j₂,
    ψ, T₁, T₂, d₁, d₂, α₁, α₂, hj₁, hj₂, hamalg, hact,
    IsSimpleGroup.not_residuallyFinite_of_infinite⟩

/-- **Linear and Unitary Representation Triviality of Burger--Mozes Lattices** (combining
Burger--Mozes with Mal'cev's linear residual finiteness theorem): in every universe `u`, there
exists an infinite, finitely generated, torsion-free simple free amalgam
$\Gamma \cong F *_{G_1 \cong_\phi G_2} F$ with positive rational $H_2^{\mathrm{MV}}$ that is
non-residually finite and for which every homomorphism
$\rho : \Gamma \to^* \mathrm{GL}_k(K)$ over any commutative integral domain `K : Type v` and every
complex unitary representation $\rho : \Gamma \to^* \mathrm{U}_k(\mathbb{C})$ is trivial. -/
theorem exists_burgerMozes_trivial_linear_unitary_reps.{u, v} :
    ∃ (F Γ : Type u) (_ : Group F) (_ : IsFreeGroup F) (_ : Group.FG F) (_ : Group Γ)
      (_ : Infinite Γ) (_ : Group.FG Γ) (_ : IsMulTorsionFree Γ) (_ : IsSimpleGroup Γ)
      (G₁ G₂ : Subgroup F) (_ : G₁.FiniteIndex) (_ : G₂.FiniteIndex) (ϕ : G₁ ≃* G₂)
      (j₁ j₂ : F →* Γ) (ψ : Subgroup.AmalgamatedProduct F F G₁ G₂ ϕ ≃* Γ),
      ψ.toMonoidHom.comp (Subgroup.amalgamInl ϕ) = j₁ ∧
        ψ.toMonoidHom.comp (Subgroup.amalgamInr ϕ) = j₂ ∧
        IsGroupAmalgam.{u} G₁.subtype (G₂.subtype.comp ϕ.toMonoidHom) j₁ j₂ ∧
        ¬ Group.ResiduallyFinite Γ ∧
        0 < Module.finrank ℚ
          (AmalgamSecondRatHomology G₁.subtype (G₂.subtype.comp ϕ.toMonoidHom)) ∧
        (∀ (k : ℕ) (K : Type v) [CommRing K] [IsDomain K]
          (ρ : Γ →* Matrix.GeneralLinearGroup (Fin k) K), ρ = 1) ∧
        (∀ (k : ℕ) (ρ : Γ →* unitary (Matrix (Fin k) (Fin k) ℂ)), ρ = 1) := by
  obtain ⟨F, Γ, _, _, _, _, _, _, _, _, G₁, G₂, _, _, ϕ, j₁, j₂, ψ, -, -, -, -, hj₁, hj₂,
    hamalg, -, -, hpos⟩ := exists_burgerMozes_simple_free_amalgam.{u} le_rfl
  exact ⟨F, Γ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, G₁, G₂, inferInstance, inferInstance, ϕ, j₁, j₂,
    ψ, hj₁, hj₂, hamalg, IsSimpleGroup.not_residuallyFinite_of_infinite, hpos,
    fun _ _ _ _ ρ ↦ Matrix.GeneralLinearGroup.monoidHom_eq_one_of_isSimpleGroup ρ,
    fun _ ρ ↦ Matrix.unitary_monoidHom_eq_one_of_isSimpleGroup ρ⟩

/-- **Superpolynomial Growth of Burger--Mozes Simple Lattices** (combining Burger--Mozes with
Gromov's polynomial growth theorem): in every universe `u`, there exists an infinite, finitely
generated, torsion-free simple free amalgam $\Gamma \cong F *_{G_1 \cong_\phi G_2} F$ with
positive rational $H_2^{\mathrm{MV}}$ admitting a finite symmetric generating set containing `1`
such that every such generating set has superpolynomial Cayley growth
(`Group.HasSuperpolynomialGrowthSet`) and `¬ Group.HasPolynomialGrowth Γ`. -/
@[megatheorem_corollary]
theorem exists_burgerMozes_superpolynomial_growth.{u} :
    ∃ (F Γ : Type u) (_ : Group F) (_ : IsFreeGroup F) (_ : Group.FG F) (_ : Group Γ)
      (_ : Infinite Γ) (_ : Group.FG Γ) (_ : IsMulTorsionFree Γ) (_ : IsSimpleGroup Γ)
      (G₁ G₂ : Subgroup F) (_ : G₁.FiniteIndex) (_ : G₂.FiniteIndex) (ϕ : G₁ ≃* G₂)
      (j₁ j₂ : F →* Γ) (ψ : Subgroup.AmalgamatedProduct F F G₁ G₂ ϕ ≃* Γ),
      ψ.toMonoidHom.comp (Subgroup.amalgamInl ϕ) = j₁ ∧
        ψ.toMonoidHom.comp (Subgroup.amalgamInr ϕ) = j₂ ∧
        IsGroupAmalgam.{u} G₁.subtype (G₂.subtype.comp ϕ.toMonoidHom) j₁ j₂ ∧
        0 < Module.finrank ℚ
          (AmalgamSecondRatHomology G₁.subtype (G₂.subtype.comp ϕ.toMonoidHom)) ∧
        (∃ S : Set Γ, IsFiniteSymmGenSet S) ∧
        (∀ S : Set Γ, IsFiniteSymmGenSet S → HasSuperpolynomialGrowthSet S) ∧
        ¬ HasPolynomialGrowth Γ := by
  obtain ⟨F, Γ, _, _, _, _, _, _, _, _, G₁, G₂, _, _, ϕ, j₁, j₂, ψ, -, -, -, -, hj₁, hj₂,
    hamalg, -, -, hpos⟩ := exists_burgerMozes_simple_free_amalgam.{u} le_rfl
  exact ⟨F, Γ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, G₁, G₂, inferInstance, inferInstance, ϕ, j₁, j₂,
    ψ, hj₁, hj₂, hamalg, hpos, exists_isFiniteSymmGenSet Γ,
    fun _ hS ↦ hasSuperpolynomialGrowthSet_of_infinite_of_isSimpleGroup hS,
    not_hasPolynomialGrowth_of_infinite_of_isSimpleGroup Γ⟩

/-- **Combined Homological, Residual, Linear, Unitary, and Growth Rigidity of Burger--Mozes
Simple Tree-Product Lattices**: for every rank threshold $f_0 \ge 3$ and universes `u, v`, there
exists a single infinite, finitely generated, torsion-free, simple cocompact tree-product lattice
$\Gamma \cong F *_{G_1 \cong_\phi G_2} F$ simultaneously exhibiting:
- rank and index thresholds $f_0 \le \mathrm{rank}(F)$, $4 \le [F : G_1] = [F : G_2]$, and
  $2\,\mathrm{rank}(F) < \mathrm{rank}(G_1)$;
- exact rational Mayer--Vietoris second homology dimension
  $\dim_{\mathbb{Q}} H_2^{\mathrm{MV}} = ([F : G_1] - 2)(\mathrm{rank}(F) - 1) - 1 \ge 3 > 0$;
- non-residual finiteness (`¬ Group.ResiduallyFinite Γ`);
- triviality of every domain-linear representation $\Gamma \to^* \mathrm{GL}_k(K)$ (`K : Type v`)
  and every complex unitary representation $\Gamma \to^* \mathrm{U}_k(\mathbb{C})$;
- superpolynomial Cayley growth on every finite symmetric generating set containing `1` and failure
  of polynomial word growth (`¬ Group.HasPolynomialGrowth Γ`). -/
@[megatheorem_corollary]
theorem exists_burgerMozes_simple_lattice_rigidity.{u, v} {f₀ : ℕ} (hf₀ : 3 ≤ f₀) :
    ∃ (F Γ V₁ V₂ : Type u) (_ : Group F) (_ : IsFreeGroup F) (_ : Group.FG F) (_ : Group Γ)
      (_ : Infinite Γ) (_ : Group.FG Γ) (_ : IsMulTorsionFree Γ) (_ : IsSimpleGroup Γ)
      (G₁ G₂ : Subgroup F) (_ : G₁.FiniteIndex) (_ : G₂.FiniteIndex) (ϕ : G₁ ≃* G₂)
      (j₁ j₂ : F →* Γ) (ψ : Subgroup.AmalgamatedProduct F F G₁ G₂ ϕ ≃* Γ)
      (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂) (d₁ d₂ : ℕ)
      (α₁ : Γ →* (T₁ ≃g T₁)) (α₂ : Γ →* (T₂ ≃g T₂)),
      f₀ ≤ Group.rank F ∧ 4 ≤ G₁.index ∧ G₁.index = G₂.index ∧
        2 * Group.rank F < Group.rank G₁ ∧
        ψ.toMonoidHom.comp (Subgroup.amalgamInl ϕ) = j₁ ∧
        ψ.toMonoidHom.comp (Subgroup.amalgamInr ϕ) = j₂ ∧
        IsGroupAmalgam.{u} G₁.subtype (G₂.subtype.comp ϕ.toMonoidHom) j₁ j₂ ∧
        IsFreeCocompactTreeProductAction T₁ T₂ d₁ d₂ α₁ α₂ ∧
        Module.finrank ℚ
          (AmalgamSecondRatHomology G₁.subtype (G₂.subtype.comp ϕ.toMonoidHom)) =
            (G₁.index - 2) * (Group.rank F - 1) - 1 ∧
        3 ≤ Module.finrank ℚ
          (AmalgamSecondRatHomology G₁.subtype (G₂.subtype.comp ϕ.toMonoidHom)) ∧
        0 < Module.finrank ℚ
          (AmalgamSecondRatHomology G₁.subtype (G₂.subtype.comp ϕ.toMonoidHom)) ∧
        ¬ Group.ResiduallyFinite Γ ∧
        (∀ (k : ℕ) (K : Type v) [CommRing K] [IsDomain K]
          (ρ : Γ →* Matrix.GeneralLinearGroup (Fin k) K), ρ = 1) ∧
        (∀ (k : ℕ) (ρ : Γ →* unitary (Matrix (Fin k) (Fin k) ℂ)), ρ = 1) ∧
        (∃ S : Set Γ, IsFiniteSymmGenSet S) ∧
        (∀ S : Set Γ, IsFiniteSymmGenSet S → HasSuperpolynomialGrowthSet S) ∧
        ¬ HasPolynomialGrowth Γ := by
  obtain ⟨F, Γ, V₁, V₂, _, _, _, _, _, _, _, _, G₁, G₂, _, _, ϕ, j₁, j₂, ψ, T₁, T₂, d₁, d₂,
    α₁, α₂, hf, hd, hind, hgt, hj₁, hj₂, hamalg, hact, hfinrank, hge3, hpos⟩ :=
    exists_amalgam_homology_of_burgerMozesSimpleTreeLattice burgerMozesSimpleTreeLattice.{u} hf₀
  exact ⟨F, Γ, V₁, V₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, G₁, G₂, inferInstance, inferInstance, ϕ, j₁, j₂,
    ψ, T₁, T₂, d₁, d₂, α₁, α₂, hf, hd, hind, hgt, hj₁, hj₂, hamalg, hact, hfinrank, hge3, hpos,
    IsSimpleGroup.not_residuallyFinite_of_infinite,
    fun _ _ _ _ ρ ↦ Matrix.GeneralLinearGroup.monoidHom_eq_one_of_isSimpleGroup ρ,
    fun _ ρ ↦ Matrix.unitary_monoidHom_eq_one_of_isSimpleGroup ρ,
    exists_isFiniteSymmGenSet Γ,
    fun _ hS ↦ hasSuperpolynomialGrowthSet_of_infinite_of_isSimpleGroup hS,
    not_hasPolynomialGrowth_of_infinite_of_isSimpleGroup Γ⟩

end CanonicalMegatheorem

end Group
