module

public import PaperLib.Combinatorics.SimpleGraph.GrassmannGraph
public import PaperLib.LinearAlgebra.GeneralLinearGroup.ParabolicSubgroup
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import Mathlib.GroupTheory.GroupAction.Primitive

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Projection

/-!
# General Linear Group Action and Primitivity on Grassmannians

Over a semiring $F$, the general linear group $\mathrm{GL}_F(V)$ acts on the lattice of
$F$-submodules of $V$ by pushforward $g \cdot W = g(W)$, preserving $k$-dimensional slices
$\mathcal{G}_k(V) = \{W \le_F V \mid \dim_F W = k\}$ and identifying point stabilizers with
the parabolic subgroups `submoduleStabilizer W`. Over a division ring $F$ and finite-dimensional
left vector space $V$:
1. $\mathrm{GL}_F(V)$ acts by graph automorphisms on the Grassmann graph $J_F(V, k)$ and acts
   transitively on every $k$-Grassmannian $\mathcal{G}_k(V)$, making $J_F(V, k)$
   vertex-transitive.
2. When $1 \le k < \dim_F V$, any nontrivial block of imprimitivity containing $W$ is closed under
   a transvection fixing a second block member $W'$, hence contains a neighbor of $W$ in
   $J_F(V, k)$; local stabilizer transitivity on $J_F(V, k)$-neighbors and connectedness of
   $J_F(V, k)$ then force the block to be all of $\mathcal{G}_k(V)$. Thus $\mathrm{GL}_F(V)$ acts
   preprimitively on $\mathcal{G}_k(V)$ for every $k \in \mathbb{N}$ (including degenerate $k = 0$
   and $k \ge \dim_F V$).
3. By Wielandt's criterion (`MulAction.isCoatom_stabilizer_iff_preprimitive`), every proper
   nonzero parabolic subgroup `submoduleStabilizer W` ($1 \le \dim_F W < \dim_F V$) is a maximal
   subgroup (`IsCoatom`) of $\mathrm{GL}_F(V)$.

## Main declarations

* `LinearMap.GeneralLinearGroup.GrassmannAction.instMulActionSubmodule`,
  `LinearMap.GeneralLinearGroup.smul_submodule_def`,
  `LinearMap.GeneralLinearGroup.coe_smul_submodule`,
  `LinearMap.GeneralLinearGroup.mem_smul_submodule_iff`,
  `LinearMap.GeneralLinearGroup.stabilizer_submodule_eq_submoduleStabilizer`: scoped
  $\mathrm{GL}_F(V)$-action on `Submodule F V` and stabilizer identification with
  `submoduleStabilizer`.
* `LinearMap.GeneralLinearGroup.GrassmannAction.instMulActionFinrankSlice`,
  `LinearMap.GeneralLinearGroup.coe_smul_finrankSlice`,
  `LinearMap.GeneralLinearGroup.finrankSlice_smul_ext_iff`,
  `LinearMap.GeneralLinearGroup.stabilizer_finrankSlice_eq_submoduleStabilizer`: scoped
  $\mathrm{GL}_F(V)$-action on `{W : Submodule F V // Module.finrank F W = k}` and stabilizer
  identification.
* `LinearMap.GeneralLinearGroup.grassmannGraphIsoOfGL`,
  `LinearMap.GeneralLinearGroup.grassmannGraphIsoOfGL_def`,
  `LinearMap.GeneralLinearGroup.grassmannGraphIsoOfGL_apply_val`,
  `LinearMap.GeneralLinearGroup.grassmannGraphIsoOfGL_symm_apply_val`,
  `LinearMap.GeneralLinearGroup.grassmannGraphIsoOfGL_apply_eq_smul`,
  `LinearMap.GeneralLinearGroup.grassmannGraph_isVertexTransitive`,
  `LinearMap.GeneralLinearGroup.grassmannGraph_isPseudoCograph_iff_isCograph`: Grassmann graph
  automorphisms, vertex-transitivity, and pseudo-cograph rigidity of
  `SimpleGraph.grassmannGraph F V k`.
* `LinearMap.GeneralLinearGroup.isPretransitive_finrankSlice`,
  `LinearMap.GeneralLinearGroup.isPreprimitive_finrankSlice`: pretransitivity and
  transvection-based preprimitivity of $\mathrm{GL}_F(V)$ on $k$-dimensional Grassmannians.
* `LinearMap.GeneralLinearGroup.nontrivial_finrankSlice_of_lt`,
  `LinearMap.GeneralLinearGroup.isCoatom_submoduleStabilizer`: nontriviality of proper nonzero
  Grassmannians and maximality of proper nonzero parabolic subgroups `submoduleStabilizer W`.
* Concrete examples on `Fin 3 → ZMod 2` illustrating maximality, sharpness of the dimension
  bounds, and Grassmann graph vertex-transitivity.

## Implementation notes

Declarations are placed in `LinearMap.GeneralLinearGroup` to extend Mathlib's general linear group
API consistently with `PaperLib.LinearAlgebra.GeneralLinearGroup.ParabolicSubgroup`, using scoped
`MulAction` instances in `LinearMap.GeneralLinearGroup.GrassmannAction` to avoid global instance
conflicts.
-/

public section

namespace LinearMap.GeneralLinearGroup

/-! ### 1. Scoped `GL` Actions on Submodules and Grassmannian Slices -/

namespace GrassmannAction

section Semiring

variable {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V]

/-- Scoped left action of `GeneralLinearGroup F V` on `Submodule F V` via pushforward
`g • W = W.map (g : V →ₗ[F] V)`. -/
scoped instance instMulActionSubmodule :
    MulAction (GeneralLinearGroup F V) (Submodule F V) where
  smul g W := W.map (g : V →ₗ[F] V)
  one_smul _ := Submodule.map_id _
  mul_smul g h W := by
    change W.map ((g : V →ₗ[F] V) ∘ₗ (h : V →ₗ[F] V)) =
      (W.map (h : V →ₗ[F] V)).map (g : V →ₗ[F] V)
    exact Submodule.map_comp (h : V →ₗ[F] V) (g : V →ₗ[F] V) W

/-- Scoped left action of `GeneralLinearGroup F V` on the $k$-Grassmannian slice
`{W : Submodule F V // Module.finrank F W = k}`. -/
scoped instance instMulActionFinrankSlice {k : ℕ} :
    MulAction (GeneralLinearGroup F V) {W : Submodule F V // Module.finrank F W = k} where
  smul g W := ⟨W.1.map (g : V →ₗ[F] V),
    (LinearEquiv.finrank_map_eq g.toLinearEquiv W.1).trans W.2⟩
  one_smul W := Subtype.ext (Submodule.map_id W.1)
  mul_smul g h W := Subtype.ext <| by
    change W.1.map ((g : V →ₗ[F] V) ∘ₗ (h : V →ₗ[F] V)) =
      (W.1.map (h : V →ₗ[F] V)).map (g : V →ₗ[F] V)
    exact Submodule.map_comp (h : V →ₗ[F] V) (g : V →ₗ[F] V) W.1

end Semiring

end GrassmannAction

section ScopedActionAPI

open scoped LinearMap.GeneralLinearGroup.GrassmannAction

variable {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V]

/-- Definitional unfolding of the scoped `GeneralLinearGroup F V` action on `Submodule F V`. -/
theorem smul_submodule_def (g : GeneralLinearGroup F V) (W : Submodule F V) :
    g • W = W.map (g : V →ₗ[F] V) := by
  rfl

/-- Underlying set of a `GeneralLinearGroup F V`-translate of a submodule. -/
theorem coe_smul_submodule (g : GeneralLinearGroup F V) (W : Submodule F V) :
    ((g • W : Submodule F V) : Set V) = (g : V →ₗ[F] V) '' (W : Set V) := by
  exact Submodule.map_coe _ _

scoped[LinearMap.GeneralLinearGroup.GrassmannAction] attribute [simp] coe_smul_submodule

/-- Membership characterization for the scoped `GeneralLinearGroup F V` action on submodules. -/
theorem mem_smul_submodule_iff (g : GeneralLinearGroup F V) (W : Submodule F V) (x : V) :
    x ∈ g • W ↔ (↑g⁻¹ : V →ₗ[F] V) x ∈ W := by
  change x ∈ W.map (g.toLinearEquiv : V →ₗ[F] V) ↔ g.toLinearEquiv.symm x ∈ W
  exact Submodule.mem_map_equiv (e := g.toLinearEquiv) W

scoped[LinearMap.GeneralLinearGroup.GrassmannAction] attribute [simp] mem_smul_submodule_iff

/-- The point stabilizer of `W : Submodule F V` under the scoped `GeneralLinearGroup F V` action
equals `submoduleStabilizer W`. -/
theorem stabilizer_submodule_eq_submoduleStabilizer (W : Submodule F V) :
    MulAction.stabilizer (GeneralLinearGroup F V) W = submoduleStabilizer W := by
  ext g
  rw [MulAction.mem_stabilizer_iff, mem_submoduleStabilizer_iff, smul_submodule_def]

scoped[LinearMap.GeneralLinearGroup.GrassmannAction]
  attribute [simp] stabilizer_submodule_eq_submoduleStabilizer

/-- Underlying submodule of `g • W` for `W : {W : Submodule F V // Module.finrank F W = k}`. -/
theorem coe_smul_finrankSlice {k : ℕ} (g : GeneralLinearGroup F V)
    (W : {W : Submodule F V // Module.finrank F W = k}) :
    (g • W).1 = W.1.map (g : V →ₗ[F] V) := by
  rfl

scoped[LinearMap.GeneralLinearGroup.GrassmannAction] attribute [simp] coe_smul_finrankSlice

/-- Extensionality for `g • W₁ = W₂` in the $k$-Grassmannian slice. -/
theorem finrankSlice_smul_ext_iff {k : ℕ} (g : GeneralLinearGroup F V)
    (W₁ W₂ : {W : Submodule F V // Module.finrank F W = k}) :
    g • W₁ = W₂ ↔ W₁.1.map (g : V →ₗ[F] V) = W₂.1 :=
  Subtype.ext_iff

/-- The point stabilizer of `W : {W : Submodule F V // Module.finrank F W = k}` under the
scoped `GeneralLinearGroup F V` action equals `submoduleStabilizer W.1`. -/
theorem stabilizer_finrankSlice_eq_submoduleStabilizer {k : ℕ}
    (W : {W : Submodule F V // Module.finrank F W = k}) :
    MulAction.stabilizer (GeneralLinearGroup F V) W = submoduleStabilizer W.1 := by
  ext g
  rw [MulAction.mem_stabilizer_iff, finrankSlice_smul_ext_iff, mem_submoduleStabilizer_iff]

scoped[LinearMap.GeneralLinearGroup.GrassmannAction]
  attribute [simp] stabilizer_finrankSlice_eq_submoduleStabilizer

end ScopedActionAPI

/-! ### 2. Grassmann Graph Automorphisms and Pretransitivity -/

section GraphIsoAndTransitivity

open scoped LinearMap.GeneralLinearGroup.GrassmannAction

section GraphIso

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- Graph automorphism of `SimpleGraph.grassmannGraph F V k` induced by
`g : GeneralLinearGroup F V`. -/
def grassmannGraphIsoOfGL (k : ℕ) (g : GeneralLinearGroup F V) :
    SimpleGraph.grassmannGraph F V k ≃g SimpleGraph.grassmannGraph F V k :=
  g.toLinearEquiv.grassmannGraphIso k

/-- Definitional unfolding of `grassmannGraphIsoOfGL`. -/
theorem grassmannGraphIsoOfGL_def (k : ℕ) (g : GeneralLinearGroup F V) :
    grassmannGraphIsoOfGL k g = g.toLinearEquiv.grassmannGraphIso k := by
  rfl

/-- Action of `grassmannGraphIsoOfGL` on underlying submodules. -/
@[simp, grind =]
theorem grassmannGraphIsoOfGL_apply_val (k : ℕ) (g : GeneralLinearGroup F V)
    (W : {W : Submodule F V // Module.finrank F W = k}) :
    (grassmannGraphIsoOfGL k g W).1 = W.1.map (g : V →ₗ[F] V) := by
  rfl

/-- Action of `(grassmannGraphIsoOfGL k g).symm` on underlying submodules. -/
@[simp, grind =]
theorem grassmannGraphIsoOfGL_symm_apply_val (k : ℕ) (g : GeneralLinearGroup F V)
    (W : {W : Submodule F V // Module.finrank F W = k}) :
    ((grassmannGraphIsoOfGL k g).symm W).1 = W.1.map (↑g⁻¹ : V →ₗ[F] V) := by
  rw [grassmannGraphIsoOfGL_def, LinearEquiv.grassmannGraphIso_symm_apply_val]
  congr 1

/-- `grassmannGraphIsoOfGL k g` agrees with the scoped `GeneralLinearGroup F V` action. -/
theorem grassmannGraphIsoOfGL_apply_eq_smul (k : ℕ) (g : GeneralLinearGroup F V)
    (W : {W : Submodule F V // Module.finrank F W = k}) :
    grassmannGraphIsoOfGL k g W = g • W := by
  exact Subtype.ext (grassmannGraphIsoOfGL_apply_val k g W)

end GraphIso

/-- Over any division ring `F` and finite-dimensional left vector space `V`,
`GeneralLinearGroup F V` acts pretransitively on `{W : Submodule F V // Module.finrank F W = k}`
for every `k : ℕ`. -/
theorem isPretransitive_finrankSlice (F V : Type*) [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (k : ℕ) :
    MulAction.IsPretransitive (GeneralLinearGroup F V)
      {W : Submodule F V // Module.finrank F W = k} where
  exists_smul_eq W₁ W₂ := by
    obtain ⟨C₁, hC₁⟩ := Submodule.exists_isCompl W₁.1
    obtain ⟨C₂, hC₂⟩ := Submodule.exists_isCompl W₂.1
    have hdim₁ := Submodule.finrank_sup_add_finrank_inf_eq W₁.1 C₁
    rw [hC₁.sup_eq_top, hC₁.inf_eq_bot, finrank_top, finrank_bot, add_zero, W₁.2] at hdim₁
    have hdim₂ := Submodule.finrank_sup_add_finrank_inf_eq W₂.1 C₂
    rw [hC₂.sup_eq_top, hC₂.inf_eq_bot, finrank_top, finrank_bot, add_zero, W₂.2] at hdim₂
    have hdimC : Module.finrank F C₁ = Module.finrank F C₂ := by omega
    let eW : W₁.1 ≃ₗ[F] W₂.1 := LinearEquiv.ofFinrankEq W₁.1 W₂.1 (W₁.2.trans W₂.2.symm)
    let eC : C₁ ≃ₗ[F] C₂ := LinearEquiv.ofFinrankEq C₁ C₂ hdimC
    let e : V ≃ₗ[F] V :=
      (W₁.1.prodEquivOfIsCompl C₁ hC₁).symm.trans
        ((eW.prodCongr eC).trans (W₂.1.prodEquivOfIsCompl C₂ hC₂))
    refine ⟨ofLinearEquiv e, (finrankSlice_smul_ext_iff _ _ _).mpr ?_⟩
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      have heq : (ofLinearEquiv e : V →ₗ[F] V) x =
          (W₂.1.prodEquivOfIsCompl C₂ hC₂) ((eW.prodCongr eC)
            ((W₁.1.prodEquivOfIsCompl C₁ hC₁).symm x)) := rfl
      rw [heq, Submodule.prodEquivOfIsCompl_symm_apply_left W₁.1 C₁ hC₁ ⟨x, hx⟩,
        LinearEquiv.prodCongr_apply, map_zero, Submodule.coe_prodEquivOfIsCompl',
        ZeroMemClass.coe_zero, add_zero]
      exact (eW ⟨x, hx⟩).2
    · rw [show (ofLinearEquiv e : V →ₗ[F] V) = (e : V →ₗ[F] V) from rfl,
        LinearEquiv.finrank_map_eq, W₁.2, W₂.2]

/-- Every Grassmann graph `SimpleGraph.grassmannGraph F V k` over a finite-dimensional left
vector space over a division ring is vertex-transitive. -/
theorem grassmannGraph_isVertexTransitive (F V : Type*) [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (k : ℕ) :
    (SimpleGraph.grassmannGraph F V k).IsVertexTransitive := by
  have : MulAction.IsPretransitive (GeneralLinearGroup F V)
      {W : Submodule F V // Module.finrank F W = k} := isPretransitive_finrankSlice F V k
  intro W₁ W₂
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (GeneralLinearGroup F V) W₁ W₂
  exact ⟨grassmannGraphIsoOfGL k g,
    (grassmannGraphIsoOfGL_apply_eq_smul k g W₁).trans hg⟩

/-- By vertex-transitive rigidity of pseudo-cographs, `SimpleGraph.grassmannGraph F V k` is a
pseudo-cograph if and only if it is already a cograph. -/
theorem grassmannGraph_isPseudoCograph_iff_isCograph (F V : Type*) [DivisionRing F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (k : ℕ) :
    (SimpleGraph.grassmannGraph F V k).IsPseudoCograph ↔
      (SimpleGraph.grassmannGraph F V k).IsCograph :=
  (grassmannGraph_isVertexTransitive F V k).isPseudoCograph_iff_isCograph

end GraphIsoAndTransitivity

/-! ### 3. Preprimitivity on Grassmannians and Maximality of Parabolic Subgroups -/

section PrimitivityAndMaximality

open scoped LinearMap.GeneralLinearGroup.GrassmannAction Pointwise

private noncomputable def supProdEquivOfDisjoint {F V : Type*} [Ring F] [AddCommGroup V]
    [Module F V] {P Q : Submodule F V} (hPQ : Disjoint P Q) :
    (P × Q) ≃ₗ[F] ↥(P ⊔ Q) :=
  LinearEquiv.ofBijective
    ((P.subtype.coprod Q.subtype).codRestrict (P ⊔ Q) fun x ↦
      Submodule.add_mem _ (Submodule.mem_sup_left x.1.2) (Submodule.mem_sup_right x.2.2))
    ⟨fun ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ h ↦ by
        have hv : (p₁ : V) + (q₁ : V) = (p₂ : V) + (q₂ : V) := congrArg Subtype.val h
        have hsub : (p₁ : V) - (p₂ : V) = (q₂ : V) - (q₁ : V) :=
          sub_eq_sub_iff_add_eq_add.mpr (hv.trans (add_comm _ _))
        have hpq : (p₁ : V) - (p₂ : V) ∈ P ⊓ Q :=
          ⟨P.sub_mem p₁.2 p₂.2, hsub ▸ Q.sub_mem q₂.2 q₁.2⟩
        rw [hPQ.eq_bot, Submodule.mem_bot] at hpq
        have hp : (p₁ : V) = (p₂ : V) := sub_eq_zero.mp hpq
        have hq : (q₂ : V) = (q₁ : V) := sub_eq_zero.mp (hsub.symm.trans hpq)
        exact Prod.ext (Subtype.ext hp) (Subtype.ext hq.symm),
      fun ⟨x, hx⟩ ↦ by
        obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hx
        exact ⟨⟨⟨p, hp⟩, ⟨q, hq⟩⟩, Subtype.ext rfl⟩⟩

private lemma supProdEquivOfDisjoint_apply {F V : Type*} [Ring F] [AddCommGroup V] [Module F V]
    {P Q : Submodule F V} (hPQ : Disjoint P Q) (p : P) (q : Q) :
    ((supProdEquivOfDisjoint hPQ (p, q) : ↥(P ⊔ Q)) : V) = (p : V) + (q : V) := rfl

private lemma exists_smul_eq_and_smul_eq_of_adj {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {k : ℕ}
    {A A₁ A₂ : {W : Submodule F V // Module.finrank F W = k}}
    (h1 : (SimpleGraph.grassmannGraph F V k).Adj A A₁)
    (h2 : (SimpleGraph.grassmannGraph F V k).Adj A A₂) :
    ∃ g : GeneralLinearGroup F V, g • A = A ∧ g • A₁ = A₂ := by
  have hadj1 : Module.finrank F ↥(A.1 ⊓ A₁.1) + 1 = k :=
    (SimpleGraph.grassmannGraph_adj A A₁).mp h1
  have hadj2 : Module.finrank F ↥(A.1 ⊓ A₂.1) + 1 = k :=
    (SimpleGraph.grassmannGraph_adj A A₂).mp h2
  set I₁ := A.1 ⊓ A₁.1
  set I₂ := A.1 ⊓ A₂.1
  have hnotA1 : ¬ A.1 ≤ I₁ := fun h ↦ by
    have := (Submodule.finrank_mono h).trans_eq (by omega : Module.finrank F I₁ = k - 1)
    rw [A.2] at this; omega
  have hnotA2 : ¬ A.1 ≤ I₂ := fun h ↦ by
    have := (Submodule.finrank_mono h).trans_eq (by omega : Module.finrank F I₂ = k - 1)
    rw [A.2] at this; omega
  obtain ⟨x₁, hx₁A, hx₁I⟩ := IsConcreteLE.not_le_iff_exists.mp hnotA1
  obtain ⟨x₂, hx₂A, hx₂I⟩ := IsConcreteLE.not_le_iff_exists.mp hnotA2
  have hx₁_ne : x₁ ≠ 0 := fun h ↦ hx₁I (h ▸ I₁.zero_mem)
  have hx₂_ne : x₂ ≠ 0 := fun h ↦ hx₂I (h ▸ I₂.zero_mem)
  have hIx1_disj : Disjoint I₁ (F ∙ x₁) := Submodule.disjoint_span_singleton_of_notMem hx₁I
  have hIx2_disj : Disjoint I₂ (F ∙ x₂) := Submodule.disjoint_span_singleton_of_notMem hx₂I
  have hAx1 : I₁ ⊔ F ∙ x₁ = A.1 :=
    Submodule.sup_span_singleton_eq_of_le_of_finrank_eq inf_le_left hx₁A hx₁I
      (by rw [A.2]; omega)
  have hAx2 : I₂ ⊔ F ∙ x₂ = A.1 :=
    Submodule.sup_span_singleton_eq_of_le_of_finrank_eq inf_le_left hx₂A hx₂I
      (by rw [A.2]; omega)
  let eI : I₁ ≃ₗ[F] I₂ := LinearEquiv.ofFinrankEq I₁ I₂ (by omega)
  let ex : (F ∙ x₁) ≃ₗ[F] (F ∙ x₂) :=
    (LinearEquiv.toSpanNonzeroSingleton F V x₁ hx₁_ne).symm.trans
      (LinearEquiv.toSpanNonzeroSingleton F V x₂ hx₂_ne)
  let eA1 : (I₁ × ↥(F ∙ x₁)) ≃ₗ[F] A.1 :=
    (supProdEquivOfDisjoint hIx1_disj).trans (LinearEquiv.ofEq _ _ hAx1)
  let eA2 : (I₂ × ↥(F ∙ x₂)) ≃ₗ[F] A.1 :=
    (supProdEquivOfDisjoint hIx2_disj).trans (LinearEquiv.ofEq _ _ hAx2)
  let eA : A.1 ≃ₗ[F] A.1 := eA1.symm.trans ((eI.prodCongr ex).trans eA2)
  have hnot1 : ¬ A₁.1 ≤ I₁ := fun h ↦ by
    have := (Submodule.finrank_mono h).trans_eq (by omega : Module.finrank F I₁ = k - 1)
    rw [A₁.2] at this; omega
  have hnot2 : ¬ A₂.1 ≤ I₂ := fun h ↦ by
    have := (Submodule.finrank_mono h).trans_eq (by omega : Module.finrank F I₂ = k - 1)
    rw [A₂.2] at this; omega
  obtain ⟨v₁, hv₁A1, hv₁I⟩ := IsConcreteLE.not_le_iff_exists.mp hnot1
  obtain ⟨v₂, hv₂A2, hv₂I⟩ := IsConcreteLE.not_le_iff_exists.mp hnot2
  have hv₁A : v₁ ∉ A.1 := fun h ↦ hv₁I ⟨h, hv₁A1⟩
  have hv₂A : v₂ ∉ A.1 := fun h ↦ hv₂I ⟨h, hv₂A2⟩
  have hv₁_ne : v₁ ≠ 0 := fun h ↦ hv₁A (h ▸ A.1.zero_mem)
  have hv₂_ne : v₂ ≠ 0 := fun h ↦ hv₂A (h ▸ A.1.zero_mem)
  have hA₁_eq : I₁ ⊔ F ∙ v₁ = A₁.1 :=
    Submodule.sup_span_singleton_eq_of_le_of_finrank_eq inf_le_right hv₁A1 hv₁I
      (by rw [A₁.2]; omega)
  have hA₂_eq : I₂ ⊔ F ∙ v₂ = A₂.1 :=
    Submodule.sup_span_singleton_eq_of_le_of_finrank_eq inf_le_right hv₂A2 hv₂I
      (by rw [A₂.2]; omega)
  have hAv1_disj : Disjoint A.1 (F ∙ v₁) := Submodule.disjoint_span_singleton_of_notMem hv₁A
  have hAv2_disj : Disjoint A.1 (F ∙ v₂) := Submodule.disjoint_span_singleton_of_notMem hv₂A
  obtain ⟨C₁, hC₁⟩ := Submodule.exists_isCompl (A.1 ⊔ F ∙ v₁)
  obtain ⟨C₂, hC₂⟩ := Submodule.exists_isCompl (A.1 ⊔ F ∙ v₂)
  have hdimM1 : Module.finrank F ↥(A.1 ⊔ F ∙ v₁) = k + 1 := by
    rw [Submodule.finrank_sup_span_singleton hv₁A, A.2]
  have hdimM2 : Module.finrank F ↥(A.1 ⊔ F ∙ v₂) = k + 1 := by
    rw [Submodule.finrank_sup_span_singleton hv₂A, A.2]
  have hdimC1 := Submodule.finrank_sup_add_finrank_inf_eq (A.1 ⊔ F ∙ v₁) C₁
  rw [hC₁.sup_eq_top, hC₁.inf_eq_bot, finrank_top, finrank_bot, add_zero, hdimM1] at hdimC1
  have hdimC2 := Submodule.finrank_sup_add_finrank_inf_eq (A.1 ⊔ F ∙ v₂) C₂
  rw [hC₂.sup_eq_top, hC₂.inf_eq_bot, finrank_top, finrank_bot, add_zero, hdimM2] at hdimC2
  let ev : (F ∙ v₁) ≃ₗ[F] (F ∙ v₂) :=
    (LinearEquiv.toSpanNonzeroSingleton F V v₁ hv₁_ne).symm.trans
      (LinearEquiv.toSpanNonzeroSingleton F V v₂ hv₂_ne)
  let eC : C₁ ≃ₗ[F] C₂ := LinearEquiv.ofFinrankEq C₁ C₂ (by omega)
  let Φ₁ : ((A.1 × ↥(F ∙ v₁)) × C₁) ≃ₗ[F] V :=
    ((supProdEquivOfDisjoint hAv1_disj).prodCongr (LinearEquiv.refl F C₁)).trans
      ((A.1 ⊔ F ∙ v₁).prodEquivOfIsCompl C₁ hC₁)
  let Φ₂ : ((A.1 × ↥(F ∙ v₂)) × C₂) ≃ₗ[F] V :=
    ((supProdEquivOfDisjoint hAv2_disj).prodCongr (LinearEquiv.refl F C₂)).trans
      ((A.1 ⊔ F ∙ v₂).prodEquivOfIsCompl C₂ hC₂)
  let e : V ≃ₗ[F] V := Φ₁.symm.trans (((eA.prodCongr ev).prodCongr eC).trans Φ₂)
  have he_A : ∀ a : A.1, e a.1 = (eA a).1 := fun a ↦ by
    have hpre : Φ₁ ((a, 0), 0) = a.1 := by
      simp [Φ₁, supProdEquivOfDisjoint_apply]
    have hsym : Φ₁.symm a.1 = ((a, 0), 0) := Φ₁.symm_apply_eq.mpr hpre.symm
    change Φ₂ (((eA.prodCongr ev).prodCongr eC) (Φ₁.symm a.1)) = (eA a).1
    rw [hsym]
    simp [Φ₂, supProdEquivOfDisjoint_apply]
  have he_v1 : ∀ z : ↥(F ∙ v₁), e z.1 = (ev z).1 := fun z ↦ by
    have hpre : Φ₁ ((0, z), 0) = z.1 := by
      simp [Φ₁, supProdEquivOfDisjoint_apply]
    have hsym : Φ₁.symm z.1 = ((0, z), 0) := Φ₁.symm_apply_eq.mpr hpre.symm
    change Φ₂ (((eA.prodCongr ev).prodCongr eC) (Φ₁.symm z.1)) = (ev z).1
    rw [hsym]
    simp [Φ₂, supProdEquivOfDisjoint_apply]
  have heA_I1 : ∀ y : I₁, ((eA ⟨y.1, (inf_le_left : I₁ ≤ A.1) y.2⟩ : A.1) : V) = (eI y).1 :=
    fun y ↦ by
      have hpre : eA1 (y, 0) = ⟨y.1, (inf_le_left : I₁ ≤ A.1) y.2⟩ := Subtype.ext <| by
        simp [eA1, supProdEquivOfDisjoint_apply]
      have hsym : eA1.symm ⟨y.1, (inf_le_left : I₁ ≤ A.1) y.2⟩ = (y, 0) :=
        eA1.symm_apply_eq.mpr hpre.symm
      change ((eA2 ((eI.prodCongr ex) (eA1.symm ⟨y.1, _⟩)) : A.1) : V) = (eI y).1
      rw [hsym]
      simp [eA2, supProdEquivOfDisjoint_apply]
  refine ⟨ofLinearEquiv e, (finrankSlice_smul_ext_iff _ _ _).mpr ?_,
      (finrankSlice_smul_ext_iff _ _ _).mpr ?_⟩
  · refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨a, ha, rfl⟩
      change e a ∈ A.1
      rw [he_A ⟨a, ha⟩]
      exact (eA ⟨a, ha⟩).2
    · rw [show (ofLinearEquiv e : V →ₗ[F] V) = (e : V →ₗ[F] V) from rfl,
        LinearEquiv.finrank_map_eq, A.2]
  · refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      rw [← hA₁_eq, SetLike.mem_coe, Submodule.mem_sup] at hw
      obtain ⟨y, hy, z, hz, rfl⟩ := hw
      have hey : (ofLinearEquiv e : V →ₗ[F] V) y ∈ A₂.1 := by
        change e y ∈ A₂.1
        rw [he_A ⟨y, (inf_le_left : I₁ ≤ A.1) hy⟩, heA_I1 ⟨y, hy⟩]
        exact (inf_le_right : I₂ ≤ A₂.1) (eI ⟨y, hy⟩).2
      have hez : (ofLinearEquiv e : V →ₗ[F] V) z ∈ A₂.1 := by
        change e z ∈ A₂.1
        rw [he_v1 ⟨z, hz⟩, ← hA₂_eq]
        exact Submodule.mem_sup_right (ev ⟨z, hz⟩).2
      exact (map_add (ofLinearEquiv e : V →ₗ[F] V) y z) ▸ A₂.1.add_mem hey hez
    · rw [show (ofLinearEquiv e : V →ₗ[F] V) = (e : V →ₗ[F] V) from rfl,
        LinearEquiv.finrank_map_eq, A₁.2, A₂.2]

private lemma exists_adj_mem_of_ne_mem {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {k : ℕ} (hk1 : 1 ≤ k)
    {B : Set {W : Submodule F V // Module.finrank F W = k}}
    (hB : MulAction.IsBlock (GeneralLinearGroup F V) B)
    {W W' : {W : Submodule F V // Module.finrank F W = k}}
    (hWB : W ∈ B) (hW'B : W' ∈ B) (hne : W' ≠ W) :
    ∃ W₁ ∈ B, (SimpleGraph.grassmannGraph F V k).Adj W W₁ := by
  let I₀ := (W.1 ⊓ W'.1).comap W.1.subtype
  have hI₀_dim : Module.finrank F I₀ = Module.finrank F ↥(W.1 ⊓ W'.1) :=
    (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq
  have hlt_inf : Module.finrank F ↥(W.1 ⊓ W'.1) < k := by
    by_contra! hge
    have h1 := Submodule.eq_of_le_of_finrank_eq (inf_le_left : W.1 ⊓ W'.1 ≤ W.1)
      (by have := Submodule.finrank_mono (inf_le_left : W.1 ⊓ W'.1 ≤ W.1); rw [W.2] at *; omega)
    have h2 := Submodule.eq_of_le_of_finrank_eq (inf_le_right : W.1 ⊓ W'.1 ≤ W'.1)
      (by have := Submodule.finrank_mono (inf_le_right : W.1 ⊓ W'.1 ≤ W'.1)
          rw [W'.2] at *; omega)
    exact hne (Subtype.ext (h2.symm.trans h1))
  obtain ⟨H₀, hH₀_dim, hH₀_inf⟩ := Submodule.exists_finrank_eq_add_and_inf_eq I₀ I₀ le_rfl
    (by rw [W.2, hI₀_dim]; omega :
      (k - 1) - Module.finrank F I₀ ≤ Module.finrank F W.1 - Module.finrank F I₀)
  let H := H₀.map W.1.subtype
  have hH_le : H ≤ W.1 := Submodule.map_subtype_le W.1 H₀
  have hinf_le_H : W.1 ⊓ W'.1 ≤ H := by
    have hm := Submodule.map_mono (f := W.1.subtype)
      (hH₀_inf ▸ (inf_le_left : H₀ ⊓ I₀ ≤ H₀) : I₀ ≤ H₀)
    rwa [Submodule.map_comap_subtype, inf_eq_right.mpr inf_le_left] at hm
  have hH_dim : Module.finrank F H = k - 1 := by
    rw [(Submodule.equivMapOfInjective W.1.subtype W.1.injective_subtype H₀).symm.finrank_eq,
      hH₀_dim, hI₀_dim]; omega
  have hnot_le_H : ¬ W.1 ≤ H := fun h ↦ by
    have := (Submodule.finrank_mono h).trans_eq hH_dim; rw [W.2] at this; omega
  obtain ⟨u₀, hu₀W, hu₀H⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le_H
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ hu₀H (h ▸ H.zero_mem)
  have hu₀_notMem : u₀ ∉ H ⊔ W'.1 :=
    Submodule.notMem_sup_of_le_of_inf_le hH_le hinf_le_H hu₀W hu₀H
  have hdisj_u₀ : Disjoint (H ⊔ W'.1) (F ∙ u₀) :=
    Submodule.disjoint_span_singleton_of_notMem hu₀_notMem
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl ((H ⊔ W'.1) ⊔ F ∙ u₀)
  let J := (H ⊔ W'.1) ⊔ K
  have hcompl : IsCompl (F ∙ u₀) J := by
    refine ⟨Submodule.disjoint_def.mpr fun x hxL hxJ ↦ ?_, ?_⟩
    · rw [Submodule.mem_sup] at hxJ
      obtain ⟨y, hy, z, hz, rfl⟩ := hxJ
      have hz_mem : z ∈ (H ⊔ W'.1) ⊔ F ∙ u₀ := by
        have hsum : y + z ∈ (H ⊔ W'.1) ⊔ F ∙ u₀ := Submodule.mem_sup_right hxL
        have hy' : y ∈ (H ⊔ W'.1) ⊔ F ∙ u₀ := Submodule.mem_sup_left hy
        simpa using Submodule.sub_mem _ hsum hy'
      have hz0 : z = 0 := Submodule.disjoint_def.mp hK.disjoint z hz_mem hz
      rw [hz0, add_zero] at hxL ⊢
      exact Submodule.disjoint_def.mp hdisj_u₀ y hy hxL
    · rw [codisjoint_iff, show (F ∙ u₀) ⊔ J = ((H ⊔ W'.1) ⊔ F ∙ u₀) ⊔ K by
        dsimp [J]; rw [sup_comm (F ∙ u₀), sup_right_comm], hK.sup_eq_top]
  let φ : V →ₗ[F] F := LinearMap.ofIsCompl hcompl (LinearEquiv.coord F V u₀ hu₀_ne).toLinearMap 0
  have hφ_u₀ : φ u₀ = 1 := by
    change LinearMap.ofIsCompl hcompl (LinearEquiv.coord F V u₀ hu₀_ne).toLinearMap 0
      ((⟨u₀, Submodule.mem_span_singleton_self u₀⟩ : F ∙ u₀) : V) = 1
    rw [LinearMap.ofIsCompl_apply_left]
    exact LinearEquiv.coord_self F V u₀ hu₀_ne
  have hφ_J : ∀ x ∈ J, φ x = 0 := fun x hx ↦ by
    change LinearMap.ofIsCompl hcompl _ 0 ((⟨x, hx⟩ : J) : V) = 0
    rw [LinearMap.ofIsCompl_apply_right]; rfl
  have hφ_H : ∀ h ∈ H, φ h = 0 := fun h hh ↦
    hφ_J h (Submodule.mem_sup_left (Submodule.mem_sup_left hh))
  have hφ_W' : ∀ w ∈ W'.1, φ w = 0 := fun w hw ↦
    hφ_J w (Submodule.mem_sup_left (Submodule.mem_sup_right hw))
  have hnot_le_W : ¬ W'.1 ≤ W.1 := fun h ↦ hne <| Subtype.ext <|
    Submodule.eq_of_le_of_finrank_eq h (W'.2.trans W.2.symm)
  obtain ⟨u', hu'W', hu'W⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le_W
  have hφ_u' : φ u' = 0 := hφ_W' u' hu'W'
  let S : V →ₗ[F] V := φ.smulRight u'
  have hSS : ∀ v : V, S (S v) = 0 := fun v ↦ by
    change φ (φ v • u') • u' = 0
    rw [map_smul, hφ_u', smul_zero, zero_smul]
  let T : GeneralLinearGroup F V :=
    { val := LinearMap.id + S
      inv := LinearMap.id - S
      val_inv := LinearMap.ext fun v ↦ by simp [hSS]
      inv_val := LinearMap.ext fun v ↦ by simp [hSS] }
  have hT_apply : ∀ v : V, (T : V →ₗ[F] V) v = v + φ v • u' := fun _ ↦ rfl
  have hTW' : T • W' = W' := (finrankSlice_smul_ext_iff T W' W').mpr <|
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.map_le_iff_le_comap.mpr fun w hw ↦ by
        change (T : V →ₗ[F] V) w ∈ W'.1
        rw [hT_apply w, hφ_W' w hw, zero_smul, add_zero]
        exact hw)
      (by rw [show (T : V →ₗ[F] V) = (T.toLinearEquiv : V →ₗ[F] V) from rfl,
        LinearEquiv.finrank_map_eq])
  have hTB_eq : T • B = B :=
    (hB.smul_eq_smul_of_nonempty (g₁ := T) (g₂ := 1)
      ⟨W', ⟨W', hW'B, hTW'⟩, by simpa using hW'B⟩).trans (one_smul _ _)
  have hTW_mem : T • W ∈ B := hTB_eq ▸ Set.smul_mem_smul_set hWB
  have hH_le_TW : H ≤ (T • W).1 := fun h hh ↦ by
    change h ∈ W.1.map (T : V →ₗ[F] V)
    refine ⟨h, hH_le hh, ?_⟩
    rw [hT_apply h, hφ_H h hh, zero_smul, add_zero]
  have hTW_ne : T • W ≠ W := fun heq ↦ by
    have hu₀_in : (T : V →ₗ[F] V) u₀ ∈ (T • W).1 := Submodule.mem_map_of_mem hu₀W
    rw [heq, hT_apply u₀, hφ_u₀, one_smul] at hu₀_in
    exact hu'W (by simpa using W.1.sub_mem hu₀_in hu₀W)
  have hlt_inter : Module.finrank F ↥(W.1 ⊓ (T • W).1) < k := by
    by_contra! hge
    have h1 := Submodule.eq_of_le_of_finrank_eq (inf_le_left : W.1 ⊓ (T • W).1 ≤ W.1)
      (by have := Submodule.finrank_mono (inf_le_left : W.1 ⊓ (T • W).1 ≤ W.1)
          rw [W.2] at *; omega)
    have h2 := Submodule.eq_of_le_of_finrank_eq (inf_le_right : W.1 ⊓ (T • W).1 ≤ (T • W).1)
      (by have := Submodule.finrank_mono (inf_le_right : W.1 ⊓ (T • W).1 ≤ (T • W).1)
          rw [(T • W).2] at *; omega)
    exact hTW_ne (Subtype.ext (h2.symm.trans h1))
  have hle_inter : k - 1 ≤ Module.finrank F ↥(W.1 ⊓ (T • W).1) :=
    hH_dim ▸ Submodule.finrank_mono (le_inf hH_le hH_le_TW)
  refine ⟨T • W, hTW_mem, ?_⟩
  rw [SimpleGraph.grassmannGraph_adj]; omega

private lemma mem_of_walk_of_adj_closed {V : Type*} {G : SimpleGraph V} {B : Set V}
    (hstep : ∀ ⦃A⦄, A ∈ B → (∃ A' ∈ B, G.Adj A A') → ∀ ⦃C⦄, G.Adj A C → C ∈ B)
    {A₀ Z : V} (p : G.Walk A₀ Z) (hA₀ : A₀ ∈ B) (hnb : ∃ A₁ ∈ B, G.Adj A₀ A₁) : Z ∈ B := by
  induction p with
  | nil => exact hA₀
  | @cons A U Z hadj q ih =>
      have hU : U ∈ B := hstep hA₀ hnb hadj
      exact ih hU ⟨A, hA₀, hadj.symm⟩

/-- Over any division ring `F` and finite-dimensional left vector space `V`,
`GeneralLinearGroup F V` acts preprimitively on `{W : Submodule F V // Module.finrank F W = k}`
for every `k : ℕ`. -/
theorem isPreprimitive_finrankSlice (F V : Type*) [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (k : ℕ) :
    MulAction.IsPreprimitive (GeneralLinearGroup F V)
      {W : Submodule F V // Module.finrank F W = k} := by
  have : MulAction.IsPretransitive (GeneralLinearGroup F V)
      {W : Submodule F V // Module.finrank F W = k} := isPretransitive_finrankSlice F V k
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have : Subsingleton {W : Submodule F V // Module.finrank F W = 0} := ⟨fun W₁ W₂ ↦
      Subtype.ext <| (Submodule.finrank_eq_zero.mp W₁.2).trans
        (Submodule.finrank_eq_zero.mp W₂.2).symm⟩
    exact MulAction.IsPreprimitive.of_subsingleton
  · by_cases hk2 : Module.finrank F V ≤ k
    · have : Subsingleton {W : Submodule F V // Module.finrank F W = k} := ⟨fun W₁ W₂ ↦ by
        have hle := W₁.2 ▸ Submodule.finrank_le W₁.1
        have hkeq : k = Module.finrank F V := le_antisymm hle hk2
        exact Subtype.ext <| (Submodule.eq_top_of_finrank_eq (W₁.2.trans hkeq)).trans
          (Submodule.eq_top_of_finrank_eq (W₂.2.trans hkeq)).symm⟩
      exact MulAction.IsPreprimitive.of_subsingleton
    · refine ⟨fun {B} hB ↦ ?_⟩
      by_cases hsub : B.Subsingleton
      · exact Or.inl hsub
      · right
        rw [Set.not_subsingleton_iff] at hsub
        obtain ⟨W, hWB, W', hW'B, hne⟩ := hsub
        obtain ⟨W₁, hW₁B, hadj⟩ := exists_adj_mem_of_ne_mem hk1 hB hWB hW'B hne.symm
        have hstep : ∀ ⦃A⦄, A ∈ B →
            (∃ A' ∈ B, (SimpleGraph.grassmannGraph F V k).Adj A A') →
            ∀ ⦃C⦄, (SimpleGraph.grassmannGraph F V k).Adj A C → C ∈ B := by
          intro A hAB ⟨A', hA'B, hAA'⟩ C hAC
          obtain ⟨g, hgA, hgA'⟩ := exists_smul_eq_and_smul_eq_of_adj hAA' hAC
          have hgB : g • B = B :=
            (hB.smul_eq_smul_of_nonempty (g₁ := g) (g₂ := 1)
              ⟨A, ⟨A, hAB, hgA⟩, by simpa using hAB⟩).trans (one_smul _ _)
          exact hgA' ▸ hgB ▸ Set.smul_mem_smul_set hA'B
        ext Z
        simp only [Set.mem_univ, iff_true]
        obtain ⟨p⟩ := SimpleGraph.preconnected_grassmannGraph F V k W Z
        exact mem_of_walk_of_adj_closed hstep p hWB ⟨W₁, hW₁B, hadj⟩

/-- Whenever `1 ≤ k` and `k < Module.finrank F V`, the $k$-Grassmannian slice
`{W : Submodule F V // Module.finrank F W = k}` is nontrivial. -/
theorem nontrivial_finrankSlice_of_lt {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < Module.finrank F V) :
    Nontrivial {W : Submodule F V // Module.finrank F W = k} := by
  obtain ⟨W₁, -, hW₁⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F V)
    (by simpa [finrank_top] using hk2.le)
  obtain ⟨W₂, hW₂, hinf⟩ := Submodule.exists_finrank_eq_and_finrank_inf_eq W₁
    (h := k - 1) (k := k) (by rw [hW₁]; omega) (by omega) (by rw [hW₁]; omega)
  refine ⟨⟨⟨W₁, hW₁⟩, ⟨W₂, hW₂⟩, fun heq ↦ ?_⟩⟩
  have hW : W₁ = W₂ := congrArg Subtype.val heq
  rw [← hW, inf_idem, hW₁] at hinf
  omega

/-- Every proper nonzero parabolic subgroup `submoduleStabilizer W` (`1 ≤ Module.finrank F W`
and `Module.finrank F W < Module.finrank F V`) is a maximal subgroup (`IsCoatom`) of
`GeneralLinearGroup F V`. -/
theorem isCoatom_submoduleStabilizer {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {W : Submodule F V}
    (h1 : 1 ≤ Module.finrank F W) (h2 : Module.finrank F W < Module.finrank F V) :
    IsCoatom (submoduleStabilizer W) := by
  let k := Module.finrank F W
  let W₀ : {U : Submodule F V // Module.finrank F U = k} := ⟨W, rfl⟩
  have : MulAction.IsPreprimitive (GeneralLinearGroup F V)
      {U : Submodule F V // Module.finrank F U = k} :=
    isPreprimitive_finrankSlice F V k
  have : Nontrivial {U : Submodule F V // Module.finrank F U = k} :=
    nontrivial_finrankSlice_of_lt h1 h2
  rw [← stabilizer_finrankSlice_eq_submoduleStabilizer W₀]
  exact MulAction.IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive (GeneralLinearGroup F V) W₀

end PrimitivityAndMaximality

/-! ### 4. Concrete Examples on `Fin 3 → ZMod 2` -/

section Examples

/-- In `Fin 3 → ZMod 2`, the stabilizer of a $1$-dimensional coordinate line is a maximal subgroup
of `GeneralLinearGroup (ZMod 2) (Fin 3 → ZMod 2)`. -/
theorem isCoatom_submoduleStabilizer_zmod_two_fin_three_line :
    IsCoatom (submoduleStabilizer (Pi.spanSubset (ZMod 2) ({0} : Set (Fin 3)))) := by
  have h1 : Module.finrank (ZMod 2) (Pi.spanSubset (ZMod 2) ({0} : Set (Fin 3))) = 1 := by
    simp
  have hV : Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 := Module.finrank_fin_fun (ZMod 2)
  exact isCoatom_submoduleStabilizer (by omega) (by omega)

/-- In `Fin 3 → ZMod 2`, the stabilizer of a $2$-dimensional coordinate plane is a maximal
subgroup of `GeneralLinearGroup (ZMod 2) (Fin 3 → ZMod 2)`. -/
theorem isCoatom_submoduleStabilizer_zmod_two_fin_three_plane :
    IsCoatom (submoduleStabilizer (Pi.spanSubset (ZMod 2) ({0, 1} : Set (Fin 3)))) := by
  have h2 : Module.finrank (ZMod 2) (Pi.spanSubset (ZMod 2) ({0, 1} : Set (Fin 3))) = 2 := by
    rw [Pi.dim_spanSubset, Set.ncard_pair (by decide)]
  have hV : Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 := Module.finrank_fin_fun (ZMod 2)
  exact isCoatom_submoduleStabilizer (by omega) (by omega)

/-- Sharpness of `Module.finrank F W < Module.finrank F V`: the full subspace `⊤` has positive
dimension `3` in `Fin 3 → ZMod 2`, yet `submoduleStabilizer ⊤ = ⊤` is not a coatom. -/
theorem not_isCoatom_submoduleStabilizer_top_zmod_two_fin_three :
    1 ≤ Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) ∧
      ¬ IsCoatom (submoduleStabilizer (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2))) := by
  refine ⟨?_, ?_⟩
  · rw [finrank_top, Module.finrank_fin_fun]; omega
  · rw [submoduleStabilizer_top]
    exact fun h ↦ h.1 rfl

/-- Sharpness of `1 ≤ Module.finrank F W`: the zero subspace `⊥` satisfies `0 < 3` in
`Fin 3 → ZMod 2`, yet `submoduleStabilizer ⊥ = ⊤` is not a coatom. -/
theorem not_isCoatom_submoduleStabilizer_bot_zmod_two_fin_three :
    Module.finrank (ZMod 2) (⊥ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) <
        Module.finrank (ZMod 2) (Fin 3 → ZMod 2) ∧
      ¬ IsCoatom (submoduleStabilizer (⊥ : Submodule (ZMod 2) (Fin 3 → ZMod 2))) := by
  refine ⟨?_, ?_⟩
  · rw [finrank_bot, Module.finrank_fin_fun]; omega
  · rw [submoduleStabilizer_bot]
    exact fun h ↦ h.1 rfl

/-- The Grassmann graphs of lines and planes in `Fin 3 → ZMod 2` are nontrivial and
vertex-transitive. -/
theorem grassmannGraph_isVertexTransitive_zmod_two_fin_three :
    Nontrivial {W : Submodule (ZMod 2) (Fin 3 → ZMod 2) // Module.finrank (ZMod 2) W = 2} ∧
      (SimpleGraph.grassmannGraph (ZMod 2) (Fin 3 → ZMod 2) 1).IsVertexTransitive ∧
      (SimpleGraph.grassmannGraph (ZMod 2) (Fin 3 → ZMod 2) 2).IsVertexTransitive := by
  have hV : Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 := Module.finrank_fin_fun (ZMod 2)
  exact ⟨nontrivial_finrankSlice_of_lt (by omega) (by omega),
    grassmannGraph_isVertexTransitive (ZMod 2) (Fin 3 → ZMod 2) 1,
    grassmannGraph_isVertexTransitive (ZMod 2) (Fin 3 → ZMod 2) 2⟩

end Examples

end LinearMap.GeneralLinearGroup
