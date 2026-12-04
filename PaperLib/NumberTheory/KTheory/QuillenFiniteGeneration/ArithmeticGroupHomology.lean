module

public import PaperLib.Algebra.KTheory.Determinant.LocalEuclidean
public import PaperLib.NumberTheory.KTheory.QuillenFiniteGeneration.SpectralFiniteness
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
public import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Arithmetic Group Homology, Dirichlet Units, Euclidean `K₁`, and `ℚˣ` Counterexamples

Developed under standard Lean axioms following D. Quillen (1973, §4–5), A. Borel and J.-P. Serre
(1973, §11), and C. A. Weibel (*The K-Book*, Ch. IV.9 & V.8), this module establishes the
base-rank group-homology and algebraic `K₁` finiteness theorems for rings of algebraic integers,
together with proved sharpness counterexamples over the rational number field `ℚ`:

1. **Finite-group homology and low-degree homology of finitely generated groups**:
   * All-degree finiteness `Module.Finite R (groupHomology A q)` for finite groups `G`, `H₀(G, A)`
     finiteness for arbitrary groups, and `H₁(G, A)` finiteness for finitely generated groups with
     trivial `ℤ`-action (`finite_groupHomology_of_finiteGroup`, `finite_groupHomology_zero`,
     `finite_groupHomology_one_of_fg`).
2. **Noetherian commutative group rings and all-degree syzygy homology finiteness**:
   * Hilbert's Basis Theorem `IsNoetherianRing (MonoidAlgebra R G)` for finitely generated
     commutative groups `G`, free `R[G]`-syzygy projective resolutions in `Rep R G`, and all-degree
     finiteness `Module.Finite R (groupHomology A q)` (`isNoetherianRing_monoidAlgebra_of_fg`,
     `nonempty_free_projectiveResolution_of_commGroup_fg`, `finite_groupHomology_of_commGroup_fg`,
     `finite_groupHomology_trivial_int_of_commGroup_fg`,
     `finite_groupHomology_of_mulEquiv_commGroup_fg`).
3. **Dirichlet unit finiteness and homology of arithmetic `GL₀(𝓞 F)` and `GL₁(𝓞 F)`**:
   * Finite generation `Group.FG (𝓞 F)ˣ` and `Group.FG (GL (Fin 1) (𝓞 F))` for every number field
     `F`, and all-degree integral homology finiteness for `(𝓞 F)ˣ`, `GL₀(𝓞 F)`, and `GL₁(𝓞 F)`
     (`fg_units_ringOfIntegers`, `glOneUnitsMulEquiv`, `fg_gl_fin_one_ringOfIntegers`,
     `finite_groupHomology_gl_zero_ringOfIntegers`, `finite_groupHomology_gl_one_ringOfIntegers`).
4. **Unconditional `K₁(ℤ)` and norm-Euclidean `K₁(𝓞 F)` finiteness**:
   * Cardinality `2` and finite generation of `TauCeti.AlgebraicK1 ℤ`
     (`algebraicK1IntMulEquivZModTwo`, `natCard_algebraicK1_int`, `fg_algebraicK1_int`) and finite
     generation of `TauCeti.AlgebraicK1 (𝓞 F)` for norm-Euclidean number fields
     (`fg_algebraicK1_ringOfIntegers_of_isEuclideanCommRing`).
5. **Concrete witnesses and `ℚˣ` sharpness counterexamples**:
   * Non-vacuity witnesses on `Multiplicative ℤ` and `𝓞 ℚ`
     (`witness_arithmetic_homology_and_k1_rat`)
     and proved failure of finite generation over `ℚ` (`not_groupFG_ratUnits`,
     `not_groupFG_gl_fin_one_rat`, `not_groupFG_algebraicK1_rat`,
     `not_addGroupFG_additive_algebraicK1_rat`, `not_finite_groupHomology_gl_fin_one_rat`).
-/

@[expose] public section

namespace NumberTheory.KTheory.QuillenFiniteGeneration

open CategoryTheory
open scoped NumberField

universe v u

/-! ### 1. Finite-group homology and low-degree homology of finitely generated groups -/

section FiniteAndLowDegreeGroupHomology

/-- Over a Noetherian commutative ring `R`, for any finite group `G` and any representation
`A : Rep R G` whose underlying `R`-module `A.V` is finitely generated, `groupHomology A q` is a
finitely generated `R`-module for every `q : ℕ`
(`\label{prop:qfg-group-homology-finite-lowdeg}`). -/
theorem finite_groupHomology_of_finiteGroup {R G : Type u} [CommRing R] [IsNoetherianRing R]
    [Group G] [Finite G] (A : Rep.{u} R G) [Module.Finite R A.V] (q : ℕ) :
    Module.Finite R (groupHomology A q) := by
  have hfinFinsupp : Module.Finite R ((Fin q → G) →₀ A.V) :=
    Module.Finite.equiv (Finsupp.linearEquivFunOnFinite R A.V (Fin q → G)).symm
  have hfinX : Module.Finite R ((groupHomology.inhomogeneousChains A).X q) := hfinFinsupp
  exact finite_homology_of_finite_X (groupHomology.inhomogeneousChains A) q

/-- Over `ℤ`, for any finite group `G` and `ℤ`-finitely generated `A : Rep ℤ G`,
`AddGroup.FG (groupHomology A q)` holds in every degree `q : ℕ`
(`\label{prop:qfg-group-homology-finite-lowdeg}`). -/
theorem addGroupFG_groupHomology_of_finiteGroup {G : Type} [Group G] [Finite G]
    (A : Rep ℤ G) [Module.Finite ℤ A.V] (q : ℕ) :
    AddGroup.FG (groupHomology A q) :=
  finite_int_iff_addGroupFG.mp (finite_groupHomology_of_finiteGroup A q)

/-- For any group `G` and any `R`-finitely generated representation `A : Rep R G`, degree-`0`
homology `groupHomology A 0` is a finitely generated `R`-module
(`\label{prop:qfg-group-homology-finite-lowdeg}`). -/
theorem finite_groupHomology_zero {R G : Type u} [CommRing R] [Group G]
    (A : Rep.{u} R G) [Module.Finite R A.V] :
    Module.Finite R (groupHomology A 0) := by
  have hfinCoinv : Module.Finite R ((Rep.coinvariantsFunctor R G).obj A) :=
    Module.Finite.of_surjective ((Rep.coinvariantsMk R G).app A).hom
      (Representation.Coinvariants.mk_surjective A.ρ)
  exact Module.Finite.equiv (groupHomology.H0Iso A).symm.toLinearEquiv

/-- For any group `G`, `AddGroup.FG (groupHomology (Rep.trivial ℤ G ℤ) 0)` holds unconditionally
(`\label{prop:qfg-group-homology-finite-lowdeg}`). -/
theorem addGroupFG_groupHomology_zero_trivial (G : Type) [Group G] :
    AddGroup.FG (groupHomology (Rep.trivial ℤ G ℤ) 0) :=
  finite_int_iff_addGroupFG.mp (finite_groupHomology_zero (Rep.trivial ℤ G ℤ))

/-- For any finitely generated group `G` and any trivial `ℤ`-representation `A : Rep ℤ G` whose
underlying `ℤ`-module is finitely generated, `groupHomology A 1` is finitely generated over `ℤ`
(`\label{prop:qfg-group-homology-finite-lowdeg}`). -/
theorem finite_groupHomology_one_of_fg {G : Type} [Group G] [Group.FG G]
    (A : Rep ℤ G) [A.IsTrivial] [hfinA : Module.Finite ℤ A.V] :
    Module.Finite ℤ (groupHomology A 1) := by
  have hsurjAb : Function.Surjective (Group.Abelianization.of : G →* Group.Abelianization G) :=
    fun x ↦ QuotientGroup.induction_on x fun g ↦ ⟨g, rfl⟩
  have hfgAb : Group.FG (Group.Abelianization G) :=
    Group.fg_of_surjective (f := Group.Abelianization.of) hsurjAb
  obtain ⟨S₁, hS₁_cl, hS₁_fin⟩ := AddGroup.fg_iff.mp (GroupFG.iff_add_fg.mp hfgAb)
  obtain ⟨S₂, hS₂_cl, hS₂_fin⟩ := AddGroup.fg_iff.mp (finite_int_iff_addGroupFG.mp hfinA)
  let S : Set (groupHomology A 1) :=
    Set.image2 (fun x y ↦ groupHomology.mkH1OfIsTrivial A x y) S₁ S₂
  let K : AddSubgroup (groupHomology A 1) := AddSubgroup.closure S
  have hmem_S₁ : ∀ x ∈ S₁, ∀ y : A.V, groupHomology.mkH1OfIsTrivial A x y ∈ K := by
    intro x hx y
    let fx : A.V →+ groupHomology A 1 :=
      AddMonoidHom.mk' (fun v ↦ groupHomology.mkH1OfIsTrivial A x v)
        (fun v₁ v₂ ↦ map_add (groupHomology.mkH1OfIsTrivial A x) v₁ v₂)
    have hle : AddSubgroup.closure S₂ ≤ K.comap fx := by
      rw [AddSubgroup.closure_le]
      exact fun v hv ↦ AddSubgroup.subset_closure ⟨x, hx, v, hv, rfl⟩
    have htop_le : (⊤ : AddSubgroup A.V) ≤ K.comap fx := hS₂_cl ▸ hle
    exact htop_le (AddSubgroup.mem_top y)
  have hmem_all :
      ∀ (x : Additive (Group.Abelianization G)) (y : A.V),
        groupHomology.mkH1OfIsTrivial A x y ∈ K := by
    intro x y
    let fy : Additive (Group.Abelianization G) →+ groupHomology A 1 :=
      AddMonoidHom.mk' (fun u ↦ groupHomology.mkH1OfIsTrivial A u y)
        (fun u₁ u₂ ↦ congrArg (fun φ ↦ φ.toFun y) (map_add (groupHomology.mkH1OfIsTrivial A) u₁ u₂))
    have hle : AddSubgroup.closure S₁ ≤ K.comap fy := by
      rw [AddSubgroup.closure_le]
      exact fun u hu ↦ hmem_S₁ u hu y
    have htop_le : (⊤ : AddSubgroup (Additive (Group.Abelianization G))) ≤ K.comap fy := hS₁_cl ▸
      hle
    exact htop_le (AddSubgroup.mem_top x)
  have hfgH1 : AddGroup.FG (groupHomology A 1) := by
    refine AddGroup.fg_iff.mpr ⟨S, top_unique fun z _ ↦ ?_, hS₁_fin.image2 _ hS₂_fin⟩
    let t := groupHomology.H1AddEquivOfIsTrivial A z
    have ht_mem : (groupHomology.H1AddEquivOfIsTrivial A).symm t ∈ K :=
      @TensorProduct.inductionOn ℤ _ (Additive (Group.Abelianization G)) A.V _ _ _
        (AddCommGroup.toIntModule A.V)
        (fun w ↦ (groupHomology.H1AddEquivOfIsTrivial A).symm w ∈ K) t
        (fun x y ↦ by
          obtain ⟨g, hg⟩ := hsurjAb (Additive.toMul x)
          have hx : x = Additive.ofMul (Group.Abelianization.of g) :=
            (ofMul_toMul x).symm.trans (congrArg Additive.ofMul hg.symm)
          subst hx
          exact hmem_all (Additive.ofMul (Group.Abelianization.of g)) y)
        (fun w₁ w₂ hw₁ hw₂ ↦ by
          rw [map_add]
          exact K.add_mem hw₁ hw₂)
    rwa [AddEquiv.symm_apply_apply] at ht_mem
  exact finite_int_iff_addGroupFG.mpr hfgH1

/-- For any finitely generated group `G`, `AddGroup.FG (groupHomology (Rep.trivial ℤ G ℤ) 1)` holds
(`\label{prop:qfg-group-homology-finite-lowdeg}`). -/
theorem addGroupFG_groupHomology_one_trivial_of_fg (G : Type) [Group G] [Group.FG G] :
    AddGroup.FG (groupHomology (Rep.trivial ℤ G ℤ) 1) :=
  finite_int_iff_addGroupFG.mp (finite_groupHomology_one_of_fg (Rep.trivial ℤ G ℤ))

end FiniteAndLowDegreeGroupHomology

/-! ### 2. Noetherian commutative group rings and all-degree syzygy homology finiteness -/

section NoetherianGroupRingHomology

/-- **Hilbert Basis Theorem for Finitely Generated Commutative Group Rings**: if `R` is a
Noetherian commutative ring and `G` is a finitely generated commutative group, then the group
algebra `MonoidAlgebra R G` is a Noetherian ring
(`\label{thm:qfg-noetherian-groupring-homology}`). -/
theorem isNoetherianRing_monoidAlgebra_of_fg (R : Type u) [CommRing R] [IsNoetherianRing R]
    (G : Type v) [CommGroup G] [Group.FG G] :
    IsNoetherianRing (MonoidAlgebra R G) := by
  obtain ⟨S, hS_cl, hS_fin⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  have hfinSub : Finite S := hS_fin.to_subtype
  let v : S ⊕ S → MonoidAlgebra R G :=
    Sum.elim (fun s ↦ MonoidAlgebra.of R G s.1) (fun s ↦ MonoidAlgebra.of R G s.1⁻¹)
  let φ : MvPolynomial (S ⊕ S) R →ₐ[R] MonoidAlgebra R G := MvPolynomial.aeval v
  have hmem_of : ∀ g : G,
      MonoidAlgebra.of R G g ∈ φ.range ∧ MonoidAlgebra.of R G g⁻¹ ∈ φ.range := by
    intro g
    have hg : g ∈ Subgroup.closure S := hS_cl ▸ Subgroup.mem_top g
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
    · intro x hx
      exact ⟨⟨MvPolynomial.X (Sum.inl ⟨x, hx⟩), by simp [φ, v]⟩,
        ⟨MvPolynomial.X (Sum.inr ⟨x, hx⟩), by simp [φ, v]⟩⟩
    · refine ⟨⟨1, ?_⟩, ⟨1, ?_⟩⟩
      · rw [map_one, map_one]
      · rw [inv_one, map_one, map_one]
    · intro x y _ _ hx hy
      refine ⟨?_, ?_⟩
      · rw [map_mul]
        exact mul_mem hx.1 hy.1
      · rw [mul_inv_rev, map_mul]
        exact mul_mem hy.2 hx.2
    · intro x _ hx
      exact ⟨hx.2, by simpa using hx.1⟩
  have hsurj : Function.Surjective φ.toRingHom := by
    intro z
    change z ∈ φ.range
    refine MonoidAlgebra.induction_on z (fun g ↦ (hmem_of g).1)
      (fun _ _ ha hb ↦ add_mem ha hb) ?_
    intro r a ha
    rw [Algebra.smul_def]
    exact mul_mem ⟨MvPolynomial.C r, MvPolynomial.aeval_C v r⟩ ha
  exact isNoetherianRing_of_surjective (MvPolynomial (S ⊕ S) R) (MonoidAlgebra R G)
    φ.toRingHom hsurj

private structure FreeRepCover {R G : Type u} [CommRing R] [Group G] (M : Rep.{u} R G) where
  rank : ℕ
  proj : Rep.free R G (ULift.{u} (Fin rank)) ⟶ M
  surj : Function.Surjective proj.hom

private lemma freeLift_single_monoidAlgebra {R G : Type u} [CommRing R] [Group G]
    (M : Rep.{u} R G) {α : Type u} (gen : α → M.ρ.asModule) (i : α) (c : MonoidAlgebra R G) :
    (Rep.freeLift R G M (fun j ↦ M.ρ.asModuleEquiv (gen j))).hom (Finsupp.single i c) =
      M.ρ.asModuleEquiv (c • gen i) := by
  refine MonoidAlgebra.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ hc₁ hc₂
    rw [Finsupp.single_add, map_add, hc₁, hc₂, add_smul, map_add]
  · intro g r
    simp only [Rep.hom_ofHom, Representation.freeLift_single_single, Representation.single_smul]
    rfl

private noncomputable def buildFreeRepCover {R G : Type u} [CommRing R] [Group G]
    (M : Rep.{u} R G) (hM : Module.Finite (MonoidAlgebra R G) M.ρ.asModule) :
    FreeRepCover M := by
  have hex := @Module.Finite.exists_fin' (MonoidAlgebra R G) M.ρ.asModule _ _ _ hM
  let m : ℕ := Classical.choose hex
  let f : (Fin m → MonoidAlgebra R G) →ₗ[MonoidAlgebra R G] M.ρ.asModule :=
    Classical.choose (Classical.choose_spec hex)
  have hf : Function.Surjective f := Classical.choose_spec (Classical.choose_spec hex)
  let gen : ULift.{u} (Fin m) → M.ρ.asModule := fun i ↦ f (Pi.single i.down 1)
  let liftMap : Rep.free R G (ULift.{u} (Fin m)) ⟶ M :=
    Rep.freeLift R G M (fun i ↦ M.ρ.asModuleEquiv (gen i))
  refine
    { rank := m
      proj := liftMap
      surj := fun x ↦ ?_ }
  obtain ⟨c, hc⟩ := hf (M.ρ.asModuleEquiv.symm x)
  let w : ULift.{u} (Fin m) →₀ MonoidAlgebra R G :=
    ∑ j : Fin m, Finsupp.single (ULift.up j) (c j)
  refine ⟨w, ?_⟩
  have hw_sum :
      liftMap.hom w = M.ρ.asModuleEquiv (∑ j : Fin m, c j • f (Pi.single j 1)) := by
    dsimp [w]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ freeLift_single_monoidAlgebra M gen (ULift.up j) (c j)
  have hfc : (∑ j : Fin m, c j • f (Pi.single j 1)) = f c := by
    have hsmul :
        (∑ j : Fin m, c j • f (Pi.single j 1)) = ∑ j : Fin m, f (c j • Pi.single j 1) :=
      Finset.sum_congr rfl fun j _ ↦ (f.map_smul (c j) (Pi.single j 1)).symm
    rw [hsmul, ← map_sum f]
    congr 1
    ext k
    simp [Pi.single_apply]
  rw [hw_sum, hfc, hc, LinearEquiv.apply_symm_apply]

private lemma ker_le_comap_of_rep_hom {R G : Type u} [CommRing R] [Group G]
    {P M : Rep.{u} R G} (p : P ⟶ M) (g : G) :
    LinearMap.ker p.hom.toLinearMap ≤ (LinearMap.ker p.hom.toLinearMap).comap (P.ρ g) := by
  intro x hx
  rw [Submodule.mem_comap, LinearMap.mem_ker]
  change p.hom (P.ρ g x) = 0
  rw [Rep.hom_comm_apply p g x]
  have hx0 : p.hom x = 0 := hx
  rw [hx0, map_zero]

private def kerSubrep {R G : Type u} [CommRing R] [Group G]
    {P M : Rep.{u} R G} (p : P ⟶ M) : Rep.{u} R G :=
  Rep.subrepresentation P (LinearMap.ker p.hom.toLinearMap) (ker_le_comap_of_rep_hom p)

private def kerSubrepι {R G : Type u} [CommRing R] [Group G]
    {P M : Rep.{u} R G} (p : P ⟶ M) : kerSubrep p ⟶ P :=
  Rep.subtype P (LinearMap.ker p.hom.toLinearMap) (ker_le_comap_of_rep_hom p)

private lemma kerSubrepι_comp {R G : Type u} [CommRing R] [Group G]
    {P M : Rep.{u} R G} (p : P ⟶ M) :
    kerSubrepι p ≫ p = 0 := by
  ext x
  exact x.2

private lemma kerSubrepι_injective {R G : Type u} [CommRing R] [Group G]
    {P M : Rep.{u} R G} (p : P ⟶ M) :
    Function.Injective (kerSubrepι p).hom :=
  fun _ _ h ↦ Subtype.ext h

private lemma finite_kerSubrep_of_isNoetherian {R G : Type u} [CommRing R] [CommGroup G]
    (hnoeth : IsNoetherianRing (MonoidAlgebra R G)) (m : ℕ) {M : Rep.{u} R G}
    (p : Rep.free R G (ULift.{u} (Fin m)) ⟶ M) :
    Module.Finite (MonoidAlgebra R G) (kerSubrep p).ρ.asModule := by
  let α := ULift.{u} (Fin m)
  let P := Rep.free R G α
  have hfinFinsupp : Module.Finite (MonoidAlgebra R G) (α →₀ MonoidAlgebra R G) :=
    Module.Finite.equiv
      (Finsupp.linearEquivFunOnFinite (MonoidAlgebra R G) (MonoidAlgebra R G) α).symm
  have hfinP : Module.Finite (MonoidAlgebra R G) P.ρ.asModule :=
    Module.Finite.equiv (Representation.finsuppLEquivFreeAsModule R G α)
  exact @finite_of_injective_of_isNoetherianRing (MonoidAlgebra R G) _ hnoeth
    (kerSubrep p).ρ.asModule P.ρ.asModule _ _ _ _ hfinP
    (Rep.toModuleMonoidAlgebraMap (kerSubrepι p)).hom (kerSubrepι_injective p)

private structure SyzygyNode (R G : Type u) [CommRing R] [CommGroup G] where
  target : Rep.{u} R G
  finiteTarget : Module.Finite (MonoidAlgebra R G) target.ρ.asModule
  cover : FreeRepCover target

private noncomputable def syzygyChain {R G : Type u} [CommRing R] [CommGroup G]
    (hnoeth : IsNoetherianRing (MonoidAlgebra R G))
    (B : Rep.{u} R G) (hB : Module.Finite (MonoidAlgebra R G) B.ρ.asModule) (n : ℕ) :
    SyzygyNode R G :=
  Nat.rec
    { target := B
      finiteTarget := hB
      cover := buildFreeRepCover B hB }
    (fun _ prev ↦
      let K := kerSubrep prev.cover.proj
      let hK := finite_kerSubrep_of_isNoetherian hnoeth prev.cover.rank prev.cover.proj
      { target := K
        finiteTarget := hK
        cover := buildFreeRepCover K hK })
    n

private noncomputable def syzygyInc {R G : Type u} [CommRing R] [CommGroup G]
    (hnoeth : IsNoetherianRing (MonoidAlgebra R G))
    (B : Rep.{u} R G) (hB : Module.Finite (MonoidAlgebra R G) B.ρ.asModule) (n : ℕ) :
    (syzygyChain hnoeth B hB (n + 1)).target ⟶
      Rep.free R G (ULift.{u} (Fin (syzygyChain hnoeth B hB n).cover.rank)) :=
  kerSubrepι (syzygyChain hnoeth B hB n).cover.proj

private lemma syzygyInc_comp_proj {R G : Type u} [CommRing R] [CommGroup G]
    (hnoeth : IsNoetherianRing (MonoidAlgebra R G))
    (B : Rep.{u} R G) (hB : Module.Finite (MonoidAlgebra R G) B.ρ.asModule) (n : ℕ) :
    syzygyInc hnoeth B hB n ≫ (syzygyChain hnoeth B hB n).cover.proj = 0 :=
  kerSubrepι_comp (syzygyChain hnoeth B hB n).cover.proj

private lemma syzygyInc_injective {R G : Type u} [CommRing R] [CommGroup G]
    (hnoeth : IsNoetherianRing (MonoidAlgebra R G))
    (B : Rep.{u} R G) (hB : Module.Finite (MonoidAlgebra R G) B.ρ.asModule) (n : ℕ) :
    Function.Injective (syzygyInc hnoeth B hB n).hom :=
  kerSubrepι_injective (syzygyChain hnoeth B hB n).cover.proj

private noncomputable def syzygyDiff {R G : Type u} [CommRing R] [CommGroup G]
    (hnoeth : IsNoetherianRing (MonoidAlgebra R G))
    (B : Rep.{u} R G) (hB : Module.Finite (MonoidAlgebra R G) B.ρ.asModule) (n : ℕ) :
    Rep.free R G (ULift.{u} (Fin (syzygyChain hnoeth B hB (n + 1)).cover.rank)) ⟶
      Rep.free R G (ULift.{u} (Fin (syzygyChain hnoeth B hB n).cover.rank)) :=
  (syzygyChain hnoeth B hB (n + 1)).cover.proj ≫ syzygyInc hnoeth B hB n

private lemma syzygyDiff_comp_syzygyDiff {R G : Type u} [CommRing R] [CommGroup G]
    (hnoeth : IsNoetherianRing (MonoidAlgebra R G))
    (B : Rep.{u} R G) (hB : Module.Finite (MonoidAlgebra R G) B.ρ.asModule) (n : ℕ) :
    syzygyDiff hnoeth B hB (n + 1) ≫ syzygyDiff hnoeth B hB n = 0 := by
  dsimp [syzygyDiff]
  rw [Category.assoc, ← Category.assoc (syzygyInc hnoeth B hB (n + 1)),
    syzygyInc_comp_proj, Limits.zero_comp, Limits.comp_zero]

private lemma range_syzygyDiff_eq_ker {R G : Type u} [CommRing R] [CommGroup G]
    (hnoeth : IsNoetherianRing (MonoidAlgebra R G))
    (B : Rep.{u} R G) (hB : Module.Finite (MonoidAlgebra R G) B.ρ.asModule) (n : ℕ) :
    LinearMap.range (syzygyDiff hnoeth B hB n).hom.toLinearMap =
      LinearMap.ker (syzygyChain hnoeth B hB n).cover.proj.hom.toLinearMap := by
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨y, rfl⟩
    change (syzygyChain hnoeth B hB n).cover.proj.hom ((syzygyDiff hnoeth B hB n).hom y) = 0
    have h0 : syzygyDiff hnoeth B hB n ≫ (syzygyChain hnoeth B hB n).cover.proj = 0 := by
      dsimp [syzygyDiff]
      rw [Category.assoc, syzygyInc_comp_proj, Limits.comp_zero]
    exact congr(($h0).hom y)
  · obtain ⟨y, hy⟩ := (syzygyChain hnoeth B hB (n + 1)).cover.surj ⟨x, hx⟩
    refine ⟨y, ?_⟩
    change (syzygyInc hnoeth B hB n).hom
      ((syzygyChain hnoeth B hB (n + 1)).cover.proj.hom y) = x
    rw [hy]
    rfl

private lemma ker_syzygyDiff_eq_ker {R G : Type u} [CommRing R] [CommGroup G]
    (hnoeth : IsNoetherianRing (MonoidAlgebra R G))
    (B : Rep.{u} R G) (hB : Module.Finite (MonoidAlgebra R G) B.ρ.asModule) (n : ℕ) :
    LinearMap.ker (syzygyDiff hnoeth B hB n).hom.toLinearMap =
      LinearMap.ker (syzygyChain hnoeth B hB (n + 1)).cover.proj.hom.toLinearMap := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  let ι := syzygyInc hnoeth B hB n
  let p := (syzygyChain hnoeth B hB (n + 1)).cover.proj
  change ι.hom (p.hom x) = 0 ↔ p.hom x = 0
  exact ⟨fun h ↦ syzygyInc_injective hnoeth B hB n (h.trans (map_zero ι.hom).symm),
    fun h ↦ by rw [h, map_zero]⟩

private noncomputable abbrev syzygyComplex {R G : Type u} [CommRing R] [CommGroup G]
    (hnoeth : IsNoetherianRing (MonoidAlgebra R G))
    (B : Rep.{u} R G) (hB : Module.Finite (MonoidAlgebra R G) B.ρ.asModule) :
    ChainComplex (Rep.{u} R G) ℕ :=
  ChainComplex.of
    (fun n ↦ Rep.free R G (ULift.{u} (Fin (syzygyChain hnoeth B hB n).cover.rank)))
    (fun n ↦ syzygyDiff hnoeth B hB n)
    (fun n ↦ syzygyDiff_comp_syzygyDiff hnoeth B hB n)

private lemma syzygyComplex_d {R G : Type u} [CommRing R] [CommGroup G]
    (hnoeth : IsNoetherianRing (MonoidAlgebra R G))
    (B : Rep.{u} R G) (hB : Module.Finite (MonoidAlgebra R G) B.ρ.asModule) (j : ℕ) :
    (syzygyComplex hnoeth B hB).d (j + 1) j = syzygyDiff hnoeth B hB j :=
  ChainComplex.of_d
    (fun n ↦ Rep.free R G (ULift.{u} (Fin (syzygyChain hnoeth B hB n).cover.rank)))
    (fun n ↦ syzygyDiff hnoeth B hB n) j

private noncomputable abbrev syzygyAugProj {R G : Type u} [CommRing R] [CommGroup G]
    (hnoeth : IsNoetherianRing (MonoidAlgebra R G))
    (B : Rep.{u} R G) (hB : Module.Finite (MonoidAlgebra R G) B.ρ.asModule) :
    (syzygyComplex hnoeth B hB).X 0 ⟶ B :=
  (syzygyChain hnoeth B hB 0).cover.proj

private noncomputable def syzygyAugmentation {R G : Type u} [CommRing R] [CommGroup G]
    (hnoeth : IsNoetherianRing (MonoidAlgebra R G))
    (B : Rep.{u} R G) (hB : Module.Finite (MonoidAlgebra R G) B.ρ.asModule) :
    syzygyComplex hnoeth B hB ⟶ (ChainComplex.single₀ (Rep.{u} R G)).obj B :=
  ((syzygyComplex hnoeth B hB).toSingle₀Equiv B).symm
    ⟨syzygyAugProj hnoeth B hB, by
      rw [syzygyComplex_d hnoeth B hB 0]
      change syzygyDiff hnoeth B hB 0 ≫ (syzygyChain hnoeth B hB 0).cover.proj = 0
      dsimp [syzygyDiff]
      rw [Category.assoc, syzygyInc_comp_proj, Limits.comp_zero]⟩

private lemma syzygyAugmentation_quasiIso {R G : Type u} [CommRing R] [CommGroup G]
    (hnoeth : IsNoetherianRing (MonoidAlgebra R G))
    (B : Rep.{u} R G) (hB : Module.Finite (MonoidAlgebra R G) B.ρ.asModule) :
    QuasiIso (syzygyAugmentation hnoeth B hB) where
  quasiIsoAt m := by
    induction m with
    | zero =>
        rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
        have hf0 : (syzygyAugmentation hnoeth B hB).f 0 = syzygyAugProj hnoeth B hB :=
          ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
        constructor
        · apply (forget₂ (Rep.{u} R G) (ModuleCat.{u} R)).reflects_exact_of_faithful
          rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
          change LinearMap.range ((syzygyComplex hnoeth B hB).d 1 0).hom.toLinearMap =
            LinearMap.ker ((syzygyAugmentation hnoeth B hB).f 0).hom.toLinearMap
          rw [syzygyComplex_d hnoeth B hB 0, hf0]
          exact range_syzygyDiff_eq_ker hnoeth B hB 0
        · change @Epi (Rep.{u} R G) _ ((syzygyComplex hnoeth B hB).X 0) B
            ((syzygyAugmentation hnoeth B hB).f 0)
          rw [hf0, Rep.epi_iff_surjective]
          exact (syzygyChain hnoeth B hB 0).cover.surj
    | succ m _ =>
        rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj B m),
          HomologicalComplex.exactAt_iff' _ (m + 2) (m + 1) m (by simp) (by simp)]
        apply (forget₂ (Rep.{u} R G) (ModuleCat.{u} R)).reflects_exact_of_faithful
        rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
        change LinearMap.range ((syzygyComplex hnoeth B hB).d (m + 2) (m + 1)).hom.toLinearMap =
          LinearMap.ker ((syzygyComplex hnoeth B hB).d (m + 1) m).hom.toLinearMap
        rw [syzygyComplex_d hnoeth B hB (m + 1), syzygyComplex_d hnoeth B hB m,
          range_syzygyDiff_eq_ker, ker_syzygyDiff_eq_ker]

/-- **Noetherian Free `R[G]`-Syzygy Projective Resolution**: over a Noetherian commutative ring `R`
and a finitely generated commutative group `G`, any representation `B : Rep R G` whose underlying
`R`-module `B.V` is finitely generated admits a projective resolution in `Rep R G` whose degree-`q`
term is a finitely generated free `R[G]`-representation
(`\label{thm:qfg-noetherian-groupring-homology}`). -/
theorem nonempty_free_projectiveResolution_of_commGroup_fg
    {R G : Type u} [CommRing R] [IsNoetherianRing R] [CommGroup G] [Group.FG G]
    (B : Rep.{u} R G) [Module.Finite R B.V] :
    ∃ (P : ProjectiveResolution B) (b : ℕ → ℕ),
      ∀ q : ℕ, Nonempty (P.complex.X q ≅ Rep.free R G (ULift.{u} (Fin (b q)))) := by
  have hnoeth : IsNoetherianRing (MonoidAlgebra R G) := isNoetherianRing_monoidAlgebra_of_fg R G
  have hB : Module.Finite (MonoidAlgebra R G) B.ρ.asModule :=
    Module.Finite.of_restrictScalars_finite R (MonoidAlgebra R G) B.ρ.asModule
  let res : ProjectiveResolution B :=
    { complex := syzygyComplex hnoeth B hB
      projective := fun n ↦ by
        dsimp [syzygyComplex]
        infer_instance
      π := syzygyAugmentation hnoeth B hB
      quasiIso := syzygyAugmentation_quasiIso hnoeth B hB }
  exact ⟨res, fun q ↦ (syzygyChain hnoeth B hB q).cover.rank, fun _ ↦ ⟨Iso.refl _⟩⟩

/-- **All-Degree Group Homology Finiteness for Finitely Generated Commutative Groups**: over any
Noetherian commutative ring `R`, for any finitely generated commutative group `G` and any
representation `A : Rep R G` with `Module.Finite R A.V`, `groupHomology A q` is a finitely
generated `R`-module for every `q : ℕ` (`\label{thm:qfg-noetherian-groupring-homology}`). -/
theorem finite_groupHomology_of_commGroup_fg
    {R G : Type u} [CommRing R] [IsNoetherianRing R] [CommGroup G] [Group.FG G]
    (A : Rep.{u} R G) [Module.Finite R A.V] (q : ℕ) :
    Module.Finite R (groupHomology A q) := by
  classical
  obtain ⟨P, b, hb⟩ := nonempty_free_projectiveResolution_of_commGroup_fg (Rep.trivial R G R)
  obtain ⟨isoP⟩ := hb q
  let α : Type u := ULift.{u} (Fin (b q))
  have hfinFinsupp : Module.Finite R (α →₀ A.V) :=
    Module.Finite.equiv (Finsupp.linearEquivFunOnFinite R A.V α).symm
  let equivFree :
      (((Rep.coinvariantsTensor R G).obj A).obj (Rep.free R G α) : Type u) ≃ₗ[R] (α →₀ A.V) :=
    Rep.coinvariantsTensorFreeLEquiv A α
  have hfinFree : Module.Finite R (((Rep.coinvariantsTensor R G).obj A).obj (Rep.free R G α)) :=
    Module.Finite.equiv equivFree.symm
  let isoObj :
      (P.complex.coinvariantsTensorObj A).X q ≅
        ((Rep.coinvariantsTensor R G).obj A).obj (Rep.free R G α) :=
    ((Rep.coinvariantsTensor R G).obj A).mapIso isoP
  have hfinX : Module.Finite R ((P.complex.coinvariantsTensorObj A).X q) :=
    Module.Finite.equiv isoObj.symm.toLinearEquiv
  have hfinH : Module.Finite R ((P.complex.coinvariantsTensorObj A).homology q) :=
    finite_homology_of_finite_X (P.complex.coinvariantsTensorObj A) q
  exact Module.Finite.equiv (groupHomologyIso A q P).symm.toLinearEquiv

/-- For every finitely generated commutative group `G` and every `q : ℕ`, integral group homology
`groupHomology (Rep.trivial ℤ G ℤ) q` is a finitely generated `ℤ`-module
(`\label{thm:qfg-noetherian-groupring-homology}`). -/
theorem finite_groupHomology_trivial_int_of_commGroup_fg
    (G : Type) [CommGroup G] [Group.FG G] (q : ℕ) :
    Module.Finite ℤ (groupHomology (Rep.trivial ℤ G ℤ) q) :=
  finite_groupHomology_of_commGroup_fg (Rep.trivial ℤ G ℤ) q

/-- Equivalent additive-group finiteness `AddGroup.FG (groupHomology (Rep.trivial ℤ G ℤ) q)` for
every finitely generated commutative group `G` and every `q : ℕ`
(`\label{thm:qfg-noetherian-groupring-homology}`). -/
theorem addGroupFG_groupHomology_trivial_int_of_commGroup_fg
    (G : Type) [CommGroup G] [Group.FG G] (q : ℕ) :
    AddGroup.FG (groupHomology (Rep.trivial ℤ G ℤ) q) :=
  finite_int_iff_addGroupFG.mp (finite_groupHomology_trivial_int_of_commGroup_fg G q)

/-- **Isomorphism Invariance of Commutative-Group Homology Finiteness**: if a group `H` admits a
multiplicative isomorphism `e : H ≃* G` onto a finitely generated commutative group `G`, then
`groupHomology A q` is finitely generated over `R` for every `R`-finitely generated `A : Rep R H`
and every `q : ℕ` (`\label{thm:qfg-noetherian-groupring-homology}`). -/
theorem finite_groupHomology_of_mulEquiv_commGroup_fg
    {R H G : Type u} [CommRing R] [IsNoetherianRing R] [Group H] [CommGroup G] [Group.FG G]
    (e : H ≃* G) (A : Rep.{u} R H) [Module.Finite R A.V] (q : ℕ) :
    Module.Finite R (groupHomology A q) := by
  let B : Rep.{u} R G := Rep.of (A.ρ.comp e.symm.toMonoidHom)
  have hfinB : Module.Finite R B.V := ‹Module.Finite R A.V›
  have hfinHB : Module.Finite R (groupHomology B q) := finite_groupHomology_of_commGroup_fg B q
  let isoH : groupHomology A q ≅ groupHomology B q :=
    groupHomology.mapIso e (LinearEquiv.refl R A.V)
      (fun h ↦ by
        ext x
        change A.ρ h x = A.ρ (e.symm (e h)) x
        rw [e.symm_apply_apply]) q
  exact Module.Finite.equiv isoH.symm.toLinearEquiv

end NoetherianGroupRingHomology

/-! ### 3. Dirichlet unit theorem and homology of arithmetic `GL₀(𝓞 F)` and `GL₁(𝓞 F)` -/

section ArithmeticGL01

/-- **Dirichlet Unit Finite Generation**: for every number field `F`, the group of units `(𝓞 F)ˣ`
of its ring of integers is finitely generated (`\label{thm:qfg-arithmetic-gl01-dirichlet}`). -/
theorem fg_units_ringOfIntegers (F : Type u) [Field F] [NumberField F] :
    Group.FG (𝓞 F)ˣ := by
  let S : Set (𝓞 F)ˣ :=
    Set.range (NumberField.Units.fundSystem F) ∪
      Set.range (Subtype.val : NumberField.Units.torsion F → (𝓞 F)ˣ)
  have hS_fin : S.Finite :=
    Set.Finite.union (Set.finite_range (NumberField.Units.fundSystem F))
      (Set.finite_range (Subtype.val : NumberField.Units.torsion F → (𝓞 F)ˣ))
  have hS_cl : Subgroup.closure S = ⊤ := by
    dsimp [S]
    rw [Subtype.range_coe, Subgroup.closure_union, Subgroup.closure_eq]
    exact NumberField.Units.closure_fundSystem_sup_torsion_eq_top F
  exact Group.fg_iff.mpr ⟨S, hS_cl, hS_fin⟩

/-- Canonical multiplicative isomorphism `GL (Fin 1) C ≃* Cˣ` given by `1 × 1` determinant and
`PaperLib.Algebra.KTheory.glOfUnits` (`\label{thm:qfg-arithmetic-gl01-dirichlet}`). -/
def glOneUnitsMulEquiv (C : Type u) [CommRing C] :
    Matrix.GeneralLinearGroup (Fin 1) C ≃* Cˣ where
  toFun := Matrix.GeneralLinearGroup.det
  invFun := PaperLib.Algebra.KTheory.glOfUnits C
  left_inv A := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp
  right_inv u := by
    ext
    simp
  map_mul' := map_mul Matrix.GeneralLinearGroup.det

@[simp]
theorem glOneUnitsMulEquiv_apply (C : Type u) [CommRing C]
    (A : Matrix.GeneralLinearGroup (Fin 1) C) :
    glOneUnitsMulEquiv C A = Matrix.GeneralLinearGroup.det A :=
  rfl

@[simp]
theorem glOneUnitsMulEquiv_symm_apply (C : Type u) [CommRing C] (u : Cˣ) :
    (glOneUnitsMulEquiv C).symm u = PaperLib.Algebra.KTheory.glOfUnits C u :=
  rfl

/-- For every number field `F`, the arithmetic group `GL₁(𝓞 F)` is finitely generated
(`\label{thm:qfg-arithmetic-gl01-dirichlet}`). -/
theorem fg_gl_fin_one_ringOfIntegers (F : Type u) [Field F] [NumberField F] :
    Group.FG (Matrix.GeneralLinearGroup (Fin 1) (𝓞 F)) := by
  have hfg : Group.FG (𝓞 F)ˣ := fg_units_ringOfIntegers F
  exact Group.fg_of_surjective
    (f := (glOneUnitsMulEquiv (𝓞 F)).symm.toMonoidHom)
    (glOneUnitsMulEquiv (𝓞 F)).symm.surjective

/-- Over any ring `R`, the rank-`0` general linear group `GL₀(R)` is trivial (`Subsingleton`)
(`\label{thm:qfg-arithmetic-gl01-dirichlet}`). -/
theorem subsingleton_gl_fin_zero (R : Type u) [Ring R] :
    Subsingleton (Matrix.GeneralLinearGroup (Fin 0) R) :=
  ⟨fun _ _ ↦ Units.ext (Matrix.ext fun i ↦ Fin.elim0 i)⟩

/-- All-degree integral group homology finiteness for `(𝓞 F)ˣ` over any number field `F`
(`\label{thm:qfg-arithmetic-gl01-dirichlet}`). -/
theorem finite_groupHomology_units_ringOfIntegers (F : Type) [Field F] [NumberField F] (q : ℕ) :
    Module.Finite ℤ (groupHomology (Rep.trivial ℤ (𝓞 F)ˣ ℤ) q) := by
  have hfg : Group.FG (𝓞 F)ˣ := fg_units_ringOfIntegers F
  exact finite_groupHomology_trivial_int_of_commGroup_fg (𝓞 F)ˣ q

/-- All-degree homology finiteness for `GL₀(𝓞 F)` with coefficients in any `R`-finitely generated
representation (`\label{thm:qfg-arithmetic-gl01-dirichlet}`). -/
theorem finite_groupHomology_gl_zero_of_finite {R F : Type u} [CommRing R] [IsNoetherianRing R]
    [Field F]
    (A : Rep.{u} R (Matrix.GeneralLinearGroup (Fin 0) (𝓞 F))) [Module.Finite R A.V] (q : ℕ) :
    Module.Finite R (groupHomology A q) := by
  have hsub : Subsingleton (Matrix.GeneralLinearGroup (Fin 0) (𝓞 F)) :=
    subsingleton_gl_fin_zero (𝓞 F)
  exact finite_groupHomology_of_finiteGroup A q

/-- For every field `F` (in particular every number field) and every `q : ℕ`, `H_q(GL₀(𝓞 F), ℤ)` is
finitely generated over `ℤ` (`\label{thm:qfg-arithmetic-gl01-dirichlet}`). -/
theorem finite_groupHomology_gl_zero_ringOfIntegers (F : Type) [Field F]
    (q : ℕ) :
    Module.Finite ℤ
      (groupHomology (Rep.trivial ℤ (Matrix.GeneralLinearGroup (Fin 0) (𝓞 F)) ℤ) q) :=
  finite_groupHomology_gl_zero_of_finite
    (Rep.trivial ℤ (Matrix.GeneralLinearGroup (Fin 0) (𝓞 F)) ℤ) q

/-- All-degree homology finiteness for `GL₁(𝓞 F)` with coefficients in any `R`-finitely generated
representation (`\label{thm:qfg-arithmetic-gl01-dirichlet}`). -/
theorem finite_groupHomology_gl_one_of_finite {R F : Type u} [CommRing R] [IsNoetherianRing R]
    [Field F] [NumberField F]
    (A : Rep.{u} R (Matrix.GeneralLinearGroup (Fin 1) (𝓞 F))) [Module.Finite R A.V] (q : ℕ) :
    Module.Finite R (groupHomology A q) := by
  have hfg : Group.FG (𝓞 F)ˣ := fg_units_ringOfIntegers F
  exact finite_groupHomology_of_mulEquiv_commGroup_fg (glOneUnitsMulEquiv (𝓞 F)) A q

/-- For every number field `F` and every `q : ℕ`, `H_q(GL₁(𝓞 F), ℤ)` is finitely generated over `ℤ`
(`\label{thm:qfg-arithmetic-gl01-dirichlet}`). -/
theorem finite_groupHomology_gl_one_ringOfIntegers (F : Type) [Field F] [NumberField F]
    (q : ℕ) :
    Module.Finite ℤ
      (groupHomology (Rep.trivial ℤ (Matrix.GeneralLinearGroup (Fin 1) (𝓞 F)) ℤ) q) :=
  finite_groupHomology_gl_one_of_finite
    (Rep.trivial ℤ (Matrix.GeneralLinearGroup (Fin 1) (𝓞 F)) ℤ) q

end ArithmeticGL01

/-! ### 4. Unconditional finite generation of `K₁(ℤ)` and norm-Euclidean `K₁(𝓞 F)` -/

section EuclideanK1Finiteness

/-- Multiplicative isomorphism `K₁(ℤ) ≃* Multiplicative (ZMod 2)` induced by the stabilized
determinant (`\label{thm:qfg-euclidean-k1-finiteness}`). -/
noncomputable def algebraicK1IntMulEquivZModTwo :
    TauCeti.AlgebraicK1 ℤ ≃* Multiplicative (ZMod 2) :=
  (TauCeti.AlgebraicK1.detEquivOfEuclideanDomain ℤ).trans TauCeti.intUnitsMulEquivZModTwo

/-- `K₁(ℤ)` is a finite group (`\label{thm:qfg-euclidean-k1-finiteness}`). -/
theorem finite_algebraicK1_int : Finite (TauCeti.AlgebraicK1 ℤ) :=
  Finite.of_equiv (Multiplicative (ZMod 2)) algebraicK1IntMulEquivZModTwo.symm.toEquiv

/-- `K₁(ℤ)` has exact cardinality `2` (`\label{thm:qfg-euclidean-k1-finiteness}`). -/
theorem natCard_algebraicK1_int : Nat.card (TauCeti.AlgebraicK1 ℤ) = 2 := by
  rw [Nat.card_congr algebraicK1IntMulEquivZModTwo.toEquiv]
  change Nat.card (ZMod 2) = 2
  exact Nat.card_zmod 2

/-- **Unconditional Finite Generation of `K₁(ℤ)`** (`\label{thm:qfg-euclidean-k1-finiteness}`). -/
theorem fg_algebraicK1_int : Group.FG (TauCeti.AlgebraicK1 ℤ) := by
  have hfin : Finite (TauCeti.AlgebraicK1 ℤ) := finite_algebraicK1_int
  exact Group.fg_iff.mpr ⟨Set.univ, Subgroup.closure_univ, Set.finite_univ⟩

/-- Additive-group formulation `AddGroup.FG (Additive (TauCeti.AlgebraicK1 ℤ))`
(`\label{thm:qfg-euclidean-k1-finiteness}`). -/
theorem addGroupFG_additive_algebraicK1_int :
    AddGroup.FG (Additive (TauCeti.AlgebraicK1 ℤ)) :=
  GroupFG.iff_add_fg.mp fg_algebraicK1_int

/-- Predicate asserting that the given `CommRing` structure on `C` extends to a `EuclideanDomain`
structure without altering its ring operations (`\label{thm:qfg-euclidean-k1-finiteness}`). -/
def IsEuclideanCommRing (C : Type u) [inst : CommRing C] : Prop :=
  ∃ E : EuclideanDomain C, E.toCommRing = inst

/-- Every `EuclideanDomain S` satisfies `IsEuclideanCommRing S` with its canonical `CommRing`
structure (`\label{thm:qfg-euclidean-k1-finiteness}`). -/
theorem isEuclideanCommRing_of_euclideanDomain (S : Type u) [E : EuclideanDomain S] :
    IsEuclideanCommRing S :=
  ⟨E, rfl⟩

/-- `IsEuclideanCommRing` is preserved along any ring isomorphism `e : S ≃+* C` from a Euclidean
domain `S` (`\label{thm:qfg-euclidean-k1-finiteness}`). -/
theorem isEuclideanCommRing_of_ringEquiv {S : Type v} [EuclideanDomain S]
    {C : Type u} [inst : CommRing C] (e : S ≃+* C) :
    IsEuclideanCommRing C := by
  refine ⟨
    { inst with
      exists_pair_ne := ⟨e 0, e 1, fun h ↦ zero_ne_one (e.injective h)⟩
      quotient := fun a b ↦ e (e.symm a / e.symm b)
      quotient_zero := fun _ ↦ by simp
      remainder := fun a b ↦ e (e.symm a % e.symm b)
      quotient_mul_add_remainder_eq := fun a b ↦ by
        apply e.symm.injective
        simp only [map_add, map_mul, RingEquiv.symm_apply_apply]
        exact EuclideanDomain.div_add_mod (e.symm a) (e.symm b)
      r := fun a b ↦ EuclideanDomain.r (e.symm a) (e.symm b)
      r_wellFounded := InvImage.wf (fun x : C ↦ e.symm x) EuclideanDomain.r_wellFounded
      remainder_lt := fun a b hb ↦ by
        simp only [RingEquiv.symm_apply_apply]
        exact EuclideanDomain.mod_lt (e.symm a) fun h0 ↦
          hb (e.symm.injective (by simpa using h0))
      mul_left_not_lt := fun a b hb ↦ by
        simp only [map_mul]
        exact EuclideanDomain.mul_left_not_lt (e.symm a) fun h0 ↦
          hb (e.symm.injective (by simpa using h0)) },
    rfl⟩

/-- Any commutative ring satisfying `IsEuclideanCommRing C` has trivial special `K₁`-group
`Subsingleton (PaperLib.Algebra.KTheory.SpecialK1 C)`
(`\label{thm:qfg-euclidean-k1-finiteness}`). -/
theorem subsingleton_specialK1_of_isEuclideanCommRing {C : Type u} [inst : CommRing C]
    (hE : IsEuclideanCommRing C) :
    Subsingleton (PaperLib.Algebra.KTheory.SpecialK1 C) := by
  rcases hE with ⟨E, hEq⟩
  cases hEq
  exact @TauCeti.instSubsingletonSpecialK1OfEuclideanDomain C E

/-- For any number field `F` with `Subsingleton (PaperLib.Algebra.KTheory.SpecialK1 (𝓞 F))`,
`K₁(𝓞 F)` is finitely generated (`\label{thm:qfg-euclidean-k1-finiteness}`). -/
theorem fg_algebraicK1_ringOfIntegers_of_subsingleton_specialK1
    (F : Type u) [Field F] [NumberField F]
    [Subsingleton (PaperLib.Algebra.KTheory.SpecialK1 (𝓞 F))] :
    Group.FG (TauCeti.AlgebraicK1 (𝓞 F)) := by
  have hfg : Group.FG (𝓞 F)ˣ := fg_units_ringOfIntegers F
  exact Group.fg_of_surjective
    (f := (TauCeti.AlgebraicK1.detEquivOfSubsingletonSpecialK1 (𝓞 F)).symm.toMonoidHom)
    (TauCeti.AlgebraicK1.detEquivOfSubsingletonSpecialK1 (𝓞 F)).symm.surjective

/-- **Unconditional Finite Generation of Norm-Euclidean `K₁(𝓞 F)`**: for every number field `F`
whose ring of integers `𝓞 F` satisfies `IsEuclideanCommRing (𝓞 F)`, `TauCeti.AlgebraicK1 (𝓞 F)`
is finitely generated (`\label{thm:qfg-euclidean-k1-finiteness}`). -/
theorem fg_algebraicK1_ringOfIntegers_of_isEuclideanCommRing
    (F : Type u) [Field F] [NumberField F] (hE : IsEuclideanCommRing (𝓞 F)) :
    Group.FG (TauCeti.AlgebraicK1 (𝓞 F)) := by
  have hsub : Subsingleton (PaperLib.Algebra.KTheory.SpecialK1 (𝓞 F)) :=
    subsingleton_specialK1_of_isEuclideanCommRing hE
  exact fg_algebraicK1_ringOfIntegers_of_subsingleton_specialK1 F

/-- Additive-group formulation `AddGroup.FG (Additive (TauCeti.AlgebraicK1 (𝓞 F)))` for every
number field `F` with Euclidean `𝓞 F` (`\label{thm:qfg-euclidean-k1-finiteness}`). -/
theorem addGroupFG_additive_algebraicK1_ringOfIntegers_of_isEuclideanCommRing
    (F : Type u) [Field F] [NumberField F] (hE : IsEuclideanCommRing (𝓞 F)) :
    AddGroup.FG (Additive (TauCeti.AlgebraicK1 (𝓞 F))) :=
  GroupFG.iff_add_fg.mp (fg_algebraicK1_ringOfIntegers_of_isEuclideanCommRing F hE)

/-- Direct formulation for any `[EuclideanDomain S]` ring-isomorphic (`S ≃+* 𝓞 F`) to the ring of
integers of a number field `F` (`\label{thm:qfg-euclidean-k1-finiteness}`). -/
theorem fg_algebraicK1_of_ringEquiv_ringOfIntegers
    (F : Type u) [Field F] [NumberField F] {S : Type v} [EuclideanDomain S] (e : S ≃+* 𝓞 F) :
    Group.FG (TauCeti.AlgebraicK1 S) := by
  have hfgO : Group.FG (𝓞 F)ˣ := fg_units_ringOfIntegers F
  let equivK1 : (𝓞 F)ˣ ≃* TauCeti.AlgebraicK1 S :=
    (Units.mapEquiv e.symm.toMulEquiv).trans
      (TauCeti.AlgebraicK1.detEquivOfEuclideanDomain S).symm
  exact Group.fg_of_surjective (f := equivK1.toMonoidHom) equivK1.surjective

end EuclideanK1Finiteness

/-! ### 5. Concrete witnesses and `ℚˣ` sharpness counterexamples -/

section WitnessesAndCounterexamples

/-- Ring of integers `𝓞 ℚ` of `ℚ` satisfies `IsEuclideanCommRing (𝓞 ℚ)` via
`Rat.ringOfIntegersEquiv` (`\label{prop:qfg-witnesses-rat-counterexample}`). -/
theorem isEuclideanCommRing_ringOfIntegers_rat : IsEuclideanCommRing (𝓞 ℚ) :=
  isEuclideanCommRing_of_ringEquiv Rat.ringOfIntegersEquiv.symm

/-- Concrete witnesses for group homology and `K₁` finiteness on `Multiplicative ℤ` and the
rational number field `ℚ` (`𝓞 ℚ ≃+* ℤ`) (`\label{prop:qfg-witnesses-rat-counterexample}`). -/
theorem witness_arithmetic_homology_and_k1_rat :
    IsNoetherianRing (MonoidAlgebra ℤ (Multiplicative ℤ)) ∧
    (∀ q : ℕ, Module.Finite ℤ (groupHomology (Rep.trivial ℤ (Multiplicative ℤ) ℤ) q)) ∧
    Group.FG (𝓞 ℚ)ˣ ∧
    Group.FG (Matrix.GeneralLinearGroup (Fin 1) (𝓞 ℚ)) ∧
    (∀ q : ℕ,
      Module.Finite ℤ
        (groupHomology (Rep.trivial ℤ (Matrix.GeneralLinearGroup (Fin 1) (𝓞 ℚ)) ℤ) q)) ∧
    Group.FG (TauCeti.AlgebraicK1 (𝓞 ℚ)) ∧
    Nontrivial (TauCeti.AlgebraicK1 (𝓞 ℚ)) := by
  have hfgMultZ : Group.FG (Multiplicative ℤ) := AddGroup.fg_iff_mul_fg.mp inferInstance
  refine ⟨isNoetherianRing_monoidAlgebra_of_fg ℤ (Multiplicative ℤ),
    fun q ↦ finite_groupHomology_trivial_int_of_commGroup_fg (Multiplicative ℤ) q,
    fg_units_ringOfIntegers ℚ,
    fg_gl_fin_one_ringOfIntegers ℚ,
    finite_groupHomology_gl_one_ringOfIntegers ℚ,
    fg_algebraicK1_ringOfIntegers_of_isEuclideanCommRing ℚ isEuclideanCommRing_ringOfIntegers_rat,
    ?_⟩
  refine ⟨1, TauCeti.AlgebraicK1.ofUnits (𝓞 ℚ) (-1), fun h ↦ ?_⟩
  have hdet := congrArg (PaperLib.Algebra.KTheory.AlgebraicK1.det (𝓞 ℚ)) h
  rw [map_one, PaperLib.Algebra.KTheory.AlgebraicK1.det_ofUnits] at hdet
  have hval : ((1 : 𝓞 ℚ) : ℚ) = ((-1 : 𝓞 ℚ) : ℚ) :=
    congrArg (fun u : (𝓞 ℚ)ˣ ↦ ((u : 𝓞 ℚ) : ℚ)) hdet
  norm_num at hval

/-- Subgroup `H_p ≤ ℚˣ` of nonzero rationals representable as `a / b` with `b ≠ 0`, `p ∤ a`, and
`p ∤ b` for a prime `p` (`\label{prop:qfg-witnesses-rat-counterexample}`). -/
def ratPrimeFreeSubgroup (p : ℕ) (hp : Nat.Prime p) : Subgroup ℚˣ where
  carrier := {u : ℚˣ | ∃ (a b : ℤ), b ≠ 0 ∧ ¬ ((p : ℤ) ∣ a) ∧ ¬ ((p : ℤ) ∣ b) ∧
    (u : ℚ) = (a : ℚ) / (b : ℚ)}
  one_mem' := by
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    exact ⟨1, 1, one_ne_zero, hpZ.not_dvd_one, hpZ.not_dvd_one, by norm_num⟩
  mul_mem' := by
    rintro u v ⟨a₁, b₁, hb₁, hpa₁, hpb₁, hu⟩ ⟨a₂, b₂, hb₂, hpa₂, hpb₂, hv⟩
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_, ?_, ?_⟩
    · intro hdvd
      rcases hpZ.dvd_or_dvd hdvd with h₁ | h₂
      · exact hpa₁ h₁
      · exact hpa₂ h₂
    · intro hdvd
      rcases hpZ.dvd_or_dvd hdvd with h₁ | h₂
      · exact hpb₁ h₁
      · exact hpb₂ h₂
    · simp only [Units.val_mul, hu, hv, Int.cast_mul, div_mul_div_comm]
  inv_mem' := by
    rintro u ⟨a, b, hb, hpa, hpb, hu⟩
    have ha : a ≠ 0 := fun ha0 ↦ Units.ne_zero u (by rw [hu, ha0, Int.cast_zero, zero_div])
    exact ⟨b, a, ha, hpb, hpa, by rw [Units.val_inv_eq_inv_val, hu, inv_div]⟩

private lemma prime_unit_not_mem_ratPrimeFreeSubgroup (p : ℕ) (hp : Nat.Prime p) :
    Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero) ∉ ratPrimeFreeSubgroup p hp := by
  rintro ⟨a, b, hb, hpa, _, hpeq⟩
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hval : (p : ℚ) = (a : ℚ) / (b : ℚ) := hpeq
  have hmulQ : ((p : ℤ) : ℚ) * (b : ℚ) = (a : ℚ) := by
    simpa using ((div_eq_iff hbQ).mp hval.symm).symm
  have hmulZ : (p : ℤ) * b = a := by exact_mod_cast hmulQ
  exact hpa ⟨b, hmulZ.symm⟩

private lemma mem_ratPrimeFreeSubgroup_of_gt (u : ℚˣ) {p : ℕ} (hp : Nat.Prime p)
    (hgt : max u.val.num.natAbs u.val.den < p) :
    u ∈ ratPrimeFreeSubgroup p hp := by
  have hnum_lt : u.val.num.natAbs < p := lt_of_le_of_lt (le_max_left _ _) hgt
  have hden_lt : u.val.den < p := lt_of_le_of_lt (le_max_right _ _) hgt
  have hnum_pos : 0 < u.val.num.natAbs :=
    Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (Units.ne_zero u))
  have hnot_dvd_num : ¬ ((p : ℤ) ∣ u.val.num) := by
    rw [← Int.dvd_natAbs, Int.ofNat_dvd]
    exact Nat.not_dvd_of_pos_of_lt hnum_pos hnum_lt
  have hnot_dvd_den : ¬ ((p : ℤ) ∣ (u.val.den : ℤ)) := by
    rw [Int.ofNat_dvd]
    exact Nat.not_dvd_of_pos_of_lt u.val.den_pos hden_lt
  refine ⟨u.val.num, (u.val.den : ℤ), Nat.cast_ne_zero.mpr u.val.den_nz,
    hnot_dvd_num, hnot_dvd_den, ?_⟩
  simpa using (Rat.num_div_den u.val).symm

/-- **Sharpness Counterexample (`ℚˣ`)**: the multiplicative group `ℚˣ` of the rational number
field is *not* finitely generated (`\label{prop:qfg-witnesses-rat-counterexample}`). -/
theorem not_groupFG_ratUnits : ¬ Group.FG ℚˣ := by
  classical
  intro hfg
  obtain ⟨S, hS_cl, hS_fin⟩ := Group.fg_iff.mp hfg
  let Sfin : Finset ℚˣ := hS_fin.toFinset
  let B : ℕ := Sfin.sup (fun u : ℚˣ ↦ max u.val.num.natAbs u.val.den)
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 1)
  have hle : Subgroup.closure S ≤ ratPrimeFreeSubgroup p hp := by
    rw [Subgroup.closure_le]
    intro u hu
    have huSfin : u ∈ Sfin := hS_fin.mem_toFinset.mpr hu
    have huB : max u.val.num.natAbs u.val.den ≤ B :=
      Finset.le_sup (f := fun v : ℚˣ ↦ max v.val.num.natAbs v.val.den) huSfin
    exact mem_ratPrimeFreeSubgroup_of_gt u hp (lt_of_le_of_lt huB (by lia))
  have htop_le : (⊤ : Subgroup ℚˣ) ≤ ratPrimeFreeSubgroup p hp := hS_cl ▸ hle
  exact prime_unit_not_mem_ratPrimeFreeSubgroup p hp (htop_le (Subgroup.mem_top _))

/-- `GL₁(ℚ)` is not finitely generated (`\label{prop:qfg-witnesses-rat-counterexample}`). -/
theorem not_groupFG_gl_fin_one_rat :
    ¬ Group.FG (Matrix.GeneralLinearGroup (Fin 1) ℚ) := by
  intro hfg
  exact not_groupFG_ratUnits
    (Group.fg_of_surjective (f := (glOneUnitsMulEquiv ℚ).toMonoidHom)
      (glOneUnitsMulEquiv ℚ).surjective)

/-- **Sharpness for `K₁`**: `TauCeti.AlgebraicK1 ℚ` is *not* finitely generated, showing that
Quillen's finite generation theorem fails when `𝓞 F` is replaced by `F = ℚ`
(`\label{prop:qfg-witnesses-rat-counterexample}`). -/
theorem not_groupFG_algebraicK1_rat : ¬ Group.FG (TauCeti.AlgebraicK1 ℚ) := by
  intro hfg
  exact not_groupFG_ratUnits
    (Group.fg_of_surjective (f := (TauCeti.AlgebraicK1.detEquivOfEuclideanDomain ℚ).toMonoidHom)
      (TauCeti.AlgebraicK1.detEquivOfEuclideanDomain ℚ).surjective)

/-- Additive-group sharpness `¬ AddGroup.FG (Additive (TauCeti.AlgebraicK1 ℚ))`
(`\label{prop:qfg-witnesses-rat-counterexample}`). -/
theorem not_addGroupFG_additive_algebraicK1_rat :
    ¬ AddGroup.FG (Additive (TauCeti.AlgebraicK1 ℚ)) := by
  intro hfg
  exact not_groupFG_algebraicK1_rat (GroupFG.iff_add_fg.mpr hfg)

/-- **Sharpness for Arithmetic Group Homology**: `H₁(GL₁(ℚ), ℤ)` is *not* finitely generated over
`ℤ`, showing that Borel–Serre homology finiteness also requires `𝓞 F` rather than `F = ℚ`
(`\label{prop:qfg-witnesses-rat-counterexample}`). -/
theorem not_finite_groupHomology_gl_fin_one_rat :
    ¬ Module.Finite ℤ
      (groupHomology (Rep.trivial ℤ (Matrix.GeneralLinearGroup (Fin 1) ℚ) ℤ) 1) := by
  intro hfin
  let isoGL :
      groupHomology (Rep.trivial ℤ (Matrix.GeneralLinearGroup (Fin 1) ℚ) ℤ) 1 ≅
        groupHomology (Rep.trivial ℤ ℚˣ ℤ) 1 :=
    groupHomology.mapIso (glOneUnitsMulEquiv ℚ) (LinearEquiv.refl ℤ ℤ) (fun _ ↦ rfl) 1
  have hfinU : Module.Finite ℤ (groupHomology (Rep.trivial ℤ ℚˣ ℤ) 1) :=
    Module.Finite.equiv isoGL.toLinearEquiv
  let equivAb : groupHomology (Rep.trivial ℤ ℚˣ ℤ) 1 ≃ₗ[ℤ] Additive (Group.Abelianization ℚˣ) :=
    ((groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ ℚˣ ℤ)).toIntLinearEquiv).trans
      (TensorProduct.rid ℤ (Additive (Group.Abelianization ℚˣ)))
  have hfinAb : Module.Finite ℤ (Additive (Group.Abelianization ℚˣ)) := Module.Finite.equiv equivAb
  have hfgAb : Group.FG (Group.Abelianization ℚˣ) :=
    GroupFG.iff_add_fg.mpr (Module.Finite.iff_addGroup_fg.mp hfinAb)
  let abToRat : Group.Abelianization ℚˣ →* ℚˣ := Group.Abelianization.lift (MonoidHom.id ℚˣ)
  have hsurj : Function.Surjective abToRat := fun u ↦ ⟨Group.Abelianization.of u, by simp [abToRat]⟩
  exact not_groupFG_ratUnits (Group.fg_of_surjective (f := abToRat) hsurj)

end WitnessesAndCounterexamples

end NumberTheory.KTheory.QuillenFiniteGeneration
