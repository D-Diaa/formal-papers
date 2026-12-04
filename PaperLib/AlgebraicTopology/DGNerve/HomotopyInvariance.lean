module

public import TauCeti.AlgebraicTopology.DoldKan.HomotopyGroups
public import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.SingleHomology
import TauCeti.Algebra.Homology.DerivedCategory.KProjective

/-!
# Dold–Kan Homotopy Invariance, Trivial Fibrations, and Quasi-Isomorphism Reflection

This module establishes the homological and simplicial-module core characterizing connective
quasi-isomorphisms and simplicial homotopy equivalences on Dold–Kan spaces over an arbitrary ring
`R`:

1. **Good-truncation quasi-isomorphism criterion (`CochainComplex`)**: a morphism `φ : K ⟶ L` in
   `CochainComplex (ModuleCat R) ℤ` induces a quasi-isomorphism on good homological truncations
   `HomologicalComplex.truncLE'Map φ ComplexShape.embeddingDownNat` in
   `ChainComplex (ModuleCat R) ℕ` if and only if `HomologicalComplex.homologyMap φ d` is an
   isomorphism in every nonpositive cohomological degree `d ≤ 0`
   (`CochainComplex.quasiIso_truncLE'Map_embeddingDownNat_iff`).
2. **Degreewise surjective projective resolutions and `K`-projective lifting (`ChainComplex`)**:
   every chain complex `A : ChainComplex (ModuleCat R) ℕ` admits an inductively constructed chain
   complex `P` of projective `R`-modules together with a degreewise surjective quasi-isomorphism
   `α : P ⟶ A` (`ChainComplex.exists_projective_surjective_quasiIso`), and any quasi-isomorphism
   `φ : A ⟶ B` lifts across such resolutions to a chain homotopy equivalence `f : P ⟶ Q` with
   `f ≫ α_B` chain homotopic to `α_A ≫ φ`
   (`ChainComplex.exists_projective_homotopyEquiv_of_quasiIso`).
3. **Trivial Kan fibration and Dold shrinking of `Γ(α)` (`ChainComplex`)**: for every degreewise
   surjective quasi-isomorphism `α : P ⟶ A` in `ChainComplex (ModuleCat R) ℕ`, the underlying
   simplicial map of `Idempotents.DoldKan.Γ.map α` has the right lifting property with respect to
   all monomorphisms of simplicial sets
   (`ChainComplex.rlp_monomorphisms_doldKanΓ_of_surjective_quasiIso`), and therefore admits a
   section that is a simplicial homotopy inverse
   (`ChainComplex.exists_homotopy_inverse_doldKanΓ_of_surjective_quasiIso`).
4. **Pointed homotopy invariance on simplicial modules and quasi-isomorphism reflection**:
   a free simplicial homotopy into a simplicial `R`-module between maps sending a base vertex `x₀`
   to `0` induces equal maps on positive combinatorial homotopy groups `SSet.KanComplex.π (n + 1)`
   (`CategoryTheory.SimplicialObject.kanComplex_π_map_eq_of_homotopy`); together with
   `SSet.KanComplex.π.equivPiZero`, a chain map `f : A ⟶ B` whose Dold–Kan image admits a
   simplicial homotopy inverse is a quasi-isomorphism
   (`ChainComplex.quasiIso_of_exists_homotopy_inverse_doldKanΓ`).

## Main declarations

* `CochainComplex.quasiIso_truncLE'Map_embeddingDownNat_iff`: good-truncation quasi-isomorphism
  characterization in nonpositive cohomological degrees `d ≤ 0`.
* `ChainComplex.exists_projective_surjective_quasiIso`: inductive construction of degreewise
  surjective projective resolutions in `ChainComplex (ModuleCat R) ℕ`.
* `ChainComplex.exists_projective_homotopyEquiv_of_quasiIso`: lifting of a quasi-isomorphism in
  `ChainComplex (ModuleCat R) ℕ` to a chain homotopy equivalence between degreewise surjective
  projective resolutions.
* `SSet.KanComplex.π.equivPiZero`, `SSet.KanComplex.π.equivPiZero_map`: natural bijection between
  `SSet.KanComplex.π 0 X x₀` and `SSet.π₀ X` for a simplicial set `X` and base vertex `x₀`.
* `ChainComplex.rlp_monomorphisms_doldKanΓ_of_surjective_quasiIso`,
  `ChainComplex.exists_homotopy_inverse_doldKanΓ_of_surjective_quasiIso`: trivial Kan fibration
  property and Dold shrinking homotopy inverse for `Γ(α)` of a degreewise surjective
  quasi-isomorphism.
* `CategoryTheory.SimplicialObject.kanComplex_π_map_eq_of_homotopy`: pointed homotopy invariance on
  positive homotopy groups for free simplicial homotopies into simplicial modules.
* `ChainComplex.quasiIso_of_exists_homotopy_inverse_doldKanΓ`: converse reflection of simplicial
  homotopy equivalences on `Γ(f)` to quasi-isomorphisms, accompanied by `[Nontrivial]` witnesses
  over `ℤ` (`ChainComplex.not_quasiIso_zero_single_int`,
  `CochainComplex.quasiIso_truncLE'Map_zero_single_pos_int`).
-/

public section

open CategoryTheory Simplicial HomologicalComplex Limits Opposite SSet
open MonoidalCategory CartesianMonoidalCategory

universe v

/-! ### 1. Good-truncation quasi-isomorphism characterization (`CochainComplex`) -/

namespace CochainComplex

section TruncLEQuasiIso

variable {R : Type*} [Ring R]

/-- A morphism `φ : K ⟶ L` of `ℤ`-indexed cochain complexes of `R`-modules induces a
quasi-isomorphism on good homological truncations
`HomologicalComplex.truncLE'Map φ ComplexShape.embeddingDownNat` if and only if it induces an
isomorphism on cohomology in every nonpositive degree `d ≤ 0`. -/
theorem quasiIso_truncLE'Map_embeddingDownNat_iff
    {K L : CochainComplex (ModuleCat.{v} R) ℤ} (φ : K ⟶ L) :
    QuasiIso (HomologicalComplex.truncLE'Map φ ComplexShape.embeddingDownNat) ↔
      ∀ d : ℤ, d ≤ 0 → IsIso (HomologicalComplex.homologyMap φ d) := by
  rw [quasiIso_iff]
  constructor
  · intro h d hd
    lift -d to ℕ using neg_nonneg.2 hd with n hn
    have hd' : d = ComplexShape.embeddingDownNat.f n := by
      simp only [ComplexShape.embeddingDownNat_f]
      omega
    rw [hd']
    have : IsIso (homologyMap (truncLE'Map φ ComplexShape.embeddingDownNat) n) := by
      rw [← quasiIsoAt_iff_isIso_homologyMap]
      exact h n
    exact IsIso.of_isIso_fac_left
      (HomologicalComplex.truncLE'HomologyIso_hom_naturality
        (e := ComplexShape.embeddingDownNat) φ n).symm
  · intro h n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have : IsIso (homologyMap φ (ComplexShape.embeddingDownNat.f n)) :=
      h _ (by simp [ComplexShape.embeddingDownNat_f])
    exact IsIso.of_isIso_fac_right
      (HomologicalComplex.truncLE'HomologyIso_hom_naturality
        (e := ComplexShape.embeddingDownNat) φ n)

end TruncLEQuasiIso

end CochainComplex

/-! ### 2. Degreewise surjective projective resolutions and `K`-projective lifting -/

namespace ChainComplex

section ProjectiveResolution

variable {R : Type v} [Ring R]

private def stepSubmodule {Pprev Pcur Acur Anext : ModuleCat.{v} R}
    (dP : Pcur ⟶ Pprev) (αcur : Pcur ⟶ Acur) (dA : Anext ⟶ Acur) :
    Submodule R (Pcur × Anext) where
  carrier := {x | dP x.1 = 0 ∧ αcur x.1 = dA x.2}
  add_mem' {x y} hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' r x hx := ⟨by simp [hx.1], by simp [hx.2]⟩

private noncomputable def stepObj {Pprev Pcur Acur Anext : ModuleCat.{v} R}
    (dP : Pcur ⟶ Pprev) (αcur : Pcur ⟶ Acur) (dA : Anext ⟶ Acur) : ModuleCat.{v} R :=
  Projective.over (ModuleCat.of R (stepSubmodule dP αcur dA))

private instance stepObj_projective {Pprev Pcur Acur Anext : ModuleCat.{v} R}
    (dP : Pcur ⟶ Pprev) (αcur : Pcur ⟶ Acur) (dA : Anext ⟶ Acur) :
    Projective (stepObj dP αcur dA) :=
  inferInstanceAs (Projective (Projective.over _))

private noncomputable def stepD {Pprev Pcur Acur Anext : ModuleCat.{v} R}
    (dP : Pcur ⟶ Pprev) (αcur : Pcur ⟶ Acur) (dA : Anext ⟶ Acur) :
    stepObj dP αcur dA ⟶ Pcur :=
  Projective.π (ModuleCat.of R (stepSubmodule dP αcur dA)) ≫
    ModuleCat.ofHom (LinearMap.fst R Pcur Anext ∘ₗ (stepSubmodule dP αcur dA).subtype)

private noncomputable def stepAlpha {Pprev Pcur Acur Anext : ModuleCat.{v} R}
    (dP : Pcur ⟶ Pprev) (αcur : Pcur ⟶ Acur) (dA : Anext ⟶ Acur) :
    stepObj dP αcur dA ⟶ Anext :=
  Projective.π (ModuleCat.of R (stepSubmodule dP αcur dA)) ≫
    ModuleCat.ofHom (LinearMap.snd R Pcur Anext ∘ₗ (stepSubmodule dP αcur dA).subtype)

private lemma stepD_comp {Pprev Pcur Acur Anext : ModuleCat.{v} R}
    (dP : Pcur ⟶ Pprev) (αcur : Pcur ⟶ Acur) (dA : Anext ⟶ Acur) :
    stepD dP αcur dA ≫ dP = 0 := by
  ext x
  exact ((Projective.π (ModuleCat.of R (stepSubmodule dP αcur dA))) x).2.1

private lemma stepAlpha_comm {Pprev Pcur Acur Anext : ModuleCat.{v} R}
    (dP : Pcur ⟶ Pprev) (αcur : Pcur ⟶ Acur) (dA : Anext ⟶ Acur) :
    stepAlpha dP αcur dA ≫ dA = stepD dP αcur dA ≫ αcur := by
  ext x
  exact (((Projective.π (ModuleCat.of R (stepSubmodule dP αcur dA))) x).2.2).symm

private lemma step_exists_lift {Pprev Pcur Acur Anext : ModuleCat.{v} R}
    (dP : Pcur ⟶ Pprev) (αcur : Pcur ⟶ Acur) (dA : Anext ⟶ Acur)
    (z : Pcur) (a : Anext) (hz : dP z = 0) (ha : αcur z = dA a) :
    ∃ w : stepObj dP αcur dA, stepD dP αcur dA w = z ∧ stepAlpha dP αcur dA w = a := by
  have hsurj : Function.Surjective
      (Projective.π (ModuleCat.of R (stepSubmodule dP αcur dA))).hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  obtain ⟨w, hw⟩ := hsurj ⟨(z, a), hz, ha⟩
  exact ⟨w, congrArg (Prod.fst ∘ Subtype.val) hw, congrArg (Prod.snd ∘ Subtype.val) hw⟩

private structure ProjResFrame (A : ChainComplex (ModuleCat.{v} R) ℕ) (n : ℕ) where
  Pprev : ModuleCat.{v} R
  Pcur : ModuleCat.{v} R
  proj : Projective Pcur
  dP : Pcur ⟶ Pprev
  αcur : Pcur ⟶ A.X n

private noncomputable def projResFrame (A : ChainComplex (ModuleCat.{v} R) ℕ) :
    ∀ n : ℕ, ProjResFrame A n
  | 0 =>
      { Pprev := ModuleCat.of R PUnit.{v + 1}
        Pcur := Projective.over (A.X 0)
        proj := inferInstance
        dP := 0
        αcur := Projective.π (A.X 0) }
  | n + 1 =>
      let prev := projResFrame A n
      { Pprev := prev.Pcur
        Pcur := stepObj prev.dP prev.αcur (A.d (n + 1) n)
        proj := inferInstance
        dP := stepD prev.dP prev.αcur (A.d (n + 1) n)
        αcur := stepAlpha prev.dP prev.αcur (A.d (n + 1) n) }

private lemma projResFrame_dP_comp (A : ChainComplex (ModuleCat.{v} R) ℕ) (n : ℕ) :
    (projResFrame A (n + 1)).dP ≫ (projResFrame A n).dP = 0 :=
  stepD_comp _ _ _

private lemma projResFrame_comm (A : ChainComplex (ModuleCat.{v} R) ℕ) (n : ℕ) :
    (projResFrame A (n + 1)).αcur ≫ A.d (n + 1) n =
      (projResFrame A (n + 1)).dP ≫ (projResFrame A n).αcur :=
  stepAlpha_comm _ _ _

private noncomputable def projResComplex (A : ChainComplex (ModuleCat.{v} R) ℕ) :
    ChainComplex (ModuleCat.{v} R) ℕ :=
  ChainComplex.of (fun n ↦ (projResFrame A n).Pcur) (fun n ↦ (projResFrame A (n + 1)).dP)
    (fun n ↦ projResFrame_dP_comp A (n + 1))

private lemma projResComplex_d (A : ChainComplex (ModuleCat.{v} R) ℕ) (n : ℕ) :
    (projResComplex A).d (n + 1) n = (projResFrame A (n + 1)).dP :=
  ChainComplex.of_d (fun k ↦ (projResFrame A k).Pcur) (fun k ↦ (projResFrame A (k + 1)).dP) n

private instance projResComplex_projective (A : ChainComplex (ModuleCat.{v} R) ℕ) (n : ℕ) :
    Projective ((projResComplex A).X n) :=
  (projResFrame A n).proj

private noncomputable def projResHom (A : ChainComplex (ModuleCat.{v} R) ℕ) :
    projResComplex A ⟶ A where
  f n := (projResFrame A n).αcur
  comm' i j (hij : j + 1 = i) := by
    subst hij
    rw [projResComplex_d]
    exact projResFrame_comm A j

private lemma projResFrame_cycles_surj (A : ChainComplex (ModuleCat.{v} R) ℕ) :
    ∀ n : ℕ, (∀ a : A.X n, (∀ m, A.d n m a = 0) →
      ∃ z : (projResFrame A n).Pcur, (projResFrame A n).dP z = 0 ∧
        (projResFrame A n).αcur z = a) ∧
      Function.Surjective ((projResFrame A n).αcur).hom
  | 0 => by
      have hπ : Function.Surjective (Projective.π (A.X 0)).hom :=
        (ModuleCat.epi_iff_surjective (Projective.π (A.X 0))).1 inferInstance
      refine ⟨fun a _ ↦ ?_, hπ⟩
      obtain ⟨z, hz⟩ := hπ a
      exact ⟨z, rfl, hz⟩
  | n + 1 => by
      obtain ⟨hcyc, _⟩ := projResFrame_cycles_surj A n
      refine ⟨fun a ha ↦ ?_, fun a ↦ ?_⟩
      · obtain ⟨w, hw1, hw2⟩ := step_exists_lift (projResFrame A n).dP (projResFrame A n).αcur
          (A.d (n + 1) n) 0 a (map_zero _) (by rw [map_zero, ha n])
        exact ⟨w, hw1, hw2⟩
      · obtain ⟨z, hz1, hz2⟩ := hcyc (A.d (n + 1) n a)
          (fun m ↦ A.d_comp_d_apply (n + 1) n m a)
        obtain ⟨w, _, hw2⟩ := step_exists_lift (projResFrame A n).dP (projResFrame A n).αcur
          (A.d (n + 1) n) z a hz1 hz2
        exact ⟨w, hw2⟩

private lemma next_nat_eq_sub_one (n : ℕ) : (ComplexShape.down ℕ).next n = n - 1 := by
  cases n with
  | zero => exact ChainComplex.next_nat_zero
  | succ k => exact ChainComplex.next_nat_succ k

private instance projResHom_quasiIso (A : ChainComplex (ModuleCat.{v} R) ℕ) :
    QuasiIso (projResHom A) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨zx, rfl⟩ := (projResComplex A).moduleCat_homologyπ_surjective n x
    obtain ⟨zy, rfl⟩ := (projResComplex A).moduleCat_homologyπ_surjective n y
    rw [moduleCat_homologyMap_homologyπ, moduleCat_homologyMap_homologyπ] at hxy
    have hprev : (ComplexShape.down ℕ).prev n = n + 1 := ChainComplex.prev ℕ n
    obtain ⟨b, hb⟩ := (A.moduleCat_homologyπ_eq_iff hprev _ _).1 hxy
    rw [moduleCat_iCycles_cyclesMap_apply, moduleCat_iCycles_cyclesMap_apply, ← map_sub] at hb
    let z : (projResFrame A n).Pcur :=
      (projResComplex A).iCycles n zx - (projResComplex A).iCycles n zy
    have hz_dP : (projResFrame A n).dP z = 0 := by
      cases n with
      | zero => rfl
      | succ k =>
        rw [← projResComplex_d A k]
        change (projResComplex A).d (k + 1) k
          ((projResComplex A).iCycles (k + 1) zx - (projResComplex A).iCycles (k + 1) zy) = 0
        rw [map_sub, moduleCat_d_iCycles_apply, moduleCat_d_iCycles_apply, sub_self]
    obtain ⟨w, hw1, _⟩ := step_exists_lift (projResFrame A n).dP (projResFrame A n).αcur
      (A.d (n + 1) n) z b hz_dP hb.symm
    have hw_d : (projResComplex A).d (n + 1) n w =
        (projResComplex A).iCycles n zx - (projResComplex A).iCycles n zy := by
      rw [projResComplex_d]
      exact hw1
    exact (projResComplex A).moduleCat_homologyπ_eq_of_iCycles_sub_eq_d (m := n + 1) w hw_d.symm
  · have hnext : (ComplexShape.down ℕ).next n = n - 1 := next_nat_eq_sub_one n
    obtain ⟨a, ha, rfl⟩ := A.exists_homologyπ_moduleCatCyclesMk_eq (n - 1) hnext y
    obtain ⟨z, hz1, hz2⟩ := (projResFrame_cycles_surj A n).1 a
      (A.d_apply_eq_zero_of_d_next_apply_eq_zero hnext ha)
    have hzd : (projResComplex A).d n (n - 1) z = 0 := by
      cases n with
      | zero => rw [(projResComplex A).shape 0 0 (by simp)]; rfl
      | succ k => exact (congrArg (· z) (projResComplex_d A k)).trans hz1
    refine ⟨(projResComplex A).homologyπ n
      ((projResComplex A).moduleCatCyclesMk z (n - 1) hnext hzd), ?_⟩
    have hcomm := homologyMap_homologyπ_moduleCatCyclesMk (projResHom A) z (n - 1) hnext hzd
    refine hcomm.trans ?_
    congr 1
    apply A.moduleCat_iCycles_injective n
    rw [iCycles_moduleCatCyclesMk, iCycles_moduleCatCyclesMk]
    exact hz2

/-- Every nonnegatively graded chain complex `A` of `R`-modules admits a chain complex `P` of
projective `R`-modules together with a degreewise surjective quasi-isomorphism `α : P ⟶ A`. -/
theorem exists_projective_surjective_quasiIso (A : ChainComplex (ModuleCat.{v} R) ℕ) :
    ∃ (P : ChainComplex (ModuleCat.{v} R) ℕ) (α : P ⟶ A),
      (∀ n, Projective (P.X n)) ∧ (∀ n, Function.Surjective (α.f n).hom) ∧ QuasiIso α :=
  ⟨projResComplex A, projResHom A, projResComplex_projective A,
    fun n ↦ (projResFrame_cycles_surj A n).2, projResHom_quasiIso A⟩

attribute [local instance] HasDerivedCategory.standard in
/-- Every quasi-isomorphism `φ : A ⟶ B` in `ChainComplex (ModuleCat R) ℕ` lifts across
degreewise surjective projective resolutions `α_A : P ⟶ A` and `α_B : Q ⟶ B` to a chain
homotopy equivalence `f : P ⟶ Q` with inverse `g : Q ⟶ P` such that `f ≫ α_B` is chain
homotopic to `α_A ≫ φ`. -/
theorem exists_projective_homotopyEquiv_of_quasiIso
    {A B : ChainComplex (ModuleCat.{v} R) ℕ} (φ : A ⟶ B) [QuasiIso φ] :
    ∃ (P Q : ChainComplex (ModuleCat.{v} R) ℕ)
      (α_A : P ⟶ A) (α_B : Q ⟶ B) (f : P ⟶ Q) (g : Q ⟶ P),
      (∀ n, Projective (P.X n)) ∧ (∀ n, Projective (Q.X n)) ∧
      QuasiIso α_A ∧ QuasiIso α_B ∧
      (∀ n, Function.Surjective (α_A.f n).hom) ∧
      (∀ n, Function.Surjective (α_B.f n).hom) ∧
      Nonempty (Homotopy (f ≫ g) (𝟙 P)) ∧
      Nonempty (Homotopy (g ≫ f) (𝟙 Q)) ∧
      Nonempty (Homotopy (f ≫ α_B) (α_A ≫ φ)) := by
  let P := projResComplex A
  let Q := projResComplex B
  let α_A := projResHom A
  let α_B := projResHom B
  let e := ComplexShape.embeddingDownNat
  have hqiA : QuasiIso α_A := projResHom_quasiIso A
  have hqiB : QuasiIso α_B := projResHom_quasiIso B
  have : IsIso (DerivedCategory.Q.map (extendMap α_A e)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ (extendMap α_A e)).2
      ((quasiIso_extendMap_iff α_A e).2 hqiA)
  have : IsIso (DerivedCategory.Q.map (extendMap α_B e)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ (extendMap α_B e)).2
      ((quasiIso_extendMap_iff α_B e).2 hqiB)
  have : IsIso (DerivedCategory.Q.map (extendMap φ e)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ (extendMap φ e)).2
      ((quasiIso_extendMap_iff φ e).2 inferInstance)
  obtain ⟨f_ext, hf_ext⟩ := CochainComplex.IsKProjective.Q_map_surjective
    (P.extend e) (Q.extend e)
    (DerivedCategory.Q.map (extendMap α_A e) ≫ DerivedCategory.Q.map (extendMap φ e) ≫
      inv (DerivedCategory.Q.map (extendMap α_B e)))
  obtain ⟨f, rfl⟩ := (e.extendFunctor (ModuleCat.{v} R)).map_surjective f_ext
  change DerivedCategory.Q.map (extendMap f e) = _ at hf_ext
  have hcomm_Q : DerivedCategory.Q.map (extendMap (f ≫ α_B) e) =
      DerivedCategory.Q.map (extendMap (α_A ≫ φ) e) := by
    rw [extendMap_comp, extendMap_comp, Functor.map_comp, Functor.map_comp, hf_ext]
    simp
  have hcomm_Qh :
      DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map (extendMap (f ≫ α_B) e)) =
        DerivedCategory.Qh.map
          ((HomotopyCategory.quotient _ _).map (extendMap (α_A ≫ φ) e)) := by
    have h1 := DerivedCategory.quotientCompQhIso_hom_naturality (extendMap (f ≫ α_B) e)
    have h2 := DerivedCategory.quotientCompQhIso_hom_naturality (extendMap (α_A ≫ φ) e)
    simp only [Functor.comp_obj] at h1 h2
    rw [← cancel_mono ((DerivedCategory.quotientCompQhIso _).hom.app _), h1, h2, hcomm_Q]
  have hcomm_quot := (CochainComplex.IsKProjective.Qh_map_bijective (P.extend e) _).injective
    hcomm_Qh
  have hhom_comm : Nonempty (Homotopy (f ≫ α_B) (α_A ≫ φ)) :=
    ⟨.ofExtend (HomotopyCategory.homotopyOfEq _ _ hcomm_quot)⟩
  have : IsIso (DerivedCategory.Q.map (extendMap f e)) := by
    rw [hf_ext]
    infer_instance
  have hqi_f_ext : QuasiIso (extendMap f e) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ (extendMap f e)).1 inferInstance
  have hqi_f : QuasiIso f := (quasiIso_extendMap_iff f e).1 hqi_f_ext
  have hP : ∀ n, Projective (P.X n) := projResComplex_projective A
  have hQ : ∀ n, Projective (Q.X n) := projResComplex_projective B
  obtain ⟨heq, rfl⟩ := (ChainComplex.quasiIso_iff_of_projective f).1 hqi_f
  exact ⟨P, Q, α_A, α_B, heq.hom, heq.inv, hP, hQ, hqiA, hqiB,
    fun n ↦ (projResFrame_cycles_surj A n).2,
    fun n ↦ (projResFrame_cycles_surj B n).2,
    ⟨heq.homotopyHomInvId⟩, ⟨heq.homotopyInvHomId⟩, hhom_comm⟩

end ProjectiveResolution

end ChainComplex

/-! ### 3. Pointed path components `KanComplex.π 0` and connected components `π₀` -/

namespace SSet.KanComplex.π

section PiZeroEquiv

variable {X : SSet.{v}} (x₀ : X _⦋0⦌)

private lemma π₀_mk_equiv₀_eq_of_homotopy {p q : X.PtSimplex 0 x₀} (h : p.Homotopy q) :
    SSet.π₀.mk (PtSimplex.equiv₀ x₀ p) = SSet.π₀.mk (PtSimplex.equiv₀ x₀ q) := by
  let H : SSet.Homotopy p.map q.map := Homotopy.mk' h.h h.h₀ h.h₁
  have hmap := congrFun H.mapπ₀_eq (SSet.π₀.mk (SSet.yonedaEquiv (𝟙 Δ[0])))
  rw [mapπ₀_mk, mapπ₀_mk] at hmap
  have hp : p.map.app _ (SSet.yonedaEquiv (𝟙 Δ[0])) = PtSimplex.equiv₀ x₀ p := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, PtSimplex.equiv₀_apply]
  have hq : q.map.app _ (SSet.yonedaEquiv (𝟙 Δ[0])) = PtSimplex.equiv₀ x₀ q := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, PtSimplex.equiv₀_apply]
  rwa [hp, hq] at hmap

/-- For any simplicial set `X` and base vertex `x₀ : X _⦋0⦌`, the pointed degree-zero homotopy
set `SSet.KanComplex.π 0 X x₀` is canonically in bijection with the connected components
`SSet.π₀ X` because `∂Δ[0] = ⊥`. -/
noncomputable def equivPiZero : KanComplex.π 0 X x₀ ≃ SSet.π₀ X where
  toFun := KanComplex.π.lift (fun p ↦ SSet.π₀.mk (PtSimplex.equiv₀ x₀ p))
    (fun _ _ h ↦ π₀_mk_equiv₀_eq_of_homotopy x₀ h)
  invFun := SSet.π₀.lift (fun x ↦ KanComplex.π.mk ((PtSimplex.equiv₀ x₀).symm x))
    (fun x y e ↦ KanComplex.π.mk_eq_mk_of_homotopy
      (PtSimplex.RelStruct₀.homotopy
        ((PtSimplex.RelStruct₀.equiv₀
          (f := (PtSimplex.equiv₀ x₀).symm y)
          (g := (PtSimplex.equiv₀ x₀).symm x)).symm
          (Edge.mk e.edge
            (e.src_eq.trans ((PtSimplex.equiv₀ x₀).apply_symm_apply x).symm)
            (e.tgt_eq.trans ((PtSimplex.equiv₀ x₀).apply_symm_apply y).symm)))))
  left_inv a := by
    induction a with | mk p =>
      rw [KanComplex.π.lift_mk, SSet.π₀.lift_mk, Equiv.symm_apply_apply]
  right_inv c := by
    induction c with | mk x =>
      rw [SSet.π₀.lift_mk, KanComplex.π.lift_mk, Equiv.apply_symm_apply]

/-- Evaluates `equivPiZero x₀` on the homotopy class `KanComplex.π.mk p` of a `0`-simplex. -/
@[simp, grind =]
lemma equivPiZero_mk (p : X.PtSimplex 0 x₀) :
    equivPiZero x₀ (KanComplex.π.mk p) = SSet.π₀.mk (PtSimplex.equiv₀ x₀ p) :=
  KanComplex.π.lift_mk _ _ p

/-- Evaluates `(equivPiZero x₀).symm` on the connected component `SSet.π₀.mk x` of a vertex `x`. -/
@[simp, grind =]
lemma equivPiZero_symm_mk (x : X _⦋0⦌) :
    (equivPiZero x₀).symm (SSet.π₀.mk x) =
      KanComplex.π.mk ((PtSimplex.equiv₀ x₀).symm x) := by
  refine (Equiv.symm_apply_eq _).2 ?_
  rw [equivPiZero_mk, Equiv.apply_symm_apply]

/-- The bijection `SSet.KanComplex.π.equivPiZero` intertwines `SSet.KanComplex.π.map` with
`SSet.mapπ₀` for every morphism of simplicial sets `f : X ⟶ Y` sending `x₀` to `y₀`. -/
lemma equivPiZero_map {Y : SSet.{v}} {y₀ : Y _⦋0⦌} (f : X ⟶ Y) (hy₀ : f.app _ x₀ = y₀)
    (a : KanComplex.π 0 X x₀) :
    equivPiZero y₀ (KanComplex.π.map f hy₀ a) = SSet.mapπ₀ f (equivPiZero x₀ a) := by
  induction a with | mk p =>
    rw [KanComplex.π.map_mk, equivPiZero_mk, equivPiZero_mk, mapπ₀_mk,
      PtSimplex.equiv₀_apply, PtSimplex.equiv₀_apply, RelativeMorphism.comp_map,
      SSet.yonedaEquiv_comp, RelativeMorphism.ofSimplex₀_map]

end PiZeroEquiv

end SSet.KanComplex.π

/-! ### 4. Levelwise operations and pointed homotopy invariance on simplicial modules -/

namespace CategoryTheory.SimplicialObject

section SimplicialModuleHomotopy

variable {R : Type*} [Ring R]

private noncomputable def ssetAdd {G : SimplicialObject (ModuleCat.{v} R)} {Y : SSet.{v}}
    (f g : Y ⟶ G ⋙ forget (ModuleCat.{v} R)) :
    Y ⟶ G ⋙ forget (ModuleCat.{v} R) where
  app m := TypeCat.ofHom fun y ↦ (f.app m y : G.obj m) + (g.app m y : G.obj m)
  naturality m n φ := by
    ext y
    exact ((NatTrans.naturality_apply f φ y).symm ▸
      (NatTrans.naturality_apply g φ y).symm ▸
      (map_add (G.map φ).hom (f.app m y) (g.app m y)).symm :
      (f.app n (Y.map φ y) : G.obj n) + (g.app n (Y.map φ y) : G.obj n) =
        (G.map φ).hom ((f.app m y : G.obj m) + (g.app m y : G.obj m)))

private noncomputable def ssetSub {G : SimplicialObject (ModuleCat.{v} R)} {Y : SSet.{v}}
    (f g : Y ⟶ G ⋙ forget (ModuleCat.{v} R)) :
    Y ⟶ G ⋙ forget (ModuleCat.{v} R) where
  app m := TypeCat.ofHom fun y ↦ (f.app m y : G.obj m) - (g.app m y : G.obj m)
  naturality m n φ := by
    ext y
    exact ((NatTrans.naturality_apply f φ y).symm ▸
      (NatTrans.naturality_apply g φ y).symm ▸
      (map_sub (G.map φ).hom (f.app m y) (g.app m y)).symm :
      (f.app n (Y.map φ y) : G.obj n) - (g.app n (Y.map φ y) : G.obj n) =
        (G.map φ).hom ((f.app m y : G.obj m) - (g.app m y : G.obj m)))

private lemma comp_ssetAdd {G : SimplicialObject (ModuleCat.{v} R)} {Y Z : SSet.{v}}
    (h : Z ⟶ Y) (f g : Y ⟶ G ⋙ forget (ModuleCat.{v} R)) :
    h ≫ ssetAdd f g = ssetAdd (h ≫ f) (h ≫ g) := rfl

private lemma comp_ssetSub {G : SimplicialObject (ModuleCat.{v} R)} {Y Z : SSet.{v}}
    (h : Z ⟶ Y) (f g : Y ⟶ G ⋙ forget (ModuleCat.{v} R)) :
    h ≫ ssetSub f g = ssetSub (h ≫ f) (h ≫ g) := rfl

private lemma ssetConst_zero_app {G : SimplicialObject (ModuleCat.{v} R)} {Y : SSet.{v}}
    (m : SimplexCategoryᵒᵖ) (y : Y.obj m) :
    ((SSet.const (0 : G _⦋0⦌) : Y ⟶ G ⋙ forget (ModuleCat.{v} R)).app m y :
      G.obj m) = 0 := by
  change (G.map (SimplexCategory.const m.unop ⦋0⦌ 0).op).hom 0 = 0
  exact map_zero _

private lemma ssetSub_self {G : SimplicialObject (ModuleCat.{v} R)} {Y : SSet.{v}}
    (f : Y ⟶ G ⋙ forget (ModuleCat.{v} R)) :
    ssetSub f f = SSet.const (0 : G _⦋0⦌) := by
  ext m y
  exact (sub_self (f.app m y : G.obj m)).trans (ssetConst_zero_app m y).symm

private lemma ssetAdd_ssetSub_cancel {G : SimplicialObject (ModuleCat.{v} R)} {Y : SSet.{v}}
    (f g : Y ⟶ G ⋙ forget (ModuleCat.{v} R)) :
    ssetAdd g (ssetSub f g) = f := by
  ext m y
  exact add_sub_cancel (g.app m y : G.obj m) (f.app m y : G.obj m)

private lemma ssetAdd_const_zero {G : SimplicialObject (ModuleCat.{v} R)} {Y : SSet.{v}}
    (f : Y ⟶ G ⋙ forget (ModuleCat.{v} R)) :
    ssetAdd f (SSet.const (0 : G _⦋0⦌)) = f := by
  ext m y
  exact (congrArg ((f.app m y : G.obj m) + ·) (ssetConst_zero_app m y)).trans
    (add_zero (f.app m y : G.obj m))

private lemma ssetSub_const_zero {G : SimplicialObject (ModuleCat.{v} R)} {Y : SSet.{v}}
    (f : Y ⟶ G ⋙ forget (ModuleCat.{v} R)) :
    ssetSub f (SSet.const (0 : G _⦋0⦌)) = f := by
  ext m y
  exact (congrArg ((f.app m y : G.obj m) - ·) (ssetConst_zero_app m y)).trans
    (sub_zero (f.app m y : G.obj m))

/-- Any free simplicial homotopy `H : SSet.Homotopy u₀ u₁` into the underlying simplicial set
of a simplicial `R`-module `G` between morphisms `u₀` and `u₁` sending a base vertex
`x₀ : X _⦋0⦌` to `0 : G _⦋0⦌` induces equal maps on positive homotopy groups
`SSet.KanComplex.π (n + 1) X x₀`. -/
theorem kanComplex_π_map_eq_of_homotopy
    (G : SimplicialObject (ModuleCat.{v} R)) {X : SSet.{v}} {x₀ : X _⦋0⦌}
    {u₀ u₁ : X ⟶ G ⋙ forget (ModuleCat.{v} R)}
    (hu₀ : u₀.app _ x₀ = (0 : G _⦋0⦌)) (hu₁ : u₁.app _ x₀ = (0 : G _⦋0⦌))
    (H : SSet.Homotopy u₀ u₁) (n : ℕ) (a : SSet.KanComplex.π (n + 1) X x₀) :
    SSet.KanComplex.π.map u₀ hu₀ a = SSet.KanComplex.π.map u₁ hu₁ a := by
  induction a with | mk p =>
  rw [SSet.KanComplex.π.map_mk, SSet.KanComplex.π.map_mk]
  let h' : X ⊗ Δ[1] ⟶ G ⋙ forget (ModuleCat.{v} R) :=
    ssetSub H.h (SSet.const x₀ ▷ Δ[1] ≫ H.h)
  have h'_zero : ι₀ ≫ h' = u₀ := by
    rw [comp_ssetSub, H.h₀, ι₀_comp_assoc, H.h₀, const_comp, hu₀, ssetSub_const_zero]
  have h'_one : ι₁ ≫ h' = u₁ := by
    rw [comp_ssetSub, H.h₁, ι₁_comp_assoc, H.h₁, const_comp, hu₁, ssetSub_const_zero]
  exact SSet.KanComplex.π.mk_eq_mk_of_homotopy
    { h := p.map ▷ Δ[1] ≫ h'
      h₀ := by rw [ι₀_comp_assoc, h'_zero]; rfl
      h₁ := by rw [ι₁_comp_assoc, h'_one]; rfl
      rel := by
        rw [Subcomplex.ofSimplex_ι, comp_const, comp_const, ← Category.assoc,
          ← comp_whiskerRight, p.comm, Subcomplex.ofSimplex_ι, comp_const]
        change SSet.const x₀ ▷ Δ[1] ≫ ssetSub H.h (SSet.const x₀ ▷ Δ[1] ≫ H.h) = _
        rw [comp_ssetSub, ← Category.assoc, ← comp_whiskerRight, comp_const]
        exact ssetSub_self _ }

end SimplicialModuleHomotopy

end CategoryTheory.SimplicialObject

/-! ### 5. Trivial Kan fibrations and quasi-isomorphism reflection for `Γ` -/

namespace ChainComplex

section DoldKanHomotopyInvariance

variable {R : Type*} [Ring R]

private lemma doldKanΓ_surjective {P A : ChainComplex (ModuleCat.{v} R) ℕ} (α : P ⟶ A)
    (hα : ∀ n : ℕ, Function.Surjective (α.f n).hom) (k : ℕ) :
    Function.Surjective (((Idempotents.DoldKan.Γ.map α).app (op ⦋k⦌)).hom) := by
  have hEpi : Epi α := HomologicalComplex.epi_of_epi_f α
    (fun n ↦ (ModuleCat.epi_iff_surjective _).2 (hα n))
  let E := (Idempotents.DoldKan.equivalence (C := ModuleCat.{v} R)).inverse
  let ev := (evaluation SimplexCategoryᵒᵖ (ModuleCat.{v} R)).obj (op ⦋k⦌)
  have : Epi (E.map α) := inferInstance
  have : Epi (ev.map (E.map α)) := inferInstance
  exact (ModuleCat.epi_iff_surjective _).1 this

private lemma lift_to_kernel_doldKanΓ {P A : ChainComplex (ModuleCat.{v} R) ℕ} (α : P ⟶ A)
    (hα : ∀ n : ℕ, Function.Surjective (α.f n).hom) {Y : SSet.{v}}
    (u : Y ⟶ Idempotents.DoldKan.Γ.obj P ⋙ forget (ModuleCat.{v} R))
    (hu : ∀ (m : SimplexCategoryᵒᵖ) (y : Y.obj m),
      ((Idempotents.DoldKan.Γ.map α).app m) (u.app m y) = 0) :
    ∃ v : Y ⟶ Idempotents.DoldKan.Γ.obj (Limits.kernel α) ⋙ forget (ModuleCat.{v} R),
      v ≫ Functor.whiskerRight (Idempotents.DoldKan.Γ.map (Limits.kernel.ι α))
        (forget (ModuleCat.{v} R)) = u := by
  have hEpi : Epi α := HomologicalComplex.epi_of_epi_f α
    (fun n ↦ (ModuleCat.epi_iff_surjective _).2 (hα n))
  let S := ShortComplex.mk (Limits.kernel.ι α) α (Limits.kernel.condition α)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_f_is_kernel S (Limits.kernelIsKernel α)) inferInstance hEpi
  let E := (Idempotents.DoldKan.equivalence (C := ModuleCat.{v} R)).inverse
  have hSE : (S.map E).ShortExact := hS.map_of_exact E
  let ιM := Limits.kernel.ι α
  let GM := Idempotents.DoldKan.Γ.obj (Limits.kernel α)
  let GP := Idempotents.DoldKan.Γ.obj P
  have hMonoΓ (m : SimplexCategoryᵒᵖ) :
      Function.Injective ((Idempotents.DoldKan.Γ.map ιM).app m).hom := by
    have : Mono (E.map ιM) := inferInstance
    have : Mono ((E.map ιM).app m) := inferInstance
    exact (ModuleCat.mono_iff_injective _).1 this
  have hex_m (m : SimplexCategoryᵒᵖ) (y : Y.obj m) :
      ∃ w : GM.obj m, ((Idempotents.DoldKan.Γ.map ιM).app m) w = u.app m y := by
    let ev := (evaluation SimplexCategoryᵒᵖ (ModuleCat.{v} R)).obj m
    have hSev : ((S.map E).map ev).ShortExact := hSE.map_of_exact ev
    exact (ShortComplex.moduleCat_exact_iff _).1 hSev.exact (u.app m y) (hu m y)
  let v : Y ⟶ GM ⋙ forget (ModuleCat.{v} R) :=
    { app m := TypeCat.ofHom fun y ↦ (hex_m m y).choose
      naturality m n φ := by
        ext y
        apply hMonoΓ n
        have hm := (hex_m m y).choose_spec
        have hn := (hex_m n (Y.map φ y)).choose_spec
        have hu_nat : u.app n (Y.map φ y) = (GP.map φ) (u.app m y) :=
          NatTrans.naturality_apply u φ y
        have hnat := ConcreteCategory.congr_hom
          ((Idempotents.DoldKan.Γ.map ιM).naturality φ) ((hex_m m y).choose)
        exact hn.trans (hu_nat.trans ((congrArg (GP.map φ) hm.symm).trans hnat.symm)) }
  refine ⟨v, ?_⟩
  ext m y
  exact (hex_m m y).choose_spec

private lemma kernel_acyclic {P A : ChainComplex (ModuleCat.{v} R) ℕ} (α : P ⟶ A) [QuasiIso α]
    (hα : ∀ n : ℕ, Function.Surjective (α.f n).hom) :
    ∀ n : ℕ, IsZero ((Limits.kernel α).homology n) := by
  have hEpi : Epi α := HomologicalComplex.epi_of_epi_f α
    (fun n ↦ (ModuleCat.epi_iff_surjective _).2 (hα n))
  let S := ShortComplex.mk (Limits.kernel.ι α) α (Limits.kernel.condition α)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_f_is_kernel S (Limits.kernelIsKernel α)) inferInstance hEpi
  intro n
  rw [← exactAt_iff_isZero_homology]
  exact hS.acyclic_X₁ inferInstance n

private lemma horn_le_boundary (n : ℕ) (i : Fin (n + 1)) :
    (Λ[n, i] : (Δ[n] : SSet.{v}).Subcomplex) ≤ ∂Δ[n] := by
  rw [horn_eq_iSup]
  exact iSup_le fun j ↦ face_singleton_compl_le_boundary j.1

private lemma horn_ι_homOfLE_boundary {n : ℕ} (i j : Fin (n + 2)) (hj : j ≠ i) :
    horn.ι i j hj ≫ Subcomplex.homOfLE (horn_le_boundary (n + 1) i) = boundary.ι j := by
  rw [← cancel_mono ∂Δ[n + 1].ι, Category.assoc,
    Subcomplex.homOfLE_ι, horn.ι_ι, boundary.ι_ι]

private lemma boundary_δ_comp_ι_zero {m : ℕ} (k : Fin (m + 2)) :
    stdSimplex.{v}.δ k ≫ boundary.ι (0 : Fin (m + 3)) =
      stdSimplex.δ 0 ≫ boundary.ι k.succ := by
  rw [← cancel_mono ∂Δ[m + 2].ι, Category.assoc, Category.assoc,
    boundary.ι_ι, boundary.ι_ι, stdSimplex.δ_comp_δ (Fin.zero_le k), Fin.castSucc_zero]

private def zeroFacePtSimplex {G : SimplicialObject (ModuleCat.{v} R)} {m : ℕ}
    (v' : (∂Δ[m + 2] : SSet.{v}) ⟶ G ⋙ forget (ModuleCat.{v} R))
    (hv' : ∀ (j : Fin (m + 3)), j ≠ 0 → boundary.ι j ≫ v' = SSet.const (0 : G _⦋0⦌)) :
    SSet.PtSimplex (G ⋙ forget (ModuleCat.{v} R)) (m + 1) (0 : G _⦋0⦌) where
  map := boundary.ι 0 ≫ v'
  comm := by
    apply boundary.hom_ext
    intro k
    rw [boundary.ι_ι_assoc, Subcomplex.ofSimplex_ι, comp_const, comp_const, ← Category.assoc,
      boundary_δ_comp_ι_zero k, Category.assoc, hv' k.succ (Fin.succ_ne_zero k), comp_const]

private lemma extend_sphere_doldKanΓ_of_acyclic {M : ChainComplex (ModuleCat.{v} R) ℕ}
    (hM : ∀ n : ℕ, IsZero (M.homology n)) (r : ℕ)
    (v : (∂Δ[r + 1] : SSet.{v}) ⟶ Idempotents.DoldKan.Γ.obj M ⋙ forget (ModuleCat.{v} R)) :
    ∃ x : Δ[r + 1] ⟶ Idempotents.DoldKan.Γ.obj M ⋙ forget (ModuleCat.{v} R),
      ∂Δ[r + 1].ι ≫ x = v := by
  let GM := Idempotents.DoldKan.Γ.obj M
  cases r with
  | zero =>
    have hzero_hom : ∀ c : M.homology 0, c = 0 := fun c ↦
      ConcreteCategory.congr_hom ((hM 0).eq_of_tgt (𝟙 (M.homology 0)) 0) c
    have hπ₀ : SSet.π₀.mk (SSet.yonedaEquiv (boundary.ι 1 ≫ v)) =
        SSet.π₀.mk (SSet.yonedaEquiv (boundary.ι 0 ≫ v)) := by
      let e₀ : SSet.π₀ (GM ⋙ forget (ModuleCat.{v} R)) ≃ M.homology 0 :=
        (KanComplex.π.equivPiZero (X := GM ⋙ forget (ModuleCat.{v} R))
          (0 : GM _⦋0⦌)).symm.trans M.doldKanPiZeroEquivHomology
      exact e₀.injective ((hzero_hom _).trans (hzero_hom _).symm)
    obtain ⟨e⟩ := (SSet.π₀.mk_eq_mk_iff_nonempty_edge _ _).1 hπ₀
    refine ⟨SSet.yonedaEquiv.symm e.edge, ?_⟩
    apply boundary.hom_ext
    intro i
    rw [boundary.ι_ι_assoc]
    obtain rfl | rfl := Fin.exists_fin_two.mp ⟨i, rfl⟩
    · exact SimplicialObject.δ_comp_yonedaEquiv_symm_eq GM e.tgt_eq
    · exact SimplicialObject.δ_comp_yonedaEquiv_symm_eq GM e.src_eq
  | succ m =>
    obtain ⟨w, hw⟩ := SSet.KanComplex.hornFilling
      (Subcomplex.homOfLE (horn_le_boundary (m + 2) 0) ≫ v)
    let v' := SimplicialObject.ssetSub v (∂Δ[m + 2].ι ≫ w)
    have hv'_ne : ∀ (j : Fin (m + 3)), j ≠ 0 →
        boundary.ι j ≫ v' = SSet.const (0 : GM _⦋0⦌) := by
      intro j hj
      have h1 : boundary.ι j ≫ ∂Δ[m + 2].ι ≫ w = boundary.ι j ≫ v := by
        calc boundary.ι j ≫ ∂Δ[m + 2].ι ≫ w
            = stdSimplex.δ j ≫ w := by rw [boundary.ι_ι_assoc]
          _ = horn.ι 0 j hj ≫ Λ[m + 2, 0].ι ≫ w := by rw [horn.ι_ι_assoc]
          _ = horn.ι 0 j hj ≫
                Subcomplex.homOfLE (horn_le_boundary (m + 2) 0) ≫ v := by rw [← hw]
          _ = boundary.ι j ≫ v := by rw [← Category.assoc, horn_ι_homOfLE_boundary]
      change boundary.ι j ≫ SimplicialObject.ssetSub v (∂Δ[m + 2].ι ≫ w) = _
      rw [SimplicialObject.comp_ssetSub, h1, SimplicialObject.ssetSub_self]
    let p₀ := zeroFacePtSimplex v' hv'_ne
    have hzero_hom : ∀ c : M.homology (m + 1), c = 0 := fun c ↦
      ConcreteCategory.congr_hom ((hM (m + 1)).eq_of_tgt (𝟙 (M.homology (m + 1))) 0) c
    have hp₀_one : KanComplex.π.mk p₀ = 1 := by
      apply Additive.ofMul.injective
      apply (M.doldKanPiAddEquivHomology m).injective
      have h1 := ChainComplex.doldKanPiAddEquivHomology_map (0 : M ⟶ M) m 1
      erw [SSet.KanComplex.π.map_one] at h1
      exact (hzero_hom _).trans ((by simpa using h1 :
        M.doldKanPiAddEquivHomology m (.ofMul 1) = 0)).symm
    obtain ⟨rel⟩ := (KanComplex.π.mk_eq_one_iff p₀).1 hp₀_one
    refine ⟨SimplicialObject.ssetAdd w rel.map, ?_⟩
    apply boundary.hom_ext
    intro j
    rw [boundary.ι_ι_assoc, SimplicialObject.comp_ssetAdd]
    rcases eq_or_ne j 0 with rfl | hj
    · have h0 : stdSimplex.δ (0 : Fin (m + 3)) ≫ rel.map = boundary.ι 0 ≫ v' :=
        rel.δ_castSucc_map
      rw [h0, SimplicialObject.comp_ssetSub, boundary.ι_ι_assoc,
        SimplicialObject.ssetAdd_ssetSub_cancel]
    · obtain ⟨k, rfl⟩ := j.eq_succ_of_ne_zero hj
      have hk : stdSimplex.δ k.succ ≫ rel.map = SSet.const (0 : GM _⦋0⦌) := by
        cases k using Fin.cases with
        | zero => exact rel.δ_succ_map
        | succ l => exact rel.δ_map_of_gt l.succ.succ (by simp [Fin.lt_def])
      have hwj : stdSimplex.δ k.succ ≫ w = boundary.ι k.succ ≫ v := by
        calc stdSimplex.δ k.succ ≫ w
            = horn.ι 0 k.succ (Fin.succ_ne_zero k) ≫ Λ[m + 2, 0].ι ≫ w := by
                rw [horn.ι_ι_assoc]
          _ = horn.ι 0 k.succ (Fin.succ_ne_zero k) ≫
                Subcomplex.homOfLE (horn_le_boundary (m + 2) 0) ≫ v := by rw [← hw]
          _ = boundary.ι k.succ ≫ v := by rw [← Category.assoc, horn_ι_homOfLE_boundary]
      rw [hk, hwj, SimplicialObject.ssetAdd_const_zero]

/-- For every degreewise surjective quasi-isomorphism `α : P ⟶ A` in
`ChainComplex (ModuleCat R) ℕ`, the underlying simplicial map of `Idempotents.DoldKan.Γ.map α`
has the right lifting property with respect to all monomorphisms of simplicial sets. -/
theorem rlp_monomorphisms_doldKanΓ_of_surjective_quasiIso
    {P A : ChainComplex (ModuleCat.{v} R) ℕ} (α : P ⟶ A) [QuasiIso α]
    (hα : ∀ n : ℕ, Function.Surjective (α.f n).hom) :
    (MorphismProperty.monomorphisms SSet.{v}).rlp
      (Functor.whiskerRight (Idempotents.DoldKan.Γ.map α) (forget (ModuleCat.{v} R))) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨k⟩
  refine ⟨fun {u b} sq ↦ ?_⟩
  let GP := Idempotents.DoldKan.Γ.obj P
  let αΓ := Functor.whiskerRight (Idempotents.DoldKan.Γ.map α) (forget (ModuleCat.{v} R))
  let ιΓ := Functor.whiskerRight (Idempotents.DoldKan.Γ.map (Limits.kernel.ι α))
    (forget (ModuleCat.{v} R))
  cases k with
  | zero =>
    obtain ⟨z, hz⟩ := doldKanΓ_surjective α hα 0 (SSet.yonedaEquiv b)
    refine ⟨⟨{
      l := SSet.yonedaEquiv.symm z
      fac_left := boundary.hom_ext₀
      fac_right := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact hz }⟩⟩
  | succ r =>
    obtain ⟨z, hz⟩ := doldKanΓ_surjective α hα (r + 1) (SSet.yonedaEquiv b)
    let zMap : Δ[r + 1] ⟶ GP ⋙ forget (ModuleCat.{v} R) := SSet.yonedaEquiv.symm z
    have hzMap : zMap ≫ αΓ = b := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hz
    let uDiff := SimplicialObject.ssetSub u (∂Δ[r + 1].ι ≫ zMap)
    have huDiff_kill (m : SimplexCategoryᵒᵖ) (y : (∂Δ[r + 1] : SSet.{v}).obj m) :
        ((Idempotents.DoldKan.Γ.map α).app m) (uDiff.app m y) = 0 := by
      change ((Idempotents.DoldKan.Γ.map α).app m).hom
        ((u.app m y : GP.obj m) - ((∂Δ[r + 1].ι ≫ zMap).app m y : GP.obj m)) = 0
      rw [map_sub, sub_eq_zero]
      have h1 : ((Idempotents.DoldKan.Γ.map α).app m).hom (u.app m y) =
          (u ≫ αΓ).app m y := rfl
      have h2 : ((Idempotents.DoldKan.Γ.map α).app m).hom ((∂Δ[r + 1].ι ≫ zMap).app m y) =
          (∂Δ[r + 1].ι ≫ zMap ≫ αΓ).app m y := rfl
      rw [h1, h2, hzMap, sq.w]
    obtain ⟨v, hv⟩ := lift_to_kernel_doldKanΓ α hα uDiff huDiff_kill
    obtain ⟨x, hx⟩ := extend_sphere_doldKanΓ_of_acyclic (kernel_acyclic α hα) r v
    refine ⟨⟨{
      l := SimplicialObject.ssetAdd zMap (x ≫ ιΓ)
      fac_left := by
        rw [SimplicialObject.comp_ssetAdd, ← Category.assoc, hx, hv,
          SimplicialObject.ssetAdd_ssetSub_cancel]
      fac_right := by
        ext m y
        change ((Idempotents.DoldKan.Γ.map α).app m).hom
          ((zMap.app m y : GP.obj m) + ((x ≫ ιΓ).app m y : GP.obj m)) = b.app m y
        rw [map_add]
        let E := (Idempotents.DoldKan.equivalence (C := ModuleCat.{v} R)).inverse
        have hcomp : ((Idempotents.DoldKan.Γ.map α).app m).hom ((x ≫ ιΓ).app m y) = 0 := by
          change ((E.map (Limits.kernel.ι α) ≫ E.map α).app m).hom (x.app m y) = 0
          rw [← E.map_comp, Limits.kernel.condition, E.map_zero]
          rfl
        rw [hcomp, add_zero]
        exact congr(($hzMap).app m y) }⟩⟩

/-- For every degreewise surjective quasi-isomorphism `α : P ⟶ A` in
`ChainComplex (ModuleCat R) ℕ`, the underlying simplicial map of `Idempotents.DoldKan.Γ.map α`
admits a section `g` such that `Γ(α) ≫ g` is simplicially homotopic to the identity. -/
theorem exists_homotopy_inverse_doldKanΓ_of_surjective_quasiIso
    {P A : ChainComplex (ModuleCat.{v} R) ℕ} (α : P ⟶ A) [QuasiIso α]
    (hα : ∀ n : ℕ, Function.Surjective (α.f n).hom) :
    ∃ g : Idempotents.DoldKan.Γ.obj A ⋙ forget (ModuleCat.{v} R) ⟶
        Idempotents.DoldKan.Γ.obj P ⋙ forget (ModuleCat.{v} R),
      g ≫ Functor.whiskerRight
          (Idempotents.DoldKan.Γ.map α) (forget (ModuleCat.{v} R)) = 𝟙 _ ∧
      Nonempty (SSet.Homotopy
        (Functor.whiskerRight (Idempotents.DoldKan.Γ.map α) (forget (ModuleCat.{v} R)) ≫ g)
        (𝟙 _)) := by
  have hrlp := rlp_monomorphisms_doldKanΓ_of_surjective_quasiIso α hα
  have := SSet.isSplitEpi_of_rlp_monomorphisms hrlp
  let sh := SSet.Shrinking.ofRLP hrlp (section_ _) (IsSplitEpi.id _)
  exact ⟨sh.section_, sh.section_comp, ⟨sh.homotopy⟩⟩

/-- If a chain morphism `f : A ⟶ B` in `ChainComplex (ModuleCat R) ℕ` induces a morphism on
underlying Dold–Kan simplicial sets admitting a two-sided simplicial homotopy inverse, then `f` is
a quasi-isomorphism. -/
theorem quasiIso_of_exists_homotopy_inverse_doldKanΓ
    {A B : ChainComplex (ModuleCat.{v} R) ℕ} (f : A ⟶ B)
    (h : ∃ g : Idempotents.DoldKan.Γ.obj B ⋙ forget (ModuleCat.{v} R) ⟶
          Idempotents.DoldKan.Γ.obj A ⋙ forget (ModuleCat.{v} R),
        Nonempty (SSet.Homotopy
          (Functor.whiskerRight (Idempotents.DoldKan.Γ.map f) (forget (ModuleCat.{v} R)) ≫ g)
          (𝟙 _)) ∧
        Nonempty (SSet.Homotopy
          (g ≫ Functor.whiskerRight (Idempotents.DoldKan.Γ.map f) (forget (ModuleCat.{v} R)))
          (𝟙 _))) :
    QuasiIso f := by
  obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := h
  let GA := Idempotents.DoldKan.Γ.obj A
  let GB := Idempotents.DoldKan.Γ.obj B
  let fΓ : GA ⋙ forget (ModuleCat.{v} R) ⟶ GB ⋙ forget (ModuleCat.{v} R) :=
    Functor.whiskerRight (Idempotents.DoldKan.Γ.map f) (forget (ModuleCat.{v} R))
  have hfΓ₀ : fΓ.app _ (0 : GA _⦋0⦌) = (0 : GB _⦋0⦌) :=
    map_zero ((Idempotents.DoldKan.Γ.map f).app _).hom
  rw [quasiIso_iff]
  intro k
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  cases k with
  | zero =>
    have hbij_π₀ : Function.Bijective (SSet.mapπ₀ fΓ) :=
      Function.bijective_iff_has_inverse.2 ⟨SSet.mapπ₀ g,
        fun c ↦ by rw [← mapπ₀_comp_apply, H₁.mapπ₀_eq, mapπ₀_id_apply],
        fun c ↦ by rw [← mapπ₀_comp_apply, H₂.mapπ₀_eq, mapπ₀_id_apply]⟩
    let eA := SSet.KanComplex.π.equivPiZero (X := GA ⋙ forget (ModuleCat.{v} R))
      (0 : GA _⦋0⦌)
    let eB := SSet.KanComplex.π.equivPiZero (X := GB ⋙ forget (ModuleCat.{v} R))
      (0 : GB _⦋0⦌)
    have heq_π : SSet.KanComplex.π.map (n := 0) fΓ hfΓ₀ =
        ⇑eB.symm ∘ SSet.mapπ₀ fΓ ∘ ⇑eA := by
      funext a
      apply eB.injective
      rw [Function.comp_apply, Function.comp_apply, eB.apply_symm_apply]
      exact SSet.KanComplex.π.equivPiZero_map (0 : GA _⦋0⦌) fΓ hfΓ₀ a
    have hbij_π : Function.Bijective (SSet.KanComplex.π.map (n := 0) fΓ hfΓ₀) := by
      rw [heq_π]
      exact eB.symm.bijective.comp (hbij_π₀.comp eA.bijective)
    have heq_hom : ⇑(ConcreteCategory.hom (homologyMap f 0)) =
        ⇑B.doldKanPiZeroEquivHomology ∘ SSet.KanComplex.π.map (n := 0) fΓ hfΓ₀ ∘
          ⇑A.doldKanPiZeroEquivHomology.symm := by
      funext x
      have hx := A.doldKanPiZeroEquivHomology.apply_symm_apply x
      set a := A.doldKanPiZeroEquivHomology.symm x
      change homologyMap f 0 x = B.doldKanPiZeroEquivHomology (SSet.KanComplex.π.map fΓ hfΓ₀ a)
      rw [← hx]
      exact (ChainComplex.doldKanPiZeroEquivHomology_map f a).symm
    rw [heq_hom]
    exact B.doldKanPiZeroEquivHomology.bijective.comp
      (hbij_π.comp A.doldKanPiZeroEquivHomology.symm.bijective)
  | succ n =>
    let g₀ : GA _⦋0⦌ := g.app _ (0 : GB _⦋0⦌)
    let g' : GB ⋙ forget (ModuleCat.{v} R) ⟶ GA ⋙ forget (ModuleCat.{v} R) :=
      SimplicialObject.ssetSub g (SSet.const g₀)
    have hg'₀ : g'.app _ (0 : GB _⦋0⦌) = (0 : GA _⦋0⦌) := by
      have hconst_id : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ :=
        Subsingleton.elim _ _
      have hc : ((SSet.const g₀ : GB ⋙ forget _ ⟶ GA ⋙ forget _).app (op ⦋0⦌)
          (0 : GB _⦋0⦌) : GA _⦋0⦌) = g₀ := by
        change (GA.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).hom g₀ = g₀
        rw [hconst_id, op_id, GA.map_id, ModuleCat.id_apply]
      exact (congrArg (g₀ - ·) hc).trans (sub_self g₀)
    let cH : (GB ⋙ forget (ModuleCat.{v} R)) ⊗ Δ[1] ⟶ GA ⋙ forget (ModuleCat.{v} R) :=
      (SSet.const (0 : GA _⦋0⦌) : GB ⋙ forget _ ⟶ GA ⋙ forget _) ▷ Δ[1] ≫ H₁.h
    have hcH₀ : ι₀ ≫ cH = SSet.const g₀ := by
      dsimp only [cH]
      rw [ι₀_comp_assoc, H₁.h₀, ← Category.assoc, const_comp, hfΓ₀, const_comp]
    have hcH₁ : ι₁ ≫ cH = SSet.const (0 : GA _⦋0⦌) := by
      dsimp only [cH]
      rw [ι₁_comp_assoc, H₁.h₁, Category.comp_id]
    let Hg : SSet.Homotopy g' g :=
      SSet.Homotopy.mk' (SimplicialObject.ssetSub (fst _ _ ≫ g) cH)
        (by rw [SimplicialObject.comp_ssetSub, ι₀_fst_assoc, hcH₀])
        (by rw [SimplicialObject.comp_ssetSub, ι₁_fst_assoc, hcH₁,
              SimplicialObject.ssetSub_const_zero])
    obtain ⟨H₁'⟩ := (Hg.precomp fΓ).nonempty_trans H₁
    obtain ⟨H₂'⟩ := (Hg.postcomp fΓ).nonempty_trans H₂
    have hbij_π : Function.Bijective (SSet.KanComplex.π.map (n := n + 1) fΓ hfΓ₀) := by
      refine Function.bijective_iff_has_inverse.2 ⟨SSet.KanComplex.π.map (n := n + 1) g' hg'₀,
        fun a ↦ ?_, fun b ↦ ?_⟩
      · rw [SSet.KanComplex.π.map_map,
          SimplicialObject.kanComplex_π_map_eq_of_homotopy GA _ (rfl) H₁' n a,
          SSet.KanComplex.π.map_id]
      · rw [SSet.KanComplex.π.map_map,
          SimplicialObject.kanComplex_π_map_eq_of_homotopy GB _ (rfl) H₂' n b,
          SSet.KanComplex.π.map_id]
    have hbij_add : Function.Bijective
        (Additive.ofMul ∘ SSet.KanComplex.π.map (n := n + 1) fΓ hfΓ₀ ∘ Additive.toMul) :=
      Additive.ofMul.bijective.comp (hbij_π.comp Additive.toMul.bijective)
    have heq_hom : ⇑(ConcreteCategory.hom (homologyMap f (n + 1))) =
        ⇑(B.doldKanPiAddEquivHomology n) ∘
          (Additive.ofMul ∘
            SSet.KanComplex.π.map (n := n + 1) fΓ hfΓ₀ ∘ Additive.toMul) ∘
          ⇑(A.doldKanPiAddEquivHomology n).symm := by
      funext x
      have hx := (A.doldKanPiAddEquivHomology n).apply_symm_apply x
      set a := (A.doldKanPiAddEquivHomology n).symm x
      change homologyMap f (n + 1) x =
        B.doldKanPiAddEquivHomology n
          (.ofMul (SSet.KanComplex.π.map fΓ hfΓ₀ a.toMul))
      rw [← hx]
      induction a using Additive.rec with | ofMul a =>
      exact (ChainComplex.doldKanPiAddEquivHomology_map f n a).symm
    rw [heq_hom]
    exact (B.doldKanPiAddEquivHomology n).bijective.comp
      (hbij_add.comp (A.doldKanPiAddEquivHomology n).symm.bijective)

end DoldKanHomotopyInvariance

/-! ### 6. Domain-authentic `[Nontrivial]` witnesses over `ℤ` -/

/-- The zero endomorphism on the single-degree `ℤ`-chain complex `ℤ[0]` is not a
quasi-isomorphism, witnessing non-tautology of `QuasiIso` and Dold–Kan homotopy invertibility. -/
theorem not_quasiIso_zero_single_int :
    let K := (HomologicalComplex.single (ModuleCat.{0} ℤ) (.down ℕ) 0).obj
      (ModuleCat.of ℤ ℤ)
    ¬ QuasiIso (0 : K ⟶ K) := by
  intro K h
  have hiso : IsIso (homologyMap (0 : K ⟶ K) 0) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).1 ((quasiIso_iff _).1 h 0)
  rw [homologyMap_zero] at hiso
  let e := singleObjHomologySelfIso (.down ℕ) 0 (ModuleCat.of ℤ ℤ)
  obtain ⟨x, hx⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 hiso).2 (e.inv (1 : ℤ))
  have hx0 : ((0 : K.homology 0 ⟶ K.homology 0) x : K.homology 0) = 0 := rfl
  rw [hx0] at hx
  exact (zero_ne_one (α := ℤ)) (by simpa using congrArg e.hom hx)

end ChainComplex

namespace CochainComplex

/-- The zero endomorphism on `ℤ` placed in cohomological degree `+1` induces a quasi-isomorphism
on `τ_{≤ 0}` while failing to be an isomorphism on `H¹`, witnessing sharpness of `d ≤ 0`. -/
theorem quasiIso_truncLE'Map_zero_single_pos_int :
    let K : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
      (HomologicalComplex.single (ModuleCat.{0} ℤ) (.up ℤ) 1).obj (ModuleCat.of ℤ ℤ)
    QuasiIso (HomologicalComplex.truncLE'Map (0 : K ⟶ K) ComplexShape.embeddingDownNat) ∧
      ¬ IsIso (HomologicalComplex.homologyMap (0 : K ⟶ K) 1) := by
  intro K
  refine ⟨(quasiIso_truncLE'Map_embeddingDownNat_iff (0 : K ⟶ K)).2 fun d hd ↦ ?_,
    fun hiso ↦ ?_⟩
  · have hzero : IsZero (K.homology d) :=
      (exactAt_iff_isZero_homology K d).1
        (exactAt_single_obj (.up ℤ) (1 : ℤ) (ModuleCat.of ℤ ℤ) d (by omega))
    rw [hzero.eq_of_src (homologyMap (0 : K ⟶ K) d) (𝟙 (K.homology d))]
    infer_instance
  · rw [homologyMap_zero] at hiso
    let e := singleObjHomologySelfIso (.up ℤ) (1 : ℤ) (ModuleCat.of ℤ ℤ)
    obtain ⟨x, hx⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 hiso).2 (e.inv (1 : ℤ))
    have hx0 : ((0 : K.homology 1 ⟶ K.homology 1) x : K.homology 1) = 0 := rfl
    rw [hx0] at hx
    exact (zero_ne_one (α := ℤ)) (by simpa using congrArg e.hom hx)

end CochainComplex
