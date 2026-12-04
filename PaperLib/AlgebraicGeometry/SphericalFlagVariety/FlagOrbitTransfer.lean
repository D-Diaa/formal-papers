/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.ChevalleyWeyl
public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovReduction
import TauCeti.Algebra.AlgebraicGroup.Chevalley.SimplyConnected
import TauCeti.Algebra.Lie.DirectSum
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.Weight.DirectSum
import TauCeti.LinearAlgebra.RootSystem.Inversions.Length
import TauCeti.LinearAlgebra.RootSystem.Inversions.StrongExchange
import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# Parabolic Lie-Stabilizer Characterization and Flag-Tuple Orbit Transfer

Under standard Lean axioms, results for flag spaces of a Chevalley datum `D : ChevalleyDatum t ht`
over an
algebraically closed field `K` of characteristic `0`.

## Main declarations

- `mem_standardParabolic_iff_adjointLieEquiv_mem`: `g ∈ P_J(K)` iff `Ad(g)` preserves `𝔭_J`.
- `flagEquivOfDatum` (`_refl`, `_symm`, `_trans`),
  `flagTupleOrbitQuotientEquivOfDatum` (`_refl`, `_symm`, `_trans`),
  `finite_flagTupleOrbit_iff_of_datum`, `infinite_flagTupleOrbit_iff_of_datum`: datum independence
  of flags and orbit quotients.
- `isGenericallyTransitiveOnFlag_of_finite_orbitQuotient`: finite orbits imply generic transitivity.
- `finite_doubleFlag_orbitQuotient`: finiteness of `G(K)`-orbits on `(G/P_I) × (G/P_J)`.
- `infinite_flagTupleOrbit_of_ge_four`: infinitely many `G(K)`-orbits on `(G/P_J)^n` (`n ≥ 4`).
-/

public section

open Multiplicative WithConv TauCeti TauCeti.PopovProof AlgebraicGeometry.Parahoric
open PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic
open scoped TensorProduct Matrix MatrixGroups

namespace TauCeti.DynkinType.ChevalleyDatum

universe u

/-! ### Parabolic Lie-Stabilizer Characterization -/

section ParabolicStabilizer

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

private theorem mem_chevalleyGenPoints_of_isAlgClosed (K : Type u) [Field K] [IsAlgClosed K]
    [CharZero K] (g : D.points K) : g ∈ chevalleyGenPoints D K := by
  have hg : g ∈ (⊤ : Subgroup (D.points K)) := trivial
  rw [D.points_eq_closure_simpleRootSubgroup K] at hg
  refine (Subgroup.closure_le _).mpr (fun _ hx ↦ ?_) hg
  obtain ⟨i, ⟨u, rfl⟩ | ⟨u, rfl⟩⟩ := Set.mem_iUnion.mp hx
  · exact rootSubgroupPoints_mem_chevalleyGenPoints D K (t.simpleIndex ht i) u
  · exact rootSubgroupPoints_mem_chevalleyGenPoints D K (t.negSimpleIndex ht i) u

private theorem weylElement_mem_standardParabolic (K : Type u) [Field K]
    {J : Set (Fin t.rank)} {i : Fin t.rank} (hi : i ∈ J) :
    D.weylElement (t.simpleIndex ht i) K 1 ∈ D.standardParabolic K J := by
  rw [D.weylElement_def]
  have hpos := D.borelSubgroup_le_standardParabolic K J (D.positivePoints_le_borelSubgroup K
    (D.rootSubgroupPoints_mem_positivePoints K ((mem_posRoots _ _ _).mpr
      (RootPairing.Base.isPos_of_mem_support (DynkinType.simpleIndex_mem_support i)))
      (ofAdd (1 : K))))
  simpa only [Units.val_one, inv_one, ← DynkinType.negSimpleIndex_def] using
    Subgroup.mul_mem _ (Subgroup.mul_mem _ hpos
      (D.rootSubgroupPoints_negSimple_mem_standardParabolic K hi (ofAdd (-1 : K)))) hpos

private theorem adjointLieEquiv_weylWordElem_chevalleySystem (K : Type u) [Field K] [IsAlgClosed K]
    [CharZero K] (l : List (Fin t.rank)) (γ : Fin t.numRoots) :
    ∃ ε : ℤˣ, adjointLieEquiv D K (weylWordElem D K l) ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) =
      ((ε : ℤ) : K) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht
        ((t.simplyConnectedRootDatum ht).weylGroupToPerm (t.geckWeylWordProd ht l) γ)) := by
  induction l with
  | nil => exact ⟨1, by simp [weylWordElem_nil, adjointLieEquiv_one]⟩
  | cons i l ih =>
    obtain ⟨ε₁, hε₁⟩ := ih
    let δ := (t.simplyConnectedRootDatum ht).weylGroupToPerm (t.geckWeylWordProd ht l) γ
    refine ⟨t.chevalleyWeylSign ht (t.simpleIndex ht i) δ * ε₁, ?_⟩
    rw [weylWordElem_cons, adjointLieEquiv_mul, hε₁, map_smul,
      adjointLieEquiv_weylElement_chevalleySystem, smul_smul, mul_comm ((ε₁ : ℤ) : K)]
    simp only [geckWeylWordProd_cons, map_mul, Equiv.Perm.mul_apply,
      RootPairing.weylGroupToPerm_ofIdx_apply, Units.val_mul, Int.cast_mul, δ]

private theorem weylWordElem_mem_standardParabolic_of_adjoint (K : Type u) [Field K]
    [IsAlgClosed K] [CharZero K] {J : Set (Fin t.rank)} (l : List (Fin t.rank))
    (hl : ∀ x ∈ parabolicLieSubalgebra t ht J K,
      adjointLieEquiv D K (weylWordElem D K l) x ∈ parabolicLieSubalgebra t ht J K) :
    weylWordElem D K l ∈ D.standardParabolic K J := by
  let P := t.simplyConnectedRootDatum ht; let b := t.simplyConnectedBase ht
  have : P.IsReduced := t.isReduced_simplyConnectedRootDatum ht
  suffices h : ∀ (m : ℕ) (l : List (Fin t.rank)),
      (inversions P b (t.geckWeylWordProd ht l)).ncard = m →
      (∀ x ∈ parabolicLieSubalgebra t ht J K,
        adjointLieEquiv D K (weylWordElem D K l) x ∈ parabolicLieSubalgebra t ht J K) →
      weylWordElem D K l ∈ D.standardParabolic K J from h _ l rfl hl
  intro m; induction m using Nat.strong_induction_on with | _ m ih =>
    intro l hm hl; let w := t.geckWeylWordProd ht l
    by_cases hw : w = 1
    · obtain ⟨s, hs⟩ := weylWordElem_mem_torusPoints_of_eq_one D K hw
      rw [← hs]; exact D.borelSubgroup_le_standardParabolic K J
        (D.range_torusPoints_le_borelSubgroup K ⟨s, rfl⟩)
    · obtain ⟨k, hk_supp, hk_inv⟩ :=
        exists_mem_support_mem_inversions_of_ne_one P b (inv_ne_one.mpr hw)
      obtain ⟨i, hi_eq⟩ := (t.simpleSupportEquivSimplyConnectedBase ht).surjective ⟨k, hk_supp⟩
      have hki : t.simpleIndex ht i = k := by
        simpa [DynkinType.coe_simpleSupportEquivSimplyConnectedBase] using
          congrArg Subtype.val hi_eq
      let δ := P.weylGroupToPerm w⁻¹ k; let γ := P.weylGroupToPerm w⁻¹ (t.negSimpleIndex ht i)
      have hγ_eq : γ = P.reflectionPerm δ δ := P.root.injective <| by
        change P.root (P.weylGroupToPerm w⁻¹ (P.reflectionPerm (t.simpleIndex ht i)
          (t.simpleIndex ht i))) = P.root (P.reflectionPerm δ δ)
        rw [hki, ← RootPairing.weylGroup_apply_root, RootPairing.root_reflectionPerm,
          RootPairing.reflection_apply_self, smul_neg, RootPairing.root_reflectionPerm,
          RootPairing.reflection_apply_self, RootPairing.weylGroup_apply_root]
      have hγ_pos : (t.rationalBase ht).IsPos γ := by
        rw [← mem_posRoots, t.posRoots_rationalRootSystem ht, mem_posRoots, hγ_eq]
        exact (isPos_reflectionPerm_self_iff_mem_negRoots P b δ).mpr
          ((mem_negRoots P b δ).mpr ((mem_inversions P b w⁻¹ k).mp hk_inv).2)
      have hwγ : P.weylGroupToPerm w γ = t.negSimpleIndex ht i := by
        change (P.weylGroupToPerm w * P.weylGroupToPerm w⁻¹) (t.negSimpleIndex ht i) = _
        rw [← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
      have hiJ : i ∈ J := by
        obtain ⟨ε, hε⟩ := adjointLieEquiv_weylWordElem_chevalleySystem D K l γ
        have hmem := hl _ (one_tmul_chevalleySystem_mem_parabolicLieSubalgebra t ht K
          (mem_parabolicRoots_of_isPos t ht hγ_pos))
        rw [hε, hwγ] at hmem
        have hε_ne : ((ε : ℤ) : K) ≠ 0 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
        have hmem' : (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (t.negSimpleIndex ht i) ∈
            parabolicLieSubalgebra t ht J K := by
          have := (parabolicLieSubalgebra t ht J K).smul_mem ((ε : ℤ) : K)⁻¹ hmem
          rwa [smul_smul, inv_mul_cancel₀ hε_ne, one_smul] at this
        have hroot : t.negSimpleIndex ht i ∈ parabolicRoots t ht J := by
          by_contra hnot
          have h0 := (mem_parabolicLieSubalgebra_iff t ht J K _).mp hmem' _ hnot
          rw [show (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (t.negSimpleIndex ht i) =
              ((chevalleyLieBasis t ht).baseChange K) (.inr (t.negSimpleIndex ht i)) by
              simp [Module.Basis.baseChange_apply],
            ((chevalleyLieBasis t ht).baseChange K).repr_self, Finsupp.single_eq_same] at h0
          exact one_ne_zero h0
        by_contra hi_not
        have hnn := (mem_parabolicRoots t ht).mp hroot i hi_not
        rw [DynkinType.negSimpleIndex_def, rootCoord_reflectionPerm_self,
          rootCoord_simpleIndex] at hnn; simp at hnn
      have hni_P := weylElement_mem_standardParabolic D K hiJ
      have hlt : (inversions P b (t.geckWeylWordProd ht (i :: l))).ncard < m := by
        rw [← hm, geckWeylWordProd_cons, hki]
        exact (ncard_inversions_ofIdx_mul_lt_iff P b w (b.isPos_of_mem_support hk_supp)).mpr hk_inv
      have hcons_P := ih _ hlt (i :: l) rfl fun x hx ↦ by
        rw [weylWordElem_cons, adjointLieEquiv_mul]
        exact adjointLieEquiv_mem_parabolicLieSubalgebra t ht hni_P (hl x hx)
      rw [weylWordElem_cons] at hcons_P
      simpa only [inv_mul_cancel_left] using Subgroup.mul_mem _ (Subgroup.inv_mem _ hni_P) hcons_P

/-- **Parabolic Lie-stabilizer characterization**: over an algebraically closed field of
characteristic `0`, `g ∈ D.standardParabolic K J` if and only if `Ad(g)` preserves
`parabolicLieSubalgebra t ht J K`. -/
theorem mem_standardParabolic_iff_adjointLieEquiv_mem
    {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    {J : Set (Fin t.rank)} {g : D.points K} :
    g ∈ D.standardParabolic K J ↔
      ∀ x ∈ parabolicLieSubalgebra t ht J K,
        adjointLieEquiv D K g x ∈ parabolicLieSubalgebra t ht J K := by
  refine ⟨fun hg _ hx ↦ adjointLieEquiv_mem_parabolicLieSubalgebra t ht hg hx, fun hg ↦ ?_⟩
  obtain ⟨n, hn, b₁, hb₁, b₂, hb₂, rfl⟩ := (mem_chevalleyGenPoints_iff_exists_bruhat D K g).mp
    (mem_chevalleyGenPoints_of_isAlgClosed D K g)
  obtain ⟨l, s, rfl⟩ := (mem_weylSubgroup_iff_exists_weylWordElem_mul_torus D K n).mp hn
  have hb₁P := D.borelSubgroup_le_standardParabolic K J hb₁
  have htb₂P : D.torusPoints K s * b₂ ∈ D.standardParabolic K J :=
    D.borelSubgroup_le_standardParabolic K J
      (Subgroup.mul_mem _ (D.range_torusPoints_le_borelSubgroup K ⟨s, rfl⟩) hb₂)
  have hwlP := weylWordElem_mem_standardParabolic_of_adjoint D K l fun x hx ↦ by
    rw [show weylWordElem D K l = b₁⁻¹ * (b₁ * (weylWordElem D K l * D.torusPoints K s) * b₂) *
      (D.torusPoints K s * b₂)⁻¹ by group, adjointLieEquiv_mul, adjointLieEquiv_mul]
    exact adjointLieEquiv_mem_parabolicLieSubalgebra t ht (Subgroup.inv_mem _ hb₁P)
      (hg _ (adjointLieEquiv_mem_parabolicLieSubalgebra t ht (Subgroup.inv_mem _ htb₂P) hx))
  rw [show b₁ * (weylWordElem D K l * D.torusPoints K s) * b₂ =
    b₁ * weylWordElem D K l * (D.torusPoints K s * b₂) by group]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hb₁P hwlP) htb₂P

end ParabolicStabilizer

/-! ### Datum Independence of Flag Spaces and Multiple-Flag Orbit Quotients -/

section DatumIndependence

variable {t : DynkinType} {ht : t.Valid}

private noncomputable def quotientEquivOfSurjective {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (f : G₁ →* G₂) (hf : Function.Surjective f) (H₁ : Subgroup G₁) (H₂ : Subgroup G₂)
    (hH : ∀ g, f g ∈ H₂ ↔ g ∈ H₁) : (G₁ ⧸ H₁) ≃ (G₂ ⧸ H₂) where
  toFun := Quotient.lift (fun g : G₁ ↦ (f g : G₂ ⧸ H₂)) fun _ _ h ↦ QuotientGroup.eq.mpr <| by
    rw [← map_inv, ← map_mul, hH]; exact QuotientGroup.leftRel_apply.mp h
  invFun := Quotient.lift (fun e : G₂ ↦ ((hf e).choose : G₁ ⧸ H₁)) fun e₁ e₂ h ↦
    QuotientGroup.eq.mpr <| by
      rw [← hH, map_mul, map_inv, (hf e₁).choose_spec, (hf e₂).choose_spec]
      exact QuotientGroup.leftRel_apply.mp h
  left_inv x := QuotientGroup.induction_on x fun g ↦ QuotientGroup.eq.mpr <| by
    rw [← hH, map_mul, map_inv, (hf (f g)).choose_spec, inv_mul_cancel]; exact H₂.one_mem
  right_inv y := QuotientGroup.induction_on y fun e ↦ by
    change (f (hf e).choose : G₂ ⧸ H₂) = (e : G₂ ⧸ H₂); rw [(hf e).choose_spec]

private theorem quotientEquivOfSurjective_smul {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (f : G₁ →* G₂) (hf : Function.Surjective f) (H₁ : Subgroup G₁) (H₂ : Subgroup G₂)
    (hH : ∀ g, f g ∈ H₂ ↔ g ∈ H₁) (g : G₁) (x : G₁ ⧸ H₁) :
    quotientEquivOfSurjective f hf H₁ H₂ hH (g • x) =
      f g • quotientEquivOfSurjective f hf H₁ H₂ hH x :=
  QuotientGroup.induction_on x fun h ↦ by
    change (f (g * h) : G₂ ⧸ H₂) = f g • (f h : G₂ ⧸ H₂); rw [map_mul]; rfl

private noncomputable def orbitQuotientEquivOfEquiv {G₁ G₂ X₁ X₂ : Type*} [Group G₁] [Group G₂]
    [MulAction G₁ X₁] [MulAction G₂ X₂] (f : G₁ →* G₂) (hf : Function.Surjective f)
    (e : X₁ ≃ X₂) (he : ∀ g x, e (g • x) = f g • e x) (n : ℕ) :
    MulAction.orbitRel.Quotient G₁ (Fin n → X₁) ≃ MulAction.orbitRel.Quotient G₂ (Fin n → X₂) where
  toFun := Quotient.lift (fun x ↦ Quotient.mk'' (e ∘ x)) fun _ _ ⟨g, hg⟩ ↦
    Quotient.sound' ⟨f g, funext fun k ↦ by
      simpa [Function.comp, he] using congrArg e (congrFun hg k)⟩
  invFun := Quotient.lift (fun y ↦ Quotient.mk'' (e.symm ∘ y)) fun _ _ ⟨a, ha⟩ ↦ by
    obtain ⟨g, rfl⟩ := hf a; refine Quotient.sound' ⟨g, funext fun k ↦ e.injective ?_⟩
    simpa [Function.comp, he, e.apply_symm_apply] using congrFun ha k
  left_inv q := Quotient.inductionOn' q fun x ↦ by
    change Quotient.mk'' (e.symm ∘ (e ∘ x)) = Quotient.mk'' x
    congr 1; exact funext fun k ↦ e.symm_apply_apply (x k)
  right_inv q := Quotient.inductionOn' q fun y ↦ by
    change Quotient.mk'' (e ∘ (e.symm ∘ y)) = Quotient.mk'' y
    congr 1; exact funext fun k ↦ e.apply_symm_apply (y k)

private noncomputable def parabolicIntStabilizer (t : DynkinType) (ht : t.Valid)
    (K : Type u) [Field K] [CharZero K] (J : Set (Fin t.rank)) :
    Subgroup (elementaryIntGroup t ht K) where
  carrier := {e | (∀ x ∈ parabolicLieSubalgebra t ht J K,
      e.1 • x ∈ parabolicLieSubalgebra t ht J K) ∧
    (∀ x ∈ parabolicLieSubalgebra t ht J K, e⁻¹.1 • x ∈ parabolicLieSubalgebra t ht J K)}
  one_mem' := ⟨fun _ hx ↦ by simpa using hx, fun _ hx ↦ by simpa using hx⟩
  mul_mem' := fun {_ _} ha hb ↦ ⟨fun x hx ↦ by simpa [mul_smul] using ha.1 _ (hb.1 x hx),
     fun x hx ↦ by simpa [mul_inv_rev, mul_smul] using hb.2 _ (ha.2 x hx)⟩
  inv_mem' := fun {_} ha ↦ ⟨ha.2, by simpa using ha.1⟩

private noncomputable def adToElementaryInt (D : ChevalleyDatum t ht) (K : Type u)
    [Field K] [IsAlgClosed K] [CharZero K] : D.points K →* elementaryIntGroup t ht K where
  toFun g := ⟨adjointAction D K g, by
    rw [← range_adjointAction_eq_elementaryIntGroup D K]; exact ⟨g, rfl⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g h := Subtype.ext (map_mul _ g h)

private theorem adToElementaryInt_surjective (D : ChevalleyDatum t ht) (K : Type u)
    [Field K] [IsAlgClosed K] [CharZero K] : Function.Surjective (adToElementaryInt D K) := by
  rintro ⟨e, he⟩; rw [← range_adjointAction_eq_elementaryIntGroup D K] at he
  obtain ⟨g, rfl⟩ := he; exact ⟨g, rfl⟩

private theorem adToElementaryInt_mem_parabolicIntStabilizer_iff (D : ChevalleyDatum t ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (J : Set (Fin t.rank)) (g : D.points K) :
    adToElementaryInt D K g ∈ parabolicIntStabilizer t ht K J ↔ g ∈ D.standardParabolic K J := by
  rw [mem_standardParabolic_iff_adjointLieEquiv_mem]
  refine ⟨fun h x hx ↦ by simpa [adToElementaryInt, adjointAction_smul] using h.1 x hx, fun h ↦ ?_⟩
  have hgP := (mem_standardParabolic_iff_adjointLieEquiv_mem D).mpr h
  refine ⟨fun x hx ↦ by simpa [adToElementaryInt, adjointAction_smul] using h x hx, fun x hx ↦ ?_⟩
  change (adjointAction D K g)⁻¹ • x ∈ parabolicLieSubalgebra t ht J K
  rw [← map_inv, adjointAction_smul]
  exact adjointLieEquiv_mem_parabolicLieSubalgebra t ht (Subgroup.inv_mem _ hgP) hx

private noncomputable def flagEquivElementaryInt (D : ChevalleyDatum t ht) (K : Type u)
    [Field K] [IsAlgClosed K] [CharZero K] (J : Set (Fin t.rank)) :=
  quotientEquivOfSurjective (adToElementaryInt D K) (adToElementaryInt_surjective D K)
    (D.standardParabolic K J) (parabolicIntStabilizer t ht K J)
    (adToElementaryInt_mem_parabolicIntStabilizer_iff D K J)

private noncomputable def flagTupleOrbitQuotientEquivElementaryInt (D : ChevalleyDatum t ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (J : Set (Fin t.rank)) (n : ℕ) :=
  orbitQuotientEquivOfEquiv (adToElementaryInt D K) (adToElementaryInt_surjective D K)
    (flagEquivElementaryInt D K J) (quotientEquivOfSurjective_smul _ _ _ _ _) n

/-- Over an algebraically closed field `K` of characteristic `0`, the canonical datum-independence
bijection between flag spaces of any two Chevalley data `D₁` and `D₂` of type `t`. -/
noncomputable def flagEquivOfDatum (D₁ D₂ : ChevalleyDatum t ht) (K : Type u)
    [Field K] [IsAlgClosed K] [CharZero K] (J : Set (Fin t.rank)) :
    (D₁.points K ⧸ D₁.standardParabolic K J) ≃ (D₂.points K ⧸ D₂.standardParabolic K J) :=
  (flagEquivElementaryInt D₁ K J).trans (flagEquivElementaryInt D₂ K J).symm

/-- Over an algebraically closed field `K` of characteristic `0`, `flagEquivOfDatum D D K J` is the
identity equivalence. -/
@[simp, grind =]
theorem flagEquivOfDatum_refl (D : ChevalleyDatum t ht) (K : Type u)
    [Field K] [IsAlgClosed K] [CharZero K] (J : Set (Fin t.rank)) :
    flagEquivOfDatum D D K J = Equiv.refl _ := Equiv.self_trans_symm _

/-- Over an algebraically closed field `K` of characteristic `0`, the inverse of
`flagEquivOfDatum D₁ D₂ K J` is `flagEquivOfDatum D₂ D₁ K J`. -/
@[simp, grind =]
theorem flagEquivOfDatum_symm (D₁ D₂ : ChevalleyDatum t ht) (K : Type u)
    [Field K] [IsAlgClosed K] [CharZero K] (J : Set (Fin t.rank)) :
    (flagEquivOfDatum D₁ D₂ K J).symm = flagEquivOfDatum D₂ D₁ K J := by
  ext x; simp [flagEquivOfDatum]

/-- Over an algebraically closed field `K` of characteristic `0`, `flagEquivOfDatum` is functorial
under composition of Chevalley data. -/
@[simp, grind =]
theorem flagEquivOfDatum_trans (D₁ D₂ D₃ : ChevalleyDatum t ht) (K : Type u)
    [Field K] [IsAlgClosed K] [CharZero K] (J : Set (Fin t.rank)) :
    (flagEquivOfDatum D₁ D₂ K J).trans (flagEquivOfDatum D₂ D₃ K J) =
      flagEquivOfDatum D₁ D₃ K J := by
  ext x; simp [flagEquivOfDatum]

/-- Over an algebraically closed field `K` of characteristic `0`, the canonical datum-independence
bijection between `n`-fold diagonal flag orbit quotients of any two Chevalley data `D₁`, `D₂`. -/
noncomputable def flagTupleOrbitQuotientEquivOfDatum (D₁ D₂ : ChevalleyDatum t ht) (K : Type u)
    [Field K] [IsAlgClosed K] [CharZero K] (J : Set (Fin t.rank)) (n : ℕ) :
    MulAction.orbitRel.Quotient (D₁.points K) (Fin n → D₁.points K ⧸ D₁.standardParabolic K J) ≃
      MulAction.orbitRel.Quotient (D₂.points K) (Fin n → D₂.points K ⧸ D₂.standardParabolic K J) :=
  (flagTupleOrbitQuotientEquivElementaryInt D₁ K J n).trans
    (flagTupleOrbitQuotientEquivElementaryInt D₂ K J n).symm

/-- Over an algebraically closed field `K` of characteristic `0`,
`flagTupleOrbitQuotientEquivOfDatum D D K J n` is the identity equivalence. -/
@[simp]
theorem flagTupleOrbitQuotientEquivOfDatum_refl (D : ChevalleyDatum t ht) (K : Type u)
    [Field K] [IsAlgClosed K] [CharZero K] (J : Set (Fin t.rank)) (n : ℕ) :
    flagTupleOrbitQuotientEquivOfDatum D D K J n = Equiv.refl _ := Equiv.self_trans_symm _

/-- Over an algebraically closed field `K` of characteristic `0`, the inverse of
`flagTupleOrbitQuotientEquivOfDatum D₁ D₂ K J n` is
`flagTupleOrbitQuotientEquivOfDatum D₂ D₁ K J n`. -/
@[simp]
theorem flagTupleOrbitQuotientEquivOfDatum_symm (D₁ D₂ : ChevalleyDatum t ht) (K : Type u)
    [Field K] [IsAlgClosed K] [CharZero K] (J : Set (Fin t.rank)) (n : ℕ) :
    (flagTupleOrbitQuotientEquivOfDatum D₁ D₂ K J n).symm =
      flagTupleOrbitQuotientEquivOfDatum D₂ D₁ K J n := by
  ext x; simp [flagTupleOrbitQuotientEquivOfDatum]

/-- Over an algebraically closed field `K` of characteristic `0`,
`flagTupleOrbitQuotientEquivOfDatum` is functorial under composition of Chevalley data. -/
@[simp]
theorem flagTupleOrbitQuotientEquivOfDatum_trans (D₁ D₂ D₃ : ChevalleyDatum t ht) (K : Type u)
    [Field K] [IsAlgClosed K] [CharZero K] (J : Set (Fin t.rank)) (n : ℕ) :
    (flagTupleOrbitQuotientEquivOfDatum D₁ D₂ K J n).trans
        (flagTupleOrbitQuotientEquivOfDatum D₂ D₃ K J n) =
      flagTupleOrbitQuotientEquivOfDatum D₁ D₃ K J n := by
  ext x; simp [flagTupleOrbitQuotientEquivOfDatum]

/-- Over an algebraically closed field `K` of characteristic `0`, finiteness of diagonal
`G(K)`-orbits on `(G(K) / P_J(K))^n` is independent of the Chevalley datum `D`. -/
theorem finite_flagTupleOrbit_iff_of_datum (D₁ D₂ : ChevalleyDatum t ht) (K : Type u)
    [Field K] [IsAlgClosed K] [CharZero K] (J : Set (Fin t.rank)) (n : ℕ) :
    Finite (MulAction.orbitRel.Quotient (D₁.points K)
        (Fin n → D₁.points K ⧸ D₁.standardParabolic K J)) ↔
      Finite (MulAction.orbitRel.Quotient (D₂.points K)
        (Fin n → D₂.points K ⧸ D₂.standardParabolic K J)) :=
  Equiv.finite_iff (flagTupleOrbitQuotientEquivOfDatum D₁ D₂ K J n)

/-- Over an algebraically closed field `K` of characteristic `0`, infiniteness of diagonal
`G(K)`-orbits on `(G(K) / P_J(K))^n` is independent of the Chevalley datum `D`. -/
theorem infinite_flagTupleOrbit_iff_of_datum (D₁ D₂ : ChevalleyDatum t ht) (K : Type u)
    [Field K] [IsAlgClosed K] [CharZero K] (J : Set (Fin t.rank)) (n : ℕ) :
    Infinite (MulAction.orbitRel.Quotient (D₁.points K)
        (Fin n → D₁.points K ⧸ D₁.standardParabolic K J)) ↔
      Infinite (MulAction.orbitRel.Quotient (D₂.points K)
        (Fin n → D₂.points K ⧸ D₂.standardParabolic K J)) :=
  Equiv.infinite_iff (flagTupleOrbitQuotientEquivOfDatum D₁ D₂ K J n)

end DatumIndependence

/-! ### Finite Orbits Imply Generic Transitivity -/

section FiniteOrbitsGenericTransitivity

/-- Over an algebraically closed field of characteristic `0`, finitely many diagonal `G(K)`-orbits
on `(G(K) / P_J(K))^n` imply generic `n`-transitivity on `G(K) / P_J(K)`. -/
theorem isGenericallyTransitiveOnFlag_of_finite_orbitQuotient
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (J : Set (Fin t.rank)) (n : ℕ)
    (hfin : Finite (MulAction.orbitRel.Quotient (D.points K)
      (Fin n → D.points K ⧸ D.standardParabolic K J))) :
    IsGenericallyTransitiveOnFlag D K J n := by
  classical
  let : Fintype (MulAction.orbitRel.Quotient (D.points K)
    (Fin n → D.points K ⧸ D.standardParabolic K J)) := Fintype.ofFinite _
  rw [isGenericallyTransitiveOnFlag_iff_exists_injective_psiAlgHom D K J n]
  by_contra hno; push Not at hno
  have hrep : ∀ q : MulAction.orbitRel.Quotient (D.points K)
        (Fin n → D.points K ⧸ D.standardParabolic K J),
      ∃ g : Fin n → D.points K,
        Quotient.mk'' (fun k : Fin n ↦ (g k : D.points K ⧸ D.standardParabolic K J)) = q :=
    fun q ↦ Quotient.inductionOn' q fun x ↦ by
      choose g hg using fun k ↦ QuotientGroup.mk_surjective (x k)
      exact ⟨g, by congr 1; exact funext hg⟩
  choose g hg using hrep
  have hker : ∀ q, ∃ a : hopfPow K (D.chevalleyHopfAlgebra K) n,
      a ≠ 0 ∧ psiAlgHom D K J (g q) a = 0 := fun q ↦ by
    have hni := hno (g q); rw [injective_iff_map_eq_zero] at hni; push Not at hni
    obtain ⟨a, ha0, hane⟩ := hni; exact ⟨a, hane, ha0⟩
  choose a ha_ne ha_zero using hker
  have hprod_ne : (∏ q, a q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ ↦ ha_ne q
  refine hprod_ne (TauCeti.eq_of_forall_algHom_apply_eq (k := K) (K := K) fun z ↦ ?_)
  rw [map_zero, map_prod]
  let h : Fin n → D.points K := pointsAEquiv D K n (toConv z)
  let q : MulAction.orbitRel.Quotient (D.points K)
      (Fin n → D.points K ⧸ D.standardParabolic K J) :=
    Quotient.mk'' (fun k : Fin n ↦ (h k : D.points K ⧸ D.standardParabolic K J))
  obtain ⟨y, hy⟩ := (exists_comp_psiAlgHom_iff D K (g q) h).mpr (Quotient.exact' (hg q).symm)
  refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
  rw [← (show ((pointsAEquiv D K n).symm h).ofConv = z by simp [h]), ← hy, AlgHom.comp_apply,
    ha_zero q, map_zero]

end FiniteOrbitsGenericTransitivity

/-! ### Finite Double-Flag `G`-Orbits -/

section DoubleFlagFiniteness

/-- Over an algebraically closed field of characteristic `0`, `D.points K` has finitely many
diagonal orbits on `(G(K) / P_I(K)) × (G(K) / P_J(K))`. -/
theorem finite_doubleFlag_orbitQuotient
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (I J : Set (Fin t.rank)) :
    Finite (MulAction.orbitRel.Quotient (D.points K)
      ((D.points K ⧸ D.standardParabolic K I) × (D.points K ⧸ D.standardParabolic K J))) := by
  have : (t.simplyConnectedRootDatum ht).IsReduced := t.isReduced_simplyConnectedRootDatum ht
  have : Finite (t.simplyConnectedRootDatum ht).weylGroup :=
    RootPairing.finite_weylGroup_of_base (t.simplyConnectedRootDatum ht) (t.simplyConnectedBase ht)
  choose lift hlift using D.weylProjection_surjective K
  let f : (t.simplyConnectedRootDatum ht).weylGroup →
      MulAction.orbitRel.Quotient (D.points K)
        ((D.points K ⧸ D.standardParabolic K I) × (D.points K ⧸ D.standardParabolic K J)) :=
    fun w ↦ Quotient.mk'' (((1 : D.points K) : D.points K ⧸ D.standardParabolic K I),
      ((lift w : D.points K) : D.points K ⧸ D.standardParabolic K J))
  refine Finite.of_surjective f fun q ↦ Quotient.inductionOn' q fun ⟨c₁, c₂⟩ ↦ ?_
  refine QuotientGroup.induction_on c₁ fun g₁ ↦ QuotientGroup.induction_on c₂ fun g₂ ↦ ?_
  obtain ⟨n, hn, b₁, hb₁, b₂, hb₂, hbruhat⟩ :=
    (mem_chevalleyGenPoints_iff_exists_bruhat D K (g₁⁻¹ * g₂)).mp
      (mem_chevalleyGenPoints_of_isAlgClosed D K (g₁⁻¹ * g₂))
  let w := D.weylProjection K ⟨n, hn⟩
  obtain ⟨s, hs⟩ := (mem_ker_weylProjection_iff D K _).mp (show (lift w)⁻¹ * ⟨n, hn⟩ ∈
    (D.weylProjection K).ker by rw [MonoidHom.mem_ker, map_mul, map_inv, hlift w, inv_mul_cancel])
  have hn_eq : n = (lift w : D.points K) * D.torusPoints K s := by
    have hval : (lift w : D.points K)⁻¹ * n = D.torusPoints K s := hs.symm
    rw [← hval]; group
  refine ⟨w, Quotient.sound' ⟨(g₁ * b₁)⁻¹, Prod.ext ?_ ?_⟩⟩
  · change (g₁ * b₁)⁻¹ • (g₁ : D.points K ⧸ D.standardParabolic K I) = _
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq,
      show ((g₁ * b₁)⁻¹ * g₁)⁻¹ * 1 = b₁ by group]
    exact D.borelSubgroup_le_standardParabolic K I hb₁
  · change (g₁ * b₁)⁻¹ • (g₂ : D.points K ⧸ D.standardParabolic K J) = _
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq,
      show ((g₁ * b₁)⁻¹ * g₂)⁻¹ * (lift w : D.points K) = (D.torusPoints K s * b₂)⁻¹ by
        have hg₂ : g₂ = g₁ * (b₁ * ((lift w : D.points K) * D.torusPoints K s) * b₂) := by
          rw [← hn_eq, ← hbruhat]; group
        rw [hg₂]; group]
    exact Subgroup.inv_mem _ (D.borelSubgroup_le_standardParabolic K J
      (Subgroup.mul_mem _ (D.range_torusPoints_le_borelSubgroup K ⟨s, rfl⟩) hb₂))

end DoubleFlagFiniteness

/-! ### Infinite `G`-Orbits on `(G / P_J)^n` for `n ≥ 4` and Proper `J` -/

section QuadrupleFlagObstruction

variable {t : DynkinType} {ht : t.Valid}

private def eigenLieSubalgebra {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] (v : M) :
    LieSubalgebra R L where
  carrier := {x | ∃ q : R, ⁅x, v⁆ = q • v}
  add_mem' := fun ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ ↦ ⟨q₁ + q₂, by rw [add_lie, h₁, h₂, add_smul]⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' r _ := fun ⟨q, hq⟩ ↦ ⟨r * q, by rw [smul_lie, hq, smul_smul]⟩
  lie_mem' := fun ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ ↦ ⟨0, by
    rw [lie_lie, h₂, h₁, lie_smul, lie_smul, h₁, h₂, smul_smul, smul_smul, mul_comm,
      sub_self, zero_smul]⟩

private def lineStab {K : Type u} [Field K] {d : ℕ} (G : Subgroup (GL (Fin d) K))
    (v : Fin d → K) : Subgroup G where
  carrier := {p | ∃ c : Kˣ, ((p.1 : GL (Fin d) K) : Matrix (Fin d) (Fin d) K) *ᵥ v = (c : K) • v}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ * c₂, by
    simp only [Subgroup.coe_mul, Units.val_mul, ← Matrix.mulVec_mulVec, h₂,
      Matrix.mulVec_smul, h₁, smul_smul, mul_comm]⟩
  inv_mem' := fun {a} ⟨c, hc⟩ ↦ ⟨c⁻¹, by
    have h1 := congrArg (((a⁻¹.1 : GL (Fin d) K) : Matrix (Fin d) (Fin d) K) *ᵥ ·) hc
    simp only [Subgroup.coe_inv, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
    simpa [Units.smul_def, smul_smul] using congrArg ((c⁻¹ : Kˣ) • ·) h1.symm⟩

private theorem ratBasis_repr_lattice (D : ChevalleyDatum t ht) (w : D.lattice) (r : Fin D.dim) :
    (ratBasis D).repr (w : D.carrier) r = (D.basis.repr w r : ℚ) := by
  have hw : (w : D.carrier) = ∑ a : Fin D.dim, (D.basis.repr w a : ℚ) • ratBasis D a := by
    simpa only [ratBasis_apply, map_sum, map_zsmul, AddSubgroup.coe_subtype,
      ← Int.cast_smul_eq_zsmul ℚ] using congrArg D.lattice.subtype (D.basis.sum_repr w).symm
  rw [hw, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

private theorem torusPoints_mulVec_of_isCartanWeightVector (D : ChevalleyDatum t ht)
    (K : Type u) [Field K] (hcoord : ∀ a, D.coordinateWeight a = D.weight a)
    {w : D.lattice} {wt : Fin t.rank → ℤ}
    (hw : TauCeti.UniversalEnvelopingAlgebra.IsCartanWeightVector (t.lieBasis ht).h
      D.representation wt (w : D.carrier)) (s : Fin t.rank → Kˣ) :
    ((D.torusPoints K s : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) *ᵥ
        (fun r ↦ (D.basis.repr w r : K)) =
      (∏ j : Fin t.rank, (s j : K) ^ wt j) • (fun r ↦ (D.basis.repr w r : K)) := by
  have hdiag : ((D.torusPoints K s : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) =
      Matrix.diagonal (fun a ↦ ∏ j : Fin t.rank, (s j : K) ^ (D.weight a j)) := by
    rw [D.coe_torusPoints, TauCeti.UniversalEnvelopingAlgebra.kostantTorusMatrix_apply,
      TauCeti.diagGL_coe]; ext a b
    simp only [Matrix.diagonal_apply, TauCeti.torusCharacter_def, hcoord, ← Units.coeHom_apply,
      map_prod, map_zpow]
  ext r; rw [hdiag, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases hvr : D.basis.repr w r = 0
  · simp [hvr]
  · suffices hwt : D.weight r = wt by rw [hwt]
    ext k
    have hsum : (w : D.carrier) = ∑ a : Fin D.dim, (D.basis.repr w a : ℚ) • ratBasis D a := by
      simpa only [ratBasis_apply, map_sum, map_zsmul, AddSubgroup.coe_subtype,
        ← Int.cast_smul_eq_zsmul ℚ] using congrArg D.lattice.subtype (D.basis.sum_repr w).symm
    have hk := congrArg (fun z ↦ (ratBasis D).repr
      (D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ ((t.lieBasis ht).h k)) z) r) hsum
    rw [(TauCeti.UniversalEnvelopingAlgebra.isCartanWeightVector_iff _ _).mp hw k, map_smul,
      Finsupp.coe_smul, Pi.smul_apply, ratBasis_repr_lattice, smul_eq_mul, map_sum, map_sum,
      Finsupp.coe_finsetSum, Finset.sum_apply] at hk
    have hterm (a : Fin D.dim) : (ratBasis D).repr (D.representation
        (_root_.UniversalEnvelopingAlgebra.ι ℚ ((t.lieBasis ht).h k))
        ((D.basis.repr w a : ℚ) • ratBasis D a)) r =
        ((D.basis.repr w a * D.weight a k : ℤ) : ℚ) * (if a = r then 1 else 0) := by
      rw [map_smul, ratBasis_apply, (TauCeti.UniversalEnvelopingAlgebra.isCartanWeightVector_iff
          _ _).mp (D.isCartanWeightVector_basis a) k, ← ratBasis_apply, smul_smul, map_smul,
        Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul,
        Int.cast_mul, mul_comm]
    simp only [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hk
    exact (by simpa [Int.cast_mul, mul_comm] using hk.symm :
      D.weight r k = wt k ∨ D.basis.repr w r = 0).resolve_right hvr

private theorem exp_mulVec_of_sq_eq_zero {K : Type u} [Field K] [CharZero K] {d : ℕ}
    {A : Matrix (Fin d) (Fin d) K} (hA : IsNilpotent A) {v : Fin d → K}
    (hv : A *ᵥ (A *ᵥ v) = 0) : IsNilpotent.exp A *ᵥ v = v + A *ᵥ v := by
  obtain ⟨k, hk⟩ := hA
  rw [IsNilpotent.exp_eq_sum (show A ^ (k + 2) = 0 by rw [pow_add, hk, zero_mul])]
  have hsum : (∑ m ∈ Finset.range (k + 2), ((m.factorial : ℚ)⁻¹ : ℚ) • A ^ m) *ᵥ v =
      ∑ m ∈ Finset.range (k + 2), ((m.factorial : ℚ)⁻¹ : ℚ) • ((A ^ m) *ᵥ v) := by
    ext r; simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
      Finset.sum_apply, Pi.smul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_mul_assoc]
  rw [hsum, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k + 2),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 2), Finset.sum_eq_zero fun m hm ↦ by
      obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Ico.mp hm).1
      rw [pow_add, pow_two, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv,
        Matrix.mulVec_zero, smul_zero], add_zero]
  simp [pow_zero, pow_one, Matrix.one_mulVec]

private noncomputable def scHighest (i : Fin t.rank) : (t.scChevalleyDatum ht).lattice :=
  ⟨DirectSum.lof ℚ (Fin t.rank) (t.fundamentalModule ht) i (t.fundamentalModuleGenerator ht i),
    lof_mem_scLattice_iff.mpr (t.fundamentalModuleGenerator_mem_fundamentalLattice ht i)⟩

private def scMod (w : (t.scChevalleyDatum ht).lattice) : t.scModule ht := w.1

private noncomputable def scRootOp (γ : Fin t.numRoots) :
    Module.End ℤ (t.scChevalleyDatum ht).lattice :=
  TauCeti.UniversalEnvelopingAlgebra.kostantRootOperator (t.chevalleySystem ht)
    (t.lieBasis ht).h (t.scChevalleyDatum ht).representation (t.scChevalleyDatum ht).lattice
    (kostantForm_chevalleySystem_smul_mem (t.scChevalleyDatum ht).representation
      (t.scChevalleyDatum ht).lattice (t.scChevalleyDatum ht).representation_mem_lattice
      (t.scChevalleyDatum ht).isNilpotent_representation_rootGenerator) γ

private theorem scRootOp_coe (γ : Fin t.numRoots) (w : (t.scChevalleyDatum ht).lattice) :
    scMod (scRootOp (t := t) (ht := ht) γ w) = ⁅t.chevalleySystem ht γ, scMod w⁆ :=
  (TauCeti.UniversalEnvelopingAlgebra.coe_kostantRootOperator_apply _ _ _ _ _ γ w).trans
    (TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply ℚ (t.lieAlgebra ht)
      (t.scModule ht) (t.chevalleySystem ht γ) (scMod w))

private theorem scRootOp_simple_highest (i : Fin t.rank) :
    scRootOp (t := t) (ht := ht) (t.simpleIndex ht i) (scHighest i) = 0 := by
  apply Subtype.ext; change scMod (scRootOp (t.simpleIndex ht i) (scHighest i)) = 0
  rw [scRootOp_coe, t.chevalleySystem_simpleIndex ht i]
  exact (DirectSum.lof_lie ℚ (Fin t.rank) (t.lieAlgebra ht) (t.fundamentalModule ht) i
    ((t.lieBasis ht).e i) (t.fundamentalModuleGenerator ht i)).symm.trans <|
    (congrArg (DirectSum.lof ℚ (Fin t.rank) (t.fundamentalModule ht) i)
      (t.lie_lieBasis_e_fundamentalModuleGenerator ht i i)).trans (map_zero _)

private theorem scRootOp_simple_lowered (i : Fin t.rank) :
    scRootOp (t := t) (ht := ht) (t.simpleIndex ht i)
      (scRootOp (t.negSimpleIndex ht i) (scHighest i)) = scHighest i := by
  apply Subtype.ext
  change scMod (scRootOp (t.simpleIndex ht i) (scRootOp (t.negSimpleIndex ht i) (scHighest i))) =
    scMod (scHighest i)
  rw [scRootOp_coe, scRootOp_coe, t.chevalleySystem_simpleIndex ht i,
    DynkinType.negSimpleIndex_def, t.chevalleySystem_reflectionPerm_simpleIndex ht i]
  have h1 : ⁅(t.lieBasis ht).f i, scMod (scHighest (t := t) (ht := ht) i)⁆ =
      DirectSum.lof ℚ (Fin t.rank) (t.fundamentalModule ht) i
        ⁅(t.lieBasis ht).f i, t.fundamentalModuleGenerator ht i⁆ :=
    (DirectSum.lof_lie ℚ (Fin t.rank) (t.lieAlgebra ht) (t.fundamentalModule ht) i
      ((t.lieBasis ht).f i) (t.fundamentalModuleGenerator ht i)).symm
  rw [h1]
  exact (DirectSum.lof_lie ℚ (Fin t.rank) (t.lieAlgebra ht) (t.fundamentalModule ht) i
    ((t.lieBasis ht).e i) _).symm.trans <|
    congrArg (DirectSum.lof ℚ (Fin t.rank) (t.fundamentalModule ht) i)
      (t.lie_lieBasis_e_lie_lieBasis_f_fundamentalModuleGenerator ht i)

private theorem scRootOp_negSimple_lowered (i : Fin t.rank) :
    scRootOp (t := t) (ht := ht) (t.negSimpleIndex ht i)
      (scRootOp (t.negSimpleIndex ht i) (scHighest i)) = 0 := by
  apply Subtype.ext
  change scMod (scRootOp (t.negSimpleIndex ht i)
    (scRootOp (t.negSimpleIndex ht i) (scHighest i))) = 0
  rw [scRootOp_coe, scRootOp_coe, DynkinType.negSimpleIndex_def,
    t.chevalleySystem_reflectionPerm_simpleIndex ht i]
  have h1 : ⁅(t.lieBasis ht).f i, scMod (scHighest (t := t) (ht := ht) i)⁆ =
      DirectSum.lof ℚ (Fin t.rank) (t.fundamentalModule ht) i
        ⁅(t.lieBasis ht).f i, t.fundamentalModuleGenerator ht i⁆ :=
    (DirectSum.lof_lie ℚ (Fin t.rank) (t.lieAlgebra ht) (t.fundamentalModule ht) i
      ((t.lieBasis ht).f i) (t.fundamentalModuleGenerator ht i)).symm
  rw [h1]
  exact (DirectSum.lof_lie ℚ (Fin t.rank) (t.lieAlgebra ht) (t.fundamentalModule ht) i
    ((t.lieBasis ht).f i) _).symm.trans <|
    (congrArg (DirectSum.lof ℚ (Fin t.rank) (t.fundamentalModule ht) i)
      (t.lie_lieBasis_f_lie_lieBasis_f_fundamentalModuleGenerator ht i)).trans (map_zero _)

private theorem scRootOp_parabolic_highest (i : Fin t.rank) {γ : Fin t.numRoots}
    (hγ : γ ∈ parabolicRoots t ht ({i}ᶜ)) :
    ∃ q : ℚ, ((scRootOp (t := t) (ht := ht) γ (scHighest i) :
        (t.scChevalleyDatum ht).lattice) : (t.scChevalleyDatum ht).carrier) =
      q • ((scHighest (t := t) (ht := ht) i : (t.scChevalleyDatum ht).lattice) :
        (t.scChevalleyDatum ht).carrier) := by
  have hle : parabolicLieSubalgebraRat t ht ({i}ᶜ) ≤
      eigenLieSubalgebra (R := ℚ) (L := t.lieAlgebra ht) (t.fundamentalModuleGenerator ht i) := by
    rw [parabolicLieSubalgebraRat_eq_lieSpan, LieSubalgebra.lieSpan_le]
    rintro _ ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, hj, rfl⟩)
    · by_cases hji : j = i
      · subst hji; exact ⟨1, by rw [t.lie_lieBasis_h_fundamentalModuleGenerator_self, one_smul]⟩
      · exact ⟨0, by rw [t.lie_lieBasis_h_fundamentalModuleGenerator_of_ne ht hji, zero_smul]⟩
    · exact ⟨0, by rw [t.lie_lieBasis_e_fundamentalModuleGenerator, zero_smul]⟩
    · exact ⟨0, by rw [t.lie_lieBasis_f_fundamentalModuleGenerator_of_ne ht hj, zero_smul]⟩
  obtain ⟨q, hq⟩ := hle (chevalleySystem_mem_parabolicLieSubalgebraRat t ht hγ)
  refine ⟨q, ?_⟩; change scMod (scRootOp γ (scHighest i)) = q • scMod (scHighest i)
  rw [scRootOp_coe]
  exact (DirectSum.lof_lie ℚ (Fin t.rank) (t.lieAlgebra ht) (t.fundamentalModule ht) i
    (t.chevalleySystem ht γ) (t.fundamentalModuleGenerator ht i)).symm.trans <|
    (congrArg (DirectSum.lof ℚ (Fin t.rank) (t.fundamentalModule ht) i) hq).trans (map_smul _ _ _)

private theorem mulVec_scRootOp (K : Type u) [Field K] [CharZero K] (γ : Fin t.numRoots)
    (w : (t.scChevalleyDatum ht).lattice) :
    lieRepMatrix (t.scChevalleyDatum ht) K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ) *ᵥ
        (fun r ↦ ((t.scChevalleyDatum ht).basis.repr w r : K)) =
      fun r ↦ ((t.scChevalleyDatum ht).basis.repr (scRootOp γ w) r : K) := by
  ext r; rw [lieRepMatrix_chevalleySystem, Matrix.mulVec, dotProduct]
  have h := congrFun (LinearMap.toMatrix_mulVec_repr (t.scChevalleyDatum ht).basis
    (t.scChevalleyDatum ht).basis (scRootOp γ) w) r
  rw [← h, Matrix.mulVec, dotProduct, Int.cast_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by simp [scRootOp]

private theorem infinite_flagTupleOrbit_sc_maximal_four
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (i : Fin t.rank) :
    Infinite (MulAction.orbitRel.Quotient ((t.scChevalleyDatum ht).points K)
      (Fin 4 → (t.scChevalleyDatum ht).points K ⧸
        (t.scChevalleyDatum ht).standardParabolic K ({i}ᶜ))) := by
  let D := t.scChevalleyDatum ht; let P := D.standardParabolic K ({i}ᶜ)
  let mat (g : D.points K) : Matrix (Fin D.dim) (Fin D.dim) K := (g : GL (Fin D.dim) K)
  let rootMat (γ : Fin t.numRoots) := lieRepMatrix D K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ)
  let w₀ : D.lattice := scHighest i; let w₁ : D.lattice := scRootOp (t.negSimpleIndex ht i) w₀
  let v₀ : Fin D.dim → K := fun r ↦ (D.basis.repr w₀ r : K)
  let v₁ : Fin D.dim → K := fun r ↦ (D.basis.repr w₁ r : K)
  have hv₀_ne : v₀ ≠ 0 := fun hv0 ↦
    (t.isHighestWeightVector_lof_fundamentalModuleGenerator ht i).ne_zero
      (congrArg Subtype.val (D.basis.repr.injective (Finsupp.ext fun r ↦ Int.cast_injective
        (by simpa only [v₀, map_zero, Finsupp.coe_zero, Pi.zero_apply, Int.cast_zero] using
          congrFun hv0 r)) : w₀ = 0))
  have hEi_v₀ : rootMat (t.simpleIndex ht i) *ᵥ v₀ = 0 := by
    rw [mulVec_scRootOp, scRootOp_simple_highest i]
    ext r; simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply, Int.cast_zero]
  have hEi_v₁ : rootMat (t.simpleIndex ht i) *ᵥ v₁ = v₀ := by
    rw [mulVec_scRootOp, scRootOp_simple_lowered i]
  have hFi_v₀ : rootMat (t.negSimpleIndex ht i) *ᵥ v₀ = v₁ := mulVec_scRootOp ..
  have hFi_v₁ : rootMat (t.negSimpleIndex ht i) *ᵥ v₁ = 0 := by
    rw [mulVec_scRootOp, scRootOp_negSimple_lowered i]
    ext r; simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply, Int.cast_zero]
  have hlin_ind (a b : K) (hab : a • v₀ + b • v₁ = 0) : a = 0 ∧ b = 0 := by
    have h1 := congrArg (rootMat (t.simpleIndex ht i) *ᵥ ·) hab
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hEi_v₀, hEi_v₁,
      smul_zero, zero_add, Matrix.mulVec_zero] at h1
    have hb : b = 0 := (smul_eq_zero.mp h1).resolve_right hv₀_ne
    rw [hb, zero_smul, add_zero] at hab
    exact ⟨(smul_eq_zero.mp hab).resolve_right hv₀_ne, hb⟩
  have hP_scale : ∀ p ∈ P, ∃ c : Kˣ, mat p *ᵥ v₀ = (c : K) • v₀ := by
    suffices hle : P ≤ lineStab (D.points K) v₀ from fun p hp ↦ hle hp
    have hroot_mem (γ : Fin t.numRoots) (hγ : γ ∈ parabolicRoots t ht ({i}ᶜ))
        (u : Multiplicative K) : D.rootSubgroupPoints γ K u ∈ lineStab (D.points K) v₀ := ⟨1, by
      rw [Units.val_one, one_smul]; change mat (D.rootSubgroupPoints γ K u) *ᵥ v₀ = v₀
      rw [show mat (D.rootSubgroupPoints γ K u) = IsNilpotent.exp (toAdd u • rootMat γ) by
        rw [← ofAdd_toAdd u]; exact coe_rootSubgroupPoints_eq_exp D K γ (toAdd u)]
      have hnil := isNilpotent_lieRepMatrix_chevalleySystem D K γ
      obtain ⟨q, hval⟩ := scRootOp_parabolic_highest i hγ
      have hAw : rootMat γ *ᵥ v₀ = (q : K) • v₀ := by
        rw [mulVec_scRootOp]; ext r
        have hr := congrArg (fun z ↦ (ratBasis D).repr z r) hval
        rw [ratBasis_repr_lattice, map_smul, Finsupp.coe_smul, Pi.smul_apply,
          ratBasis_repr_lattice, smul_eq_mul] at hr
        simpa only [v₀, w₀, Pi.smul_apply, smul_eq_mul, Rat.cast_intCast, Rat.cast_mul] using
          congrArg (Rat.cast (K := K)) hr
      have hq0 : (q : K) = 0 := by
        obtain ⟨k, hk⟩ := hnil
        have hpow : ∀ m : ℕ, (rootMat γ ^ m) *ᵥ v₀ = (q : K) ^ m • v₀ := fun m ↦ by
          induction m with
          | zero => simp [Matrix.one_mulVec]
          | succ m ih =>
            rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hAw, smul_smul,
              ← pow_succ]
        exact eq_zero_of_pow_eq_zero ((smul_eq_zero.mp (by
          rw [← hpow k, hk, Matrix.zero_mulVec])).resolve_right hv₀_ne)
      have hA0 : (toAdd u • rootMat γ) *ᵥ v₀ = 0 := by
        rw [Matrix.smul_mulVec, hAw, hq0, zero_smul, smul_zero]
      rw [exp_mulVec_of_sq_eq_zero (hnil.smul _) (by rw [hA0, Matrix.mulVec_zero]), hA0, add_zero]⟩
    rw [D.standardParabolic_le_iff K, D.borelSubgroup_le_iff K]
    refine ⟨⟨fun γ hγ u ↦ hroot_mem γ
        (mem_parabolicRoots_of_isPos t ht ((mem_posRoots _ _ _).mp hγ)) u, fun s ↦ ⟨s i, ?_⟩⟩,
      fun j hj u ↦ hroot_mem _ (negSimpleIndex_mem_parabolicRoots t ht hj) u⟩
    have hwt_v₀ := torusPoints_mulVec_of_isCartanWeightVector D K
      (fun a ↦ by simp [D, scChevalleyDatum_coordinateWeight, scChevalleyDatum_weight])
      (w := w₀) (wt := Pi.single i 1) (TauCeti.UniversalEnvelopingAlgebra.isCartanWeightVector_lof
        (t.isCartanWeightVector_fundamentalModuleGenerator ht i)) s
    rw [Finset.prod_eq_single i (fun j _ hji ↦ by rw [Pi.single_eq_of_ne hji, zpow_zero])
      (fun hi' ↦ absurd (Finset.mem_univ i) hi'), Pi.single_eq_same, zpow_one] at hwt_v₀
    exact hwt_v₀
  have hxneg_v₀ (c : K) :
      mat (D.rootSubgroupPoints (t.negSimpleIndex ht i) K (ofAdd c)) *ᵥ v₀ = v₀ + c • v₁ := by
    have hnil := (isNilpotent_lieRepMatrix_chevalleySystem D K (t.negSimpleIndex ht i)).smul c
    rw [show mat (D.rootSubgroupPoints (t.negSimpleIndex ht i) K (ofAdd c)) =
      IsNilpotent.exp (c • rootMat (t.negSimpleIndex ht i)) from coe_rootSubgroupPoints_eq_exp ..,
      exp_mulVec_of_sq_eq_zero hnil (by
        change (c • rootMat _) *ᵥ ((c • rootMat _) *ᵥ v₀) = 0
        rw [Matrix.smul_mulVec, Matrix.smul_mulVec, hFi_v₀, Matrix.mulVec_smul, hFi_v₁,
          smul_zero, smul_zero]), Matrix.smul_mulVec, hFi_v₀]
  have hwi_v₀ : mat (D.weylElement (t.simpleIndex ht i) K 1) *ᵥ v₀ = -v₁ := by
    have hnil := (isNilpotent_lieRepMatrix_chevalleySystem D K (t.simpleIndex ht i)).smul (1 : K)
    have hxp : mat (D.rootSubgroupPoints (t.simpleIndex ht i) K (ofAdd (1 : K))) =
        IsNilpotent.exp ((1 : K) • rootMat (t.simpleIndex ht i)) := coe_rootSubgroupPoints_eq_exp ..
    have hxp0 : mat (D.rootSubgroupPoints (t.simpleIndex ht i) K (ofAdd (1 : K))) *ᵥ v₀ = v₀ := by
      rw [hxp, exp_mulVec_of_sq_eq_zero hnil (by rw [one_smul, hEi_v₀, Matrix.mulVec_zero]),
        one_smul, hEi_v₀, add_zero]
    have hxp1 : mat (D.rootSubgroupPoints (t.simpleIndex ht i) K (ofAdd (1 : K))) *ᵥ v₁ =
        v₁ + v₀ := by
      rw [hxp, exp_mulVec_of_sq_eq_zero hnil (by rw [one_smul, hEi_v₁, hEi_v₀]), one_smul, hEi_v₁]
    rw [D.weylElement_def]; simp only [mat, Units.val_one, inv_one, ← DynkinType.negSimpleIndex_def,
      Subgroup.coe_mul, Units.val_mul, ← Matrix.mulVec_mulVec]
    rw [hxp0, hxneg_v₀ (-1), neg_one_smul, ← sub_eq_add_neg, Matrix.mulVec_sub, hxp0, hxp1]; abel
  let tup : K → Fin 4 → D.points K := fun c ↦
    ![1, D.weylElement (t.simpleIndex ht i) K 1,
      D.rootSubgroupPoints (t.negSimpleIndex ht i) K (ofAdd (1 : K)),
      D.rootSubgroupPoints (t.negSimpleIndex ht i) K (ofAdd c)]
  refine Infinite.of_injective
    (fun c ↦ (Quotient.mk'' (fun k : Fin 4 ↦ (tup c k : D.points K ⧸ P)) :
      MulAction.orbitRel.Quotient (D.points K) (Fin 4 → D.points K ⧸ P))) fun c₁ c₂ hEq ↦ ?_
  obtain ⟨g, hg⟩ := Quotient.exact' hEq
  have hslot (k : Fin 4) :
      ∃ μ : Kˣ, mat g *ᵥ (mat (tup c₂ k) *ᵥ v₀) = (μ : K) • (mat (tup c₁ k) *ᵥ v₀) := by
    have hk : (g * tup c₂ k : D.points K) = (tup c₁ k : D.points K ⧸ P) := congrFun hg k
    obtain ⟨μ, hμ⟩ := hP_scale _ (QuotientGroup.eq.mp hk.symm)
    refine ⟨μ, ?_⟩
    simpa only [mat, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, Matrix.mulVec_mulVec,
      Matrix.mulVec_smul, ← Units.val_mul, mul_inv_cancel_left] using
      congrArg (mat (tup c₁ k) *ᵥ ·) hμ
  obtain ⟨μ₀, h₀⟩ := hslot 0; obtain ⟨μ₁, h₁⟩ := hslot 1
  obtain ⟨μ₂, h₂⟩ := hslot 2; obtain ⟨μ₃, h₃⟩ := hslot 3
  simp only [tup, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hwi_v₀, hxneg_v₀,
    one_smul, show mat 1 = 1 by simp [mat], Matrix.one_mulVec] at h₀ h₁ h₂ h₃
  have hgv₁ : mat g *ᵥ v₁ = (μ₁ : K) • v₁ := by
    rw [Matrix.mulVec_neg, smul_neg] at h₁; exact neg_inj.mp h₁
  have h02 := hlin_ind ((μ₀ : K) - μ₂) ((μ₁ : K) - μ₂) (by
    rw [Matrix.mulVec_add, h₀, hgv₁, smul_add] at h₂
    simpa [sub_smul, sub_add_sub_comm] using sub_eq_zero.mpr h₂)
  have hμ1 : (μ₁ : K) = μ₀ := by rw [sub_eq_zero.mp h02.2, sub_eq_zero.mp h02.1]
  have h03 := hlin_ind ((μ₀ : K) - μ₃) (c₂ * (μ₀ : K) - (μ₃ : K) * c₁) (by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, h₀, hgv₁, hμ1, smul_smul, smul_add, smul_smul] at h₃
    simpa [sub_smul, sub_add_sub_comm] using sub_eq_zero.mpr h₃)
  have hc_eq : c₂ * (μ₀ : K) = (μ₀ : K) * c₁ := by
    have h1 := sub_eq_zero.mp h03.1; have h2 := sub_eq_zero.mp h03.2; rwa [← h1] at h2
  rw [mul_comm] at hc_eq; exact (mul_left_cancel₀ μ₀.ne_zero hc_eq).symm

/-- Over an algebraically closed field of characteristic `0`, for every Chevalley datum `D`, every
proper standard parabolic `J ≠ Set.univ`, and every `n ≥ 4`, `(G(K) / P_J(K))^n` has infinitely
many diagonal `G(K)`-orbits. -/
theorem infinite_flagTupleOrbit_of_ge_four
    (D : ChevalleyDatum t ht) (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    {J : Set (Fin t.rank)} (hJ : J ≠ Set.univ) {n : ℕ} (hn : 4 ≤ n) :
    Infinite (MulAction.orbitRel.Quotient (D.points K)
      (Fin n → D.points K ⧸ D.standardParabolic K J)) := by
  rw [infinite_flagTupleOrbit_iff_of_datum D (t.scChevalleyDatum ht) K J n]
  obtain ⟨i, hi⟩ : ∃ i : Fin t.rank, i ∉ J := by
    by_contra hall; push Not at hall; exact hJ (Set.eq_univ_iff_forall.mpr hall)
  have hsub : J ⊆ ({i}ᶜ : Set (Fin t.rank)) := fun j hj hji ↦ hi (hji ▸ hj)
  let Dsc := t.scChevalleyDatum ht
  let π : (Fin n → Dsc.points K ⧸ Dsc.standardParabolic K J) →
      (Fin 4 → Dsc.points K ⧸ Dsc.standardParabolic K ({i}ᶜ)) :=
    fun x k ↦ Subgroup.quotientMapOfLE (Dsc.standardParabolic_mono K hsub) (x (Fin.castLE hn k))
  have hπ_smul (g : Dsc.points K) (x : Fin n → Dsc.points K ⧸ Dsc.standardParabolic K J) :
      π (g • x) = g • π x := funext fun k ↦ by
    change Subgroup.quotientMapOfLE (Dsc.standardParabolic_mono K hsub) (g • x (Fin.castLE hn k)) =
      g • Subgroup.quotientMapOfLE (Dsc.standardParabolic_mono K hsub) (x (Fin.castLE hn k))
    generalize x (Fin.castLE hn k) = c
    exact QuotientGroup.induction_on c fun a ↦ by
      simp only [MulAction.Quotient.smul_mk, Subgroup.quotientMapOfLE_apply_mk]
  have : Infinite (MulAction.orbitRel.Quotient (Dsc.points K)
      (Fin 4 → Dsc.points K ⧸ Dsc.standardParabolic K ({i}ᶜ))) :=
    infinite_flagTupleOrbit_sc_maximal_four K i
  let qπ : MulAction.orbitRel.Quotient (Dsc.points K)
        (Fin n → Dsc.points K ⧸ Dsc.standardParabolic K J) →
      MulAction.orbitRel.Quotient (Dsc.points K)
        (Fin 4 → Dsc.points K ⧸ Dsc.standardParabolic K ({i}ᶜ)) :=
    Quotient.lift (fun x ↦ Quotient.mk'' (π x)) fun _ y ⟨g, hg⟩ ↦
      Quotient.sound' ⟨g, (hπ_smul g y).symm.trans (congrArg π hg)⟩
  refine Infinite.of_surjective qπ fun q ↦ Quotient.inductionOn' q fun y ↦ ?_
  choose g hg using fun k : Fin 4 ↦ QuotientGroup.mk_surjective (y k)
  let x : Fin n → Dsc.points K ⧸ Dsc.standardParabolic K J := fun k ↦
    if hk : k.val < 4 then (g ⟨k.val, hk⟩ : Dsc.points K ⧸ Dsc.standardParabolic K J)
    else ((1 : Dsc.points K) : Dsc.points K ⧸ Dsc.standardParabolic K J)
  refine ⟨Quotient.mk'' x, ?_⟩
  change Quotient.mk'' (π x) = Quotient.mk'' y
  congr 1; exact funext fun k ↦ by simpa [π, x, k.isLt] using hg k

end QuadrupleFlagObstruction

end TauCeti.DynkinType.ChevalleyDatum
