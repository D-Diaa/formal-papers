/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Matroid.OrlikSolomon.Character
public import PaperLib.RepresentationTheory.Symmetric.OuterInduction

/-!
# Orlik–Solomon Algebra: Boolean Matroid Characters and Witnesses

Computes the $S_m$-character of the Orlik–Solomon representation `PaperLib.Matroid.osFDRep` on the
Boolean matroid `Matroid.freeOn (Set.univ : Set (Fin m))`, identifies it with the outer induction
product `TauCeti.ClassFunction.outerIndProd` of the trivial and sign class functions, and records
non-vacuity dimension witnesses on $B_2$ and $U_{2,3}$.

## Main definitions

- `PaperLib.Matroid.trivialClassFunction`, `PaperLib.Matroid.signClassFunction`,
  `PaperLib.Matroid.permSubtype`, `PaperLib.Matroid.permRestrictSign`: class functions and
  restricted-permutation signs on `Finset`.

## Main results

- `PaperLib.Matroid.character_osFDRep_freeOn`: fixed-flat character formula for `S_m` on `B_m`.
- `PaperLib.Matroid.character_osFDRep_freeOn_eq_outerIndProd`: identification of the degree-`b`
  character of `S_{a + b}` on $B_{a + b}$ with `1 ⊛ sgn`.
- `PaperLib.Matroid.finrank_osPiece_freeOn_two`,
  `PaperLib.Matroid.finrank_osPiece_unif_two_three`: concrete Orlik–Solomon dimension witnesses
  on $B_2$ and $U_{2,3}$.

## References

- P. Orlik and L. Solomon, *Combinatorics and topology of complements of hyperplanes*,
  Invent. Math. 56 (1980), 167–189, DOI `10.1007/BF01392549`.
- P. Orlik and H. Terao, *Arrangements of Hyperplanes*, Grundlehren Math. Wiss. 300,
  Springer, 1992, DOI `10.1007/978-3-662-02772-1`.
- J. G. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011,
  DOI `10.1093/acprof:oso/9780198566946.001.0001`.
-/

public section

open Set Function
open scoped Pointwise BigOperators

namespace PaperLib.Matroid

open _root_.Matroid

section BooleanOSAndWitnesses

/-- Trivial class function `1 : G → k` sending every group element to `1`. -/
def trivialClassFunction (k G : Type*) [Semiring k] [Group G] :
    TauCeti.ClassFunction k G where
  val _ := 1
  property := TauCeti.ClassFunction.mem_iff.mpr fun _ _ ↦ rfl

/-- Evaluation of `trivialClassFunction k G` at any group element `g`. -/
@[simp, grind =] theorem trivialClassFunction_apply (k G : Type*) [Semiring k] [Group G] (g : G) :
    (trivialClassFunction k G).1 g = 1 := by rfl

/-- Sign class function `sgn : S_n → k` sending `τ ↦ Equiv.Perm.sign τ`. -/
def signClassFunction (k : Type*) [CommRing k] (n : ℕ) :
    TauCeti.ClassFunction k (Equiv.Perm (Fin n)) where
  val τ := (Equiv.Perm.sign τ : ℤ)
  property := TauCeti.ClassFunction.mem_iff.mpr fun τ₁ τ₂ ↦ by
    have h : Equiv.Perm.sign (τ₂ * τ₁ * τ₂⁻¹) = Equiv.Perm.sign τ₁ := by
      rw [map_mul, map_mul, map_inv, mul_comm (Equiv.Perm.sign τ₂), mul_assoc, mul_inv_cancel,
        mul_one]
    simp [h]

/-- Evaluation of `signClassFunction k n` at a permutation `τ`. -/
@[simp, grind =] theorem signClassFunction_apply (k : Type*) [CommRing k] (n : ℕ)
    (τ : Equiv.Perm (Fin n)) : (signClassFunction k n).1 τ = (Equiv.Perm.sign τ : ℤ) := by rfl

/-- Membership invariance `σ x ∈ S ↔ x ∈ S` for a `σ`-invariant finset `S`. -/
theorem permSubtype_iff {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) {S : Finset α}
    (hS : S.image σ = S) (x : α) : σ x ∈ S ↔ x ∈ S :=
  ⟨fun hx ↦ by obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (hS ▸ hx); exact σ.injective hyx ▸ hy,
   fun hx ↦ hS ▸ Finset.mem_image_of_mem σ hx⟩

/-- Restriction of a permutation `σ : Equiv.Perm α` to a `σ`-invariant finset `S`. -/
def permSubtype {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) {S : Finset α}
    (hS : S.image σ = S) : Equiv.Perm S := σ.subtypePerm (permSubtype_iff σ hS)

/-- Sign of a permutation `σ` restricted to a `σ`-invariant finset `S`, and `0` otherwise. -/
noncomputable def permRestrictSign {α : Type*} [DecidableEq α]
    (σ : Equiv.Perm α) (S : Finset α) : ℂ :=
  if hS : S.image σ = S then ((Equiv.Perm.sign (permSubtype σ hS) : ℤ) : ℂ) else 0

private theorem trace_eq_of_top_eigenvector {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hdim : Module.finrank ℂ V = 1) (T : V →ₗ[ℂ] V) (v : V) (hv : v ≠ 0) (c : ℂ)
    (hTv : T v = c • v) : LinearMap.trace ℂ V T = c := by
  have _ : FiniteDimensional ℂ V := Module.finite_of_finrank_eq_succ hdim
  have htop : Submodule.span ℂ {v} = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hv).trans hdim.symm)
  let φ : ℂ ≃ₗ[ℂ] V :=
    (LinearEquiv.toSpanNonzeroSingleton ℂ V v hv).trans (LinearEquiv.ofTop _ htop)
  have hconj : φ.symm.conj T = c • LinearMap.id := by
    refine LinearMap.ext fun r ↦ ?_
    rw [show r = r • (1 : ℂ) from (smul_eq_mul r 1 ▸ mul_one r).symm, map_smul]
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.smul_apply, LinearMap.id_apply, LinearEquiv.symm_symm]
    have hφ1 : φ 1 = v := by simp [φ]
    rw [hφ1, hTv, ← hφ1, map_smul, φ.symm_apply_apply]; simp [mul_comm]
  rw [← LinearMap.trace_conj' T φ.symm, hconj, map_smul, LinearMap.trace_id]; simp

private theorem extProd_id_ne_zero (i : ℕ) :
    extProd (k := ℂ) i (fun j : Fin i ↦
      (⟨j, by simp⟩ : (freeOn (Set.univ : Set (Fin i))).E)) ≠ 0 := by
  intro h0
  let eqvE : (freeOn (Set.univ : Set (Fin i))).E ≃ Fin i :=
    { toFun := Subtype.val, invFun := fun j ↦ ⟨j, by simp⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
  let e : ((freeOn (Set.univ : Set (Fin i))).E →₀ ℂ) →ₗ[ℂ] (Fin i → ℂ) :=
    (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin i)).toLinearMap.comp (Finsupp.lmapDomain ℂ ℂ eqvE)
  let b := Pi.basisFun ℂ (Fin i)
  let s : Set.powersetCard (Fin i) i := ⟨Finset.univ, Finset.card_fin i⟩
  apply (exteriorPower.ιMulti_family_linearIndependent_ofBasis ℂ i b).ne_zero s; apply Subtype.ext
  let emb := Set.powersetCard.ofFinEmbEquiv.symm s
  let eqv := Equiv.ofBijective emb ⟨emb.injective, Finite.surjective_of_injective emb.injective⟩
  let oi : Fin i ≃o Fin i := eqv.toOrderIso (fun _ _ h ↦ emb.map_rel_iff.mpr h) (fun x y h ↦ by
    have hx : emb (eqv.symm x) = x := eqv.apply_symm_apply x
    have hy : emb (eqv.symm y) = y := eqv.apply_symm_apply y
    exact emb.map_rel_iff.mp (by rw [hx, hy]; exact h))
  have hemb_id : ∀ j : Fin i, emb j = j := fun j ↦
    congrArg (fun f : Fin i ≃o Fin i ↦ f j) (Subsingleton.elim oi (OrderIso.refl (Fin i)))
  have hmap := congrArg (ExteriorAlgebra.map e) h0
  rw [map_zero, extProd_def, ExteriorAlgebra.map_apply_ιMulti] at hmap
  have hfn : (e ∘ fun j : Fin i ↦
      Finsupp.single (⟨j, by simp⟩ : (freeOn (Set.univ : Set (Fin i))).E) (1 : ℂ)) = b ∘ emb := by
    ext j m; change (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin i)
      (Finsupp.lmapDomain ℂ ℂ eqvE (Finsupp.single ⟨j, by simp⟩ 1))) m = (b (emb j)) m
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      Finsupp.linearEquivFunOnFinite_single, hemb_id j, Pi.basisFun_apply]; rfl
  rw [hfn] at hmap; exact hmap

/-- Explicit character formula for the degree-`i` Orlik–Solomon representation of `S_m`
on the Boolean matroid `freeOn (Set.univ : Set (Fin m))`. -/
theorem character_osFDRep_freeOn (m i : ℕ) (σ : Equiv.Perm (Fin m)) :
    (osFDRep (Equiv.Perm (Fin m)) (freeOn (Set.univ : Set (Fin m))) i).character σ =
      ∑ S ∈ Finset.univ.powersetCard i, permRestrictSign σ S := by
  classical
  let M := freeOn (Set.univ : Set (Fin m))
  rw [character_osFDRep_eq_sum_fixed_flats (Equiv.Perm (Fin m)) M σ i]
  have hflat : ∀ S : Finset (Fin m), M.IsFlat (S : Set (Fin m)) := fun S ↦ by
    rw [isFlat_iff_closure_eq, freeOn_closure_eq, Set.inter_univ]
  have hsmul_eq : ∀ S : Finset (Fin m),
      σ • (S : Set (Fin m)) = (S : Set (Fin m)) ↔ S.image σ = S := by
    intro S; rw [← Finset.coe_inj, Finset.coe_image]; rfl
  have hrk_eq : ∀ S : Finset (Fin m), M.rk (S : Set (Fin m)) = S.card := fun S ↦ by
    rw [((freeOn_indep_iff.mpr (Set.subset_univ _)).isBasis_self).rk_eq_ncard,
      Set.ncard_coe_finset]
  have hfilt : (∑ S ∈ Finset.univ.powersetCard i, permRestrictSign σ S) =
      ∑ S ∈ (Finset.univ.powersetCard i).filter (fun S ↦ S.image σ = S), permRestrictSign σ S := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun S hSi hnot ↦ ?_).symm
    exact dite_eq_right fun hσ ↦ hnot (Finset.mem_filter.mpr ⟨hSi, hσ⟩)
  let FSet := {F : M.Flat // M.rk (F : Set (Fin m)) = i ∧ σ • F = F}
  let SSet := ↥((Finset.univ.powersetCard i).filter (fun S ↦ S.image σ = S))
  let eFS : FSet ≃ SSet :=
    { toFun := fun F ↦
        have hFc : (F.1 : Set (Fin m)).toFinset.card = i := by
          have := F.2.1; rwa [← Set.coe_toFinset (F.1 : Set (Fin m)), hrk_eq] at this
        have hFi : (F.1 : Set (Fin m)).toFinset.image σ = (F.1 : Set (Fin m)).toFinset :=
          (hsmul_eq _).mp (by rw [Set.coe_toFinset]; exact congrArg SetLike.coe F.2.2)
        ⟨(F.1 : Set (Fin m)).toFinset, Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hFc⟩, hFi⟩⟩
      invFun := fun S ↦
        have hS := Finset.mem_filter.mp S.2
        ⟨⟨S.1, hflat S.1⟩, (hrk_eq S.1).trans (Finset.mem_powersetCard.mp hS.1).2,
          SetLike.coe_injective ((hsmul_eq S.1).mpr hS.2)⟩
      left_inv := fun F ↦ Subtype.ext (SetLike.coe_injective (Set.coe_toFinset _))
      right_inv := fun S ↦ Subtype.ext (by ext x; simp) }
  refine (Fintype.sum_equiv eFS
    (fun F : FSet ↦ (osFDRep (MulAction.stabilizer (Equiv.Perm (Fin m)) F.1)
      (M ↾ (F.1 : Set (Fin m))) i).character ⟨σ, MulAction.mem_stabilizer_iff.mpr F.2.2⟩)
    (fun S : SSet ↦ permRestrictSign σ S.1) fun F ↦ ?_).trans ?_
  · let S := (F.1 : Set (Fin m)).toFinset
    have hScard : S.card = i := by
      have := F.2.1; rwa [← Set.coe_toFinset (F.1 : Set (Fin m)), hrk_eq] at this
    have hSimg : S.image σ = S :=
      (hsmul_eq _).mp (by rw [Set.coe_toFinset]; exact congrArg SetLike.coe F.2.2)
    have hmemSF : ∀ a : Fin m, a ∈ S ↔ a ∈ (F.1 : Set (Fin m)) := fun _ ↦ Set.mem_toFinset
    let eS : Fin i ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
    let eqv : (freeOn (Set.univ : Set (Fin i))).E ≃ (M ↾ (F.1 : Set (Fin m))).E :=
      { toFun := fun x ↦ ⟨(eS x.1).1, (hmemSF _).mp (eS x.1).2⟩
        invFun := fun y ↦ ⟨eS.symm ⟨y.1, (hmemSF _).mpr y.2⟩, by simp⟩
        left_inv := fun x ↦ Subtype.ext (eS.symm_apply_apply x.1)
        right_inv := fun y ↦
          Subtype.ext (by dsimp; exact congrArg Subtype.val (eS.apply_symm_apply _)) }
    let eIso : (freeOn (Set.univ : Set (Fin i))).Iso (M ↾ (F.1 : Set (Fin m))) :=
      Matroid.Iso.ofForallIndep eqv fun I ↦ by
        simp only [M, freeOn_indep_iff, restrict_indep_iff]
        refine ⟨fun _ ↦ ⟨Set.subset_univ _, ?_⟩, fun _ ↦ Set.subset_univ _⟩
        rintro _ ⟨b, _, rfl⟩; exact b.2
    have hdim : Module.finrank ℂ (OSPiece ℂ (M ↾ (F.1 : Set (Fin m))) i) = 1 := by
      rw [← (osMapOfIso ℂ eIso i).finrank_eq, finrank_osPiece_freeOn, Nat.choose_self]
    let f₀ : Fin i → (M ↾ (F.1 : Set (Fin m))).E := fun j ↦ ⟨(eS j).1, (hmemSF _).mp (eS j).2⟩
    let v : OSPiece ℂ (M ↾ (F.1 : Set (Fin m))) i :=
      Submodule.Quotient.mk ⟨extProd (k := ℂ) i f₀, extProd_mem_extGrade ℂ _ f₀⟩
    have hv : v ≠ 0 := by
      intro hv0; have hmap0 := congrArg (osMapOfIso ℂ eIso.symm i) hv0; rw [map_zero] at hmap0
      have hfree : osMapOfIso ℂ eIso.symm i v = Submodule.Quotient.mk
          ⟨extProd (k := ℂ) i fun j : Fin i ↦ (⟨j, by simp⟩ : (freeOn (Set.univ : Set (Fin i))).E),
            extProd_mem_extGrade ℂ _ _⟩ := by
        rw [osMapOfIso_apply_mk]; apply osPiece_mk_eq
        change ExteriorAlgebra.map (isoLinMap ℂ eIso.symm) (extProd (k := ℂ) i f₀) = _
        rw [isoAlgMap_extProd]
        have hfun : eIso.symm.toEquiv ∘ f₀ =
            fun j : Fin i ↦ (⟨j, by simp⟩ : (freeOn (Set.univ : Set (Fin i))).E) := by
          refine funext fun j ↦ Subtype.ext ?_
          dsimp only [Function.comp_apply, eIso]
          rw [Matroid.Iso.symm_toEquiv, Matroid.Iso.ofForallIndep_toEquiv]
          dsimp only [eqv, Equiv.coe_fn_symm_mk, f₀]
          rw [Subtype.coe_eta, eS.symm_apply_apply]
        rw [hfun]
      rw [hfree, Submodule.Quotient.mk_eq_zero, osRel_freeOn_eq_bot, Submodule.mem_bot,
        Subtype.ext_iff] at hmap0
      exact extProd_id_ne_zero i hmap0
    let τ : Equiv.Perm (Fin i) := eS.symm.permCongr (permSubtype σ hSimg)
    have hact : osRepresentation ℂ (MulAction.stabilizer (Equiv.Perm (Fin m)) F.1)
        (M ↾ (F.1 : Set (Fin m))) i ⟨σ, MulAction.mem_stabilizer_iff.mpr F.2.2⟩ v =
        ((Equiv.Perm.sign (permSubtype σ hSimg) : ℤ) : ℂ) • v := by
      change osMapOfIso ℂ (isoOfAction (M ↾ (F.1 : Set (Fin m))) _) i (Submodule.Quotient.mk _) =
        ((Equiv.Perm.sign (permSubtype σ hSimg) : ℤ) : ℂ) • Submodule.Quotient.mk _
      rw [osMapOfIso_apply_mk, ← Submodule.Quotient.mk_smul]; apply osPiece_mk_eq
      change ExteriorAlgebra.map (isoLinMap ℂ _) (extProd (k := ℂ) i f₀) =
        ((Equiv.Perm.sign (permSubtype σ hSimg) : ℤ) : ℂ) • extProd (k := ℂ) i f₀
      rw [isoAlgMap_extProd]
      have hcomp : (isoOfAction (M ↾ (F.1 : Set (Fin m)))
          (⟨σ, MulAction.mem_stabilizer_iff.mpr F.2.2⟩ :
            MulAction.stabilizer (Equiv.Perm (Fin m)) F.1)).toEquiv ∘ f₀ = f₀ ∘ τ := by
        refine funext fun j ↦ Subtype.ext ?_
        dsimp only [Function.comp_apply]
        rw [isoOfAction_toEquiv_apply]
        dsimp only [f₀, τ, permSubtype, Equiv.permCongr_apply]
        simp [eS.apply_symm_apply]
      rw [hcomp, extProd_perm, Units.smul_def, ← Int.cast_smul_eq_zsmul (R := ℂ),
        Equiv.Perm.sign_permCongr]
    rw [character_osFDRep_eq_trace, trace_eq_of_top_eigenvector hdim _ v hv _ hact]
    change ((Equiv.Perm.sign (permSubtype σ hSimg) : ℤ) : ℂ) = permRestrictSign σ S
    rw [permRestrictSign, dite_eq_left hSimg]
  · rw [Finset.sum_coe_sort ((Finset.univ.powersetCard i).filter (fun S ↦ S.image σ = S))
      (permRestrictSign σ), ← hfilt]

private lemma finBlockSubgroup_of_natAdd_le {a b : ℕ} (h : Equiv.Perm (Fin (a + b)))
    (hR : ∀ j : Fin b, a ≤ (h (Fin.natAdd a j) : ℕ)) : h ∈ Equiv.Perm.finBlockSubgroup a b := by
  let fR : Fin b → Fin b := fun j ↦ ⟨(h (Fin.natAdd a j) : ℕ) - a, by have := hR j; omega⟩
  have hfR_inj : Function.Injective fR := fun j₁ j₂ heq ↦
    Fin.natAdd_injective b a (h.injective (Fin.ext (by
      have h1 := hR j₁; have h2 := hR j₂
      have hv := congrArg Fin.val heq; dsimp [fR] at hv; omega)))
  let τR := Equiv.ofBijective fR (Finite.injective_iff_bijective.mp hfR_inj)
  have hL : ∀ i : Fin a, (h (Fin.castAdd b i) : ℕ) < a := fun i ↦ by
    by_contra! hge
    obtain ⟨j, hj⟩ := τR.surjective ⟨(h (Fin.castAdd b i) : ℕ) - a, by omega⟩
    have heq : h (Fin.natAdd a j) = h (Fin.castAdd b i) := Fin.ext (by
      have := congrArg Fin.val hj; dsimp [τR, fR] at this; have := hR j; omega)
    have := congrArg Fin.val (h.injective heq); simp at this; omega
  let fL : Fin a → Fin a := fun i ↦ ⟨(h (Fin.castAdd b i) : ℕ), hL i⟩
  have hfL_inj : Function.Injective fL := fun i₁ i₂ heq ↦
    Fin.castAdd_injective a b (h.injective (Fin.ext (congrArg (fun x : Fin a ↦ (x : ℕ)) heq)))
  let τL := Equiv.ofBijective fL (Finite.injective_iff_bijective.mp hfL_inj)
  refine Equiv.Perm.mem_finBlockSubgroup_iff.mpr ⟨(τL, τR), Equiv.ext fun x ↦ ?_⟩
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective x
  · exact Fin.ext (by simp [τL, fL])
  · exact Fin.ext (by have := hR j; simp [τR, fR]; omega)

private lemma exists_perm_image_natAdd_eq {a b : ℕ} {S : Finset (Fin (a + b))}
    (hS : S ∈ Finset.univ.powersetCard b) :
    ∃ π : Equiv.Perm (Fin (a + b)), Finset.univ.image (π ∘ Fin.natAdd a) = S := by
  have hSc : S.card = b := (Finset.mem_powersetCard.mp hS).2
  let eR : Fin b ≃ S := (Fintype.equivFinOfCardEq (by simp [hSc])).symm
  let eL : Fin a ≃ ↥(S : Set (Fin (a + b)))ᶜ := (Fintype.equivFinOfCardEq (by
    have hc := Fintype.card_compl_set (S : Set (Fin (a + b)))
    have hs : Fintype.card (S : Set (Fin (a + b))) = b := by simp [hSc]
    rw [Fintype.card_fin, hs] at hc; omega)).symm
  let π : Equiv.Perm (Fin (a + b)) :=
    ((finSumFinEquiv.symm.trans (eL.sumCongr eR)).trans (Equiv.sumComm _ _)).trans
      (Equiv.Set.sumCompl (S : Set (Fin (a + b))))
  have hπ : ∀ j : Fin b, π (Fin.natAdd a j) = (eR j).1 := fun j ↦ by simp [π]; rfl
  refine ⟨π, Finset.ext fun y ↦ ?_⟩
  simp only [Finset.mem_image, Finset.mem_univ, Function.comp_apply, true_and, hπ]
  exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (eR j).2,
    fun hy ↦ ⟨eR.symm ⟨y, hy⟩, congrArg Subtype.val (eR.apply_symm_apply ⟨y, hy⟩)⟩⟩

/-- For any `a b : ℕ`, the degree-`b` Orlik–Solomon character of `S_{a + b}` on the Boolean
matroid $B_{a + b}$ equals the outer induction product `1 ⊛ sgn` from $S_a \times S_b$. -/
theorem character_osFDRep_freeOn_eq_outerIndProd (a b : ℕ) (σ : Equiv.Perm (Fin (a + b))) :
    (osFDRep (Equiv.Perm (Fin (a + b))) (freeOn (Set.univ : Set (Fin (a + b)))) b).character σ =
      (TauCeti.ClassFunction.outerIndProd
        (trivialClassFunction ℂ (Equiv.Perm (Fin a)))
        (signClassFunction ℂ b)).1 σ := by
  classical
  let φ := TauCeti.ClassFunction.comap (Equiv.Perm.finSumPermRangeEquiv a b).symm.toMonoidHom
    (TauCeti.ClassFunction.externalProd
      (trivialClassFunction ℂ (Equiv.Perm (Fin a))) (signClassFunction ℂ b))
  let Φ : Equiv.Perm (Fin (a + b)) → Finset (Fin (a + b)) :=
    fun π ↦ Finset.univ.image (π ∘ Fin.natAdd a)
  have hnz : (Nat.card (Equiv.Perm.finBlockSubgroup a b) : ℂ) ≠ 0 := by
    rw [Equiv.Perm.natCard_finBlockSubgroup]
    exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero a.factorial_ne_zero b.factorial_ne_zero)
  rw [TauCeti.ClassFunction.outerIndProd_apply,
    Subgroup.indClassFun_eq_natCard_inv_mul_sum _ (IsUnit.mk0 _ hnz) φ.2,
    ← Finset.sum_fiberwise_of_maps_to (g := Φ) (t := Finset.univ.powersetCard b)
      (fun π _ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_image_of_injective _ (π.injective.comp (Fin.natAdd_injective b a)),
          Finset.card_fin]⟩)]
  have hfib : ∀ S ∈ Finset.univ.powersetCard b,
      (∑ π ∈ Finset.univ.filter (fun π ↦ Φ π = S),
        if h : π⁻¹ * σ * π ∈ Equiv.Perm.finBlockSubgroup a b then φ.1 ⟨π⁻¹ * σ * π, h⟩ else 0) =
      (Nat.card (Equiv.Perm.finBlockSubgroup a b) : ℂ) * permRestrictSign σ S := by
    intro S hS
    obtain ⟨π₀, hπ₀⟩ := exists_perm_image_natAdd_eq hS
    have hbij : (∑ π ∈ Finset.univ.filter (fun π ↦ Φ π = S),
        if h : π⁻¹ * σ * π ∈ Equiv.Perm.finBlockSubgroup a b then φ.1 ⟨π⁻¹ * σ * π, h⟩ else 0) =
        ∑ h : Equiv.Perm.finBlockSubgroup a b,
          if hmem : (π₀ * h.1)⁻¹ * σ * (π₀ * h.1) ∈ Equiv.Perm.finBlockSubgroup a b then
            φ.1 ⟨(π₀ * h.1)⁻¹ * σ * (π₀ * h.1), hmem⟩ else 0 := by
      refine (Finset.sum_bij (fun h _ ↦ π₀ * h.1) (fun h _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by
          rw [← hπ₀]; ext y; simp only [Φ, Finset.mem_image, Finset.mem_univ,
            Function.comp_apply, Equiv.Perm.coe_mul, true_and]
          obtain ⟨⟨τL, τR⟩, hτ⟩ := Equiv.Perm.mem_finBlockSubgroup_iff.mp h.2
          rw [← hτ]
          exact ⟨fun ⟨j, hj⟩ ↦ ⟨τR j, by simpa using hj⟩,
            fun ⟨j, hj⟩ ↦ ⟨τR.symm j, by simpa using hj⟩⟩⟩)
        (fun _ _ _ _ heq ↦ Subtype.ext (mul_left_cancel heq)) (fun π hπ ↦ ?_)
        (fun _ _ ↦ rfl)).symm
      have hΦπ : Φ π = Φ π₀ := (Finset.mem_filter.mp hπ).2.trans hπ₀.symm
      have hmem : π₀⁻¹ * π ∈ Equiv.Perm.finBlockSubgroup a b :=
        finBlockSubgroup_of_natAdd_le (π₀⁻¹ * π) fun j ↦ by
          have hy : π (Fin.natAdd a j) ∈ Φ π₀ := hΦπ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
          obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp hy
          have h1 : (π₀⁻¹ * π) (Fin.natAdd a j) = Fin.natAdd a j' := by
            change π₀⁻¹ (π (Fin.natAdd a j)) = Fin.natAdd a j'
            rw [← hj']; simp
          simp [h1]
      exact ⟨⟨π₀⁻¹ * π, hmem⟩, Finset.mem_univ _, by simp⟩
    rw [hbij]
    have hconst : ∀ h : Equiv.Perm.finBlockSubgroup a b,
        (if hmem : (π₀ * h.1)⁻¹ * σ * (π₀ * h.1) ∈ Equiv.Perm.finBlockSubgroup a b then
          φ.1 ⟨(π₀ * h.1)⁻¹ * σ * (π₀ * h.1), hmem⟩ else 0) = permRestrictSign σ S := by
      intro h
      have hconj : (π₀ * h.1)⁻¹ * σ * (π₀ * h.1) = h.1⁻¹ * (π₀⁻¹ * σ * π₀) * h.1 := by group
      have hiff : (π₀ * h.1)⁻¹ * σ * (π₀ * h.1) ∈ Equiv.Perm.finBlockSubgroup a b ↔
          π₀⁻¹ * σ * π₀ ∈ Equiv.Perm.finBlockSubgroup a b := by
        rw [hconj]; exact ⟨fun hm ↦ by
          have := mul_mem (mul_mem h.2 hm) (inv_mem h.2); simpa [mul_assoc] using this,
          fun hm ↦ mul_mem (mul_mem (inv_mem h.2) hm) h.2⟩
      have hS_iff : π₀⁻¹ * σ * π₀ ∈ Equiv.Perm.finBlockSubgroup a b ↔ S.image σ = S := by
        constructor
        · intro hm; obtain ⟨⟨τL, τR⟩, hτ⟩ := Equiv.Perm.mem_finBlockSubgroup_iff.mp hm
          refine Finset.eq_of_subset_of_card_le ?_
            (by rw [Finset.card_image_of_injective _ σ.injective])
          rintro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hπ₀ ▸ hx)
          have hstep : σ ((π₀ ∘ Fin.natAdd a) j) = π₀ ((π₀⁻¹ * σ * π₀) (Fin.natAdd a j)) := by simp
          rw [hstep, ← hτ, Equiv.Perm.finSumPerm_apply_natAdd, ← hπ₀]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        · intro hSimg
          refine finBlockSubgroup_of_natAdd_le (π₀⁻¹ * σ * π₀) fun j ↦ ?_
          have hy : σ (π₀ (Fin.natAdd a j)) ∈ Φ π₀ := by
            dsimp only [Φ]; rw [hπ₀, ← hSimg]
            exact Finset.mem_image_of_mem σ (hπ₀ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
          obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp hy
          have h1 : (π₀⁻¹ * σ * π₀) (Fin.natAdd a j) = Fin.natAdd a j' := by
            change π₀⁻¹ (σ (π₀ (Fin.natAdd a j))) = Fin.natAdd a j'
            rw [← hj']; simp
          simp [h1]
      by_cases hSimg : S.image σ = S
      · have hm0 : π₀⁻¹ * σ * π₀ ∈ Equiv.Perm.finBlockSubgroup a b := hS_iff.mpr hSimg
        have hm : (π₀ * h.1)⁻¹ * σ * (π₀ * h.1) ∈ Equiv.Perm.finBlockSubgroup a b := hiff.mpr hm0
        rw [dite_eq_left hm, permRestrictSign, dite_eq_left hSimg]
        have hφeq : φ.1 ⟨(π₀ * h.1)⁻¹ * σ * (π₀ * h.1), hm⟩ = φ.1 ⟨π₀⁻¹ * σ * π₀, hm0⟩ := by
          have hsub : (⟨(π₀ * h.1)⁻¹ * σ * (π₀ * h.1), hm⟩ : Equiv.Perm.finBlockSubgroup a b) =
              h⁻¹ * ⟨π₀⁻¹ * σ * π₀, hm0⟩ * h := Subtype.ext hconj
          rw [hsub]; exact TauCeti.ClassFunction.mem_iff.mp φ.2 ⟨π₀⁻¹ * σ * π₀, hm0⟩ h⁻¹
        rw [hφeq]
        obtain ⟨⟨τL, τR⟩, hτ⟩ := Equiv.Perm.mem_finBlockSubgroup_iff.mp hm0
        have hpair :
            (Equiv.Perm.finSumPermRangeEquiv a b).symm ⟨π₀⁻¹ * σ * π₀, hm0⟩ = (τL, τR) := by
          have hsub : (⟨π₀⁻¹ * σ * π₀, hm0⟩ : Equiv.Perm.finBlockSubgroup a b) =
              ⟨Equiv.Perm.finSumPerm τL τR, Equiv.Perm.finSumPerm_mem_finBlockSubgroup τL τR⟩ :=
            Subtype.ext hτ.symm
          rw [hsub, Equiv.Perm.finSumPermRangeEquiv_symm_apply_finSumPerm]
        simp only [φ, TauCeti.ClassFunction.comap_apply, TauCeti.ClassFunction.externalProd_apply,
          MulEquiv.coe_toMonoidHom, hpair, trivialClassFunction_apply, signClassFunction_apply,
          one_mul]
        let eR : Fin b ≃ S := Equiv.ofBijective
          (fun j ↦ ⟨π₀ (Fin.natAdd a j), by
            rw [← hπ₀]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
          ⟨fun _ _ heq ↦ Fin.natAdd_injective b a (π₀.injective (congrArg Subtype.val heq)),
           fun y ↦ by
             obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (by rw [hπ₀]; exact y.2)
             exact ⟨j, Subtype.ext hj⟩⟩
        have hconj_R : permSubtype σ hSimg = eR.permCongr τR := by
          refine Equiv.Perm.ext fun j ↦ Subtype.ext ?_
          have heR : ∀ k : Fin b, (eR k : Fin (a + b)) = π₀ (Fin.natAdd a k) := fun _ ↦ rfl
          have hinv : π₀ (Fin.natAdd a (eR.symm j)) = j.1 := by rw [← heR, eR.apply_symm_apply]
          simp only [Equiv.permCongr_apply, permSubtype, Equiv.Perm.subtypePerm_apply, heR]
          calc σ j.1 = σ (π₀ (Fin.natAdd a (eR.symm j))) := by rw [hinv]
            _ = π₀ ((π₀⁻¹ * σ * π₀) (Fin.natAdd a (eR.symm j))) := by simp
            _ = π₀ (Fin.natAdd a (τR (eR.symm j))) := by
              rw [← hτ, Equiv.Perm.finSumPerm_apply_natAdd]
        rw [hconj_R, Equiv.Perm.sign_permCongr]
      · have hm : ¬ ((π₀ * h.1)⁻¹ * σ * (π₀ * h.1) ∈ Equiv.Perm.finBlockSubgroup a b) :=
          mt (hS_iff.mp ∘ hiff.mp) hSimg
        rw [dite_eq_right hm, permRestrictSign, dite_eq_right hSimg]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hnz, one_mul,
    character_osFDRep_freeOn]

private instance instMulActionTrivialUnit (α : Type*) : MulAction Unit α where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private instance instEquivariantTrivialUnit {α : Type*} (M : Matroid α) :
    let _ := instMulActionTrivialUnit α; Equivariant Unit M :=
  Equivariant.of_trivial M (fun _ _ ↦ rfl)

/-- Non-vacuity witness 1: dimensions of the Orlik–Solomon pieces of the Boolean matroid $B_2$
in degrees `0, 1, 2, 3` are `(1, 2, 1, 0)`. -/
theorem finrank_osPiece_freeOn_two :
    Module.finrank ℂ (OSPiece ℂ (freeOn (Set.univ : Set (Fin 2))) 0) = 1 ∧
    Module.finrank ℂ (OSPiece ℂ (freeOn (Set.univ : Set (Fin 2))) 1) = 2 ∧
    Module.finrank ℂ (OSPiece ℂ (freeOn (Set.univ : Set (Fin 2))) 2) = 1 ∧
    Module.finrank ℂ (OSPiece ℂ (freeOn (Set.univ : Set (Fin 2))) 3) = 0 := by
  simp only [finrank_osPiece_freeOn]; norm_num

/-- Non-vacuity witness 2: dimensions of the Orlik–Solomon pieces of the triangle matroid
$U_{2,3}$ in degrees `0, 1, 2, 3` are `(1, 3, 2, 0)`. -/
theorem finrank_osPiece_unif_two_three :
    Module.finrank ℂ (OSPiece ℂ (unif 2 3) 0) = 1 ∧
    Module.finrank ℂ (OSPiece ℂ (unif 2 3) 1) = 3 ∧
    Module.finrank ℂ (OSPiece ℂ (unif 2 3) 2) = 2 ∧
    Module.finrank ℂ (OSPiece ℂ (unif 2 3) 3) = 0 := by
  have hr : (unif 2 3).rank = 2 := by rw [unif_rank_eq]; decide
  have hL : (unif 2 3).Loopless := by
    rw [loopless_iff_forall_not_isLoop]; intro x _ h
    have hc := unif_isCircuit_iff.mp h.isCircuit; rw [Set.encard_singleton] at hc; norm_num at hc
  have hd0 : Module.finrank ℂ (OSPiece ℂ (unif 2 3) 0) = 1 := by
    rw [(@osPieceZeroEquiv ℂ _ (Fin 3) (unif 2 3) hL).finrank_eq, Module.finrank_self]
  have hd1 : Module.finrank ℂ (OSPiece ℂ (unif 2 3) 1) = 3 := by
    have hbot : osRel ℂ (unif 2 3) 1 = ⊥ :=
      osRel_eq_bot_of_forall_circuit_lt ℂ (unif 2 3) fun C hC ↦ by
        rw [unif_isCircuit_iff.mp hC]; decide
    rw [(Submodule.quotEquivOfEqBot _ hbot).finrank_eq, extGrade_eq_exteriorPower,
      exteriorPower.finrank_eq]
    let eqvU : (unif 2 3).E ≃ Fin 3 :=
      { toFun := Subtype.val, invFun := fun i ↦ ⟨i, by rw [unif_ground]; trivial⟩,
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
    let e : ((unif 2 3).E →₀ ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) :=
      (Finsupp.linearEquivFunOnFinite ℂ ℂ (unif 2 3).E).trans
        (LinearEquiv.funCongrLeft ℂ ℂ eqvU.symm)
    rw [e.finrank_eq, Module.finrank_fin_fun]; decide
  have hd3 : Module.finrank ℂ (OSPiece ℂ (unif 2 3) 3) = 0 := by
    have : Subsingleton (OSPiece ℂ (unif 2 3) 3) :=
      subsingleton_osPiece_of_rank_lt ℂ (unif 2 3) (by omega)
    exact Module.finrank_zero_of_subsingleton
  have hd2 : Module.finrank ℂ (OSPiece ℂ (unif 2 3) 2) = 2 := by
    let _ := instMulActionTrivialUnit (Fin 3)
    let _ := instEquivariantTrivialUnit (unif 2 3)
    have htr := trace_osRepresentation_alternating_sum ℂ Unit (unif 2 3) (by omega) ()
    have hid : ∀ r, osRepresentation ℂ Unit (unif 2 3) r () = LinearMap.id := fun r ↦
      (osRepresentation ℂ Unit (unif 2 3) r).map_one
    simp_rw [hid, LinearMap.trace_id, hr] at htr
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at htr
    norm_num [hd0, hd1] at htr
    have htr' : (Module.finrank ℂ (OSPiece ℂ (unif 2 3) 2) : ℂ) = 2 := by linear_combination htr
    exact_mod_cast htr'
  exact ⟨hd0, hd1, hd2, hd3⟩

end BooleanOSAndWitnesses

end PaperLib.Matroid
