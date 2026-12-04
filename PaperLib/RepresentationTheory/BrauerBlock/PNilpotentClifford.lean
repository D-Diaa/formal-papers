module

public import PaperLib.RepresentationTheory.BrauerBlock.DefectGroup
public import PaperLib.RepresentationTheory.BrauerBlock.HenselianLift
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
public import TauCeti.RepresentationTheory.Induction.Inertia
public import TauCeti.RepresentationTheory.Induction.LiesOver

import PaperLib.RepresentationTheory.BrauerBlock.SchurSplit
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import TauCeti.Algebra.MonoidAlgebra.Basis
import TauCeti.RepresentationTheory.CharacterTable.Degree
import TauCeti.RepresentationTheory.CharacterTable.IdempotentDecomposition
import TauCeti.RepresentationTheory.CharacterTable.IsotypicProjection
import TauCeti.RepresentationTheory.Induction.Clifford.Equivalence
import TauCeti.RepresentationTheory.Induction.Clifford.TensorFactorization
import TauCeti.RepresentationTheory.OfModule
import TauCeti.RepresentationTheory.PGroupInvariants
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Henselian.Integral
import TauCeti.RingTheory.Semisimple.PrimitiveIdempotent

/-!
# Clifford Extensions, Orbit Block Idempotents, and Simple Modules Over Normal $p'$-Subgroups

For algebraically closed $F$ of characteristic $p$ and finite $N$ with $p'$-normal $K_0$ and
$p$-group $N / K_0$, proves $\dim_F U \mid |K_0|$, inertia extensions, and $b_U$ ($l(b) = 1$).

## Main declarations
* `MonoidAlgebra.finrank_dvd_card_of_isSimpleModule`, `FDRep.exists_inertia_extension_of_isPGroup`.
* `MonoidAlgebra.orbitBlockIdempotent`, `MonoidAlgebra.isBlockIdempotent_orbitBlockIdempotent`.
-/

public section

open CategoryTheory
open Representation (asModule asModuleEquiv asAlgebraHom IsIrreducible finrank_dvd_card)
open TauCeti (inertia le_inertia mem_inertia_iff inertia_congr indFDRep finrank_indFDRep
  nonempty_iso_indFDRep conjNormalFDRep conjNormalFDRep_mul conjNormalFDRepFunctor
  conjNormalFDRepEquiv conjNormalFDRepEquiv_functor char_conjNormalFDRep_mk centralIdempotents
  mem_centralIdempotents isIdempotentElem_of_mem_centralIdempotents
  mul_comm_of_mem_centralIdempotents mem_span_singleton_iff_mul_eq_self spanSingletonGenerator
  coe_spanSingletonGenerator coe_apply_eq_mul_apply_generator IsIndecomposableModule
  isIndecomposableModule_iff_nontrivial_and_forall_isIdempotentElem
  isSimpleModule_iff_exists_isPrimitiveIdempotent endAlgEquivSelfOfIsSimpleModule
  exists_isIdempotentElem_eq_of_isIntegral IsProjectiveRep IsProjectiveInertiaExtension
  exists_isProjectiveInertiaExtension nonempty_fdRepIso_iff exists_irreducible_family_conjClasses
  centralIdempotentsOrderIsoFinset mem_centralIdempotentsOrderIsoFinset_iff
  coe_centralIdempotentsOrderIsoFinset_symm_apply)
open TauCeti.Representation (primitiveCentralIdempotent primitiveCentralIdempotent_coeff
  primitiveCentralIdempotent_mul_primitiveCentralIdempotent
  isIdempotentElem_primitiveCentralIdempotent primitiveCentralIdempotent_ne_zero
  primitiveCentralIdempotent_eq_of_nonempty_equiv asAlgebraHom_primitiveCentralIdempotent
  sum_primitiveCentralIdempotent isIrreducible_ofModule'_iff
  asModuleLinearEquivOfEquiv ofModule'AsModuleEquiv equivOfAsModuleLinearEquiv)
open scoped MonoidAlgebra MonoidAlgebra.Conj Pointwise

universe u v w w'

/-! ### 1. Coprime-Characteristic Simple Module Degree Divisibility -/

section CoprimeDegree

private theorem pid_finrank_range_idempotent {R G : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Monoid G] [Finite G] {P : R[G] →ₗ[R] R[G]} (hP : P ∘ₗ P = P) : ∃ r :
    ℕ, ∀ {S : Type*} [Field S] (φ : R →+* S) (P_S : S[G] →ₗ[S] S[G]), P_S ∘ₗ P_S = P_S → (∀ x :
    R[G], MonoidAlgebra.mapRingHom G φ (P x) = P_S (MonoidAlgebra.mapRingHom G φ x)) →
    Module.finrank S (LinearMap.range P_S) = r := by
  classical
  let _ := Fintype.ofFinite G; let Q : R[G] →ₗ[R] R[G] := LinearMap.id - P
  have hPQ (x) : P (P x) = P x := LinearMap.congr_fun hP x
  have hQP (x) : P (Q x) = 0 := by simp [Q, hPQ x]
  have hQQ (x) : Q (Q x) = Q x := by simp [Q, hPQ x]
  obtain ⟨r, b₁⟩ := Submodule.basisOfPid (MonoidAlgebra.basis G R) (LinearMap.range P)
  obtain ⟨s, b₂⟩ := Submodule.basisOfPid (MonoidAlgebra.basis G R) (LinearMap.range Q)
  let splitEquiv : (LinearMap.range P × LinearMap.range Q) ≃ₗ[R] R[G] :=
    { toFun uv := uv.1.1 + uv.2.1, map_add' _ _ := by simp [add_add_add_comm]
      map_smul' _ _ := by simp [smul_add], invFun x := (⟨P x, x, rfl⟩, ⟨Q x, x, rfl⟩)
      left_inv := fun ⟨⟨_, x, rfl⟩, ⟨_, y, rfl⟩⟩ ↦ Prod.ext (Subtype.ext (by simp [hPQ x, hQP y]))
        (Subtype.ext (by have hQx : Q (P x) = 0 := by simp [Q, hPQ x]
                         dsimp only; simp [hQx, hQQ y]))
      right_inv x := by dsimp only; simp [Q] }
  let bR : Module.Basis (Fin r ⊕ Fin s) R R[G] := (b₁.prod b₂).map splitEquiv
  have hcard : Fintype.card (Fin r ⊕ Fin s) = Fintype.card G := ((Module.finrank_eq_card_basis
    (MonoidAlgebra.basis G R)).symm.trans (Module.finrank_eq_card_basis bR)).symm
  refine ⟨r, fun {S} _ φ P_S _ hcomm ↦ ?_⟩; let f : R[G] →+* S[G] := MonoidAlgebra.mapRingHom G φ
  have hspan : (⊤ : Submodule S S[G]) ≤ Submodule.span S (Set.range (f ∘ bR)) := by
    rw [← (MonoidAlgebra.basis G S).span_eq, Submodule.span_le]; rintro _ ⟨g, rfl⟩
    rw [show (MonoidAlgebra.basis G S) g = f (MonoidAlgebra.single g 1) by simp [f]]
    have hg : MonoidAlgebra.single g (1 : R) ∈ Submodule.span R (Set.range bR) := by
      rw [bR.span_eq]; trivial
    refine Submodule.span_induction (by rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩)
      (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy) (fun c x _ hx ↦ ?_) hg
    rw [show f (c • x) = φ c • f x by ext; simp [f, MonoidAlgebra.coeff_mapRingHom]]
    exact Submodule.smul_mem _ (φ c) hx
  let bS := basisOfTopLeSpanOfCardEqFinrank (f ∘ bR) hspan
    (hcard.trans (Module.finrank_eq_card_basis (MonoidAlgebra.basis G S)).symm)
  have hbS_inl (i : Fin r) : P_S (bS (.inl i)) = bS (.inl i) := by
    obtain ⟨x, hx⟩ := (b₁ i).2; simp [bS, bR, splitEquiv, f, ← hcomm, ← hx, hPQ x]
  have hbS_inr (j : Fin s) : P_S (bS (.inr j)) = 0 := by
    obtain ⟨y, hy⟩ := (b₂ j).2; simp [bS, bR, splitEquiv, f, ← hcomm, ← hy, hQP y]
  let v : Fin r → LinearMap.range P_S := fun i ↦ ⟨bS (.inl i), bS (.inl i), hbS_inl i⟩
  have hv_li : LinearIndependent S v := LinearIndependent.of_comp (LinearMap.range P_S).subtype
    (bS.linearIndependent.comp Sum.inl Sum.inl_injective)
  have hv_span : (⊤ : Submodule S (LinearMap.range P_S)) ≤ Submodule.span S (Set.range v) := by
    rintro ⟨_, z, rfl⟩ -; have hz : P_S z = ∑ k, bS.repr z k • P_S (bS k) := by
      conv_lhs => rw [← bS.sum_repr z, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ map_smul P_S _ _
    have hsum_v : (⟨P_S z, z, rfl⟩ : LinearMap.range P_S) = ∑ i, bS.repr z (.inl i) • v i :=
      Subtype.ext <| by change P_S z = ↑(∑ i : Fin r, bS.repr z (.inl i) • v i)
                        rw [Submodule.coe_sum, hz, Fintype.sum_sum_type]; simp [v, hbS_inl, hbS_inr]
    exact hsum_v ▸ Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact (Module.finrank_eq_card_basis (Module.Basis.mk hv_li hv_span)).trans (Fintype.card_fin r)

private noncomputable def mulRightLinearMap (k G : Type*) [CommRing k] [Monoid G] (e : k[G]) :
    k[G] →ₗ[k] k[G] :=
  { toFun x := x * e, map_add' x y := add_mul x y e, map_smul' _ _ := smul_mul_assoc _ _ e }

private noncomputable def mulCornerLinearMap (k G : Type*) [CommRing k] [Monoid G] (e : k[G]) :
    k[G] →ₗ[k] k[G] := { toFun x := e * x * e, map_add' x y := by rw [mul_add, add_mul]
                         map_smul' _ _ := by rw [RingHom.id_apply, mul_smul_comm, smul_mul_assoc] }

private theorem mulRightLinearMap_idem {k G : Type*} [CommRing k] [Monoid G] {e : k[G]}
    (he : IsIdempotentElem e) :
    mulRightLinearMap k G e ∘ₗ mulRightLinearMap k G e = mulRightLinearMap k G e :=
  LinearMap.ext fun x ↦ by change x * e * e = x * e; rw [mul_assoc, he.eq]

private theorem mulCornerLinearMap_idem {k G : Type*} [CommRing k] [Monoid G] {e : k[G]}
    (he : IsIdempotentElem e) :
    mulCornerLinearMap k G e ∘ₗ mulCornerLinearMap k G e = mulCornerLinearMap k G e :=
  LinearMap.ext fun x ↦ by
    change e * (e * x * e) * e = e * x * e; simp only [← mul_assoc, he.eq]; simp [mul_assoc, he.eq]

private theorem range_mulRightLinearMap {S K₀ : Type*} [Field S] [Monoid K₀] {u : S[K₀]}
    (hu : IsIdempotentElem u) : LinearMap.range (mulRightLinearMap S K₀ u) =
      (Ideal.span ({u} : Set S[K₀])).restrictScalars S := by
  ext x; simp only [LinearMap.mem_range, Submodule.restrictScalars_mem,
    mem_span_singleton_iff_mul_eq_self hu]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun h ↦ ⟨x, h⟩⟩
  rw [← hy]; change y * u * u = y * u; rw [mul_assoc, hu.eq]

private noncomputable def endSpanEquivCorner {k G : Type*} [CommRing k] [Monoid G] {e : k[G]}
    (he : IsIdempotentElem e) : Module.End k[G] (Ideal.span ({e} : Set k[G])) ≃ₗ[k]
      LinearMap.range (mulCornerLinearMap k G e) where
  toFun φ := ⟨(φ (spanSingletonGenerator e)).1, (φ (spanSingletonGenerator e)).1, by
    set u := (φ (spanSingletonGenerator e)).1
    have hue := (mem_span_singleton_iff_mul_eq_self he).mp (φ (spanSingletonGenerator e)).2
    have heu : e * u = u := by simpa [coe_spanSingletonGenerator] using
      (coe_apply_eq_mul_apply_generator he φ (spanSingletonGenerator e)).symm
    change e * u * e = u; rw [heu, hue]⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun z := { toFun x := ⟨x.1 * z.1, (mem_span_singleton_iff_mul_eq_self he).mpr <| by
                  obtain ⟨w, hw⟩ := z.2; have hw' : e * w * e = z.1 := hw
                  rw [← hw', mul_assoc, mul_assoc, he.eq]⟩
                map_add' u v := Subtype.ext (add_mul u.1 v.1 z.1)
                map_smul' a u := Subtype.ext (mul_assoc a u.1 z.1) }
  left_inv φ := LinearMap.ext fun x ↦ Subtype.ext (coe_apply_eq_mul_apply_generator he φ x).symm
  right_inv z := Subtype.ext <| by
    obtain ⟨w, hw⟩ := z.2; have hw' : e * w * e = z.1 := hw
    change (spanSingletonGenerator e).1 * z.1 = z.1
    rw [coe_spanSingletonGenerator, ← hw', ← mul_assoc, ← mul_assoc, he.eq]

private theorem isIndecomposableModule_of_finrank_end_eq_one {K A J : Type*} [Field K] [Ring A]
    [Algebra K A] [AddCommGroup J] [Module K J] [Module A J] [IsScalarTower K A J] [Nontrivial J]
    (h : Module.finrank K (Module.End A J) = 1) : IsIndecomposableModule A J := by
  refine isIndecomposableModule_iff_nontrivial_and_forall_isIdempotentElem.mpr ⟨‹_›, fun φ hφ ↦ ?_⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (1 : Module.End A J) one_ne_zero).mp h φ
  have h1 : (c • (1 : Module.End A J)) * (c • 1) = c • 1 := by rw [hc]; exact hφ.eq
  rw [smul_mul_smul_comm, one_mul, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at h1
  have hc2 : c * c = c := sub_eq_zero.mp (h1.resolve_right one_ne_zero)
  rcases mul_eq_zero.mp (by rw [mul_sub, mul_one, sub_eq_zero]; exact hc2 : c * (c - 1) = 0)
    with rfl | hc1
  · exact Or.inl (by rw [← hc, zero_smul])
  · exact Or.inr (by rw [← hc, sub_eq_zero.mp hc1, one_smul])

variable {F : Type u} {K₀ : Type v} {M : Type w} [Field F] [IsAlgClosed F] [Group K₀] [Finite K₀]

/-- When $|K_0| \ne 0$ in $F$, $\dim_F M \mid |K_0|$ for simple $F[K_0]$-modules $M$. -/
theorem MonoidAlgebra.finrank_dvd_card_of_isSimpleModule [NeZero (Nat.card K₀ : F)] [AddCommGroup M]
    [Module F M] [Module F[K₀] M] [IsScalarTower F F[K₀] M] [IsSimpleModule F[K₀] M] :
    Module.finrank F M ∣ Nat.card K₀ := by
  classical
  let _ := Fintype.ofFinite K₀; let _ : Module.Finite F F[K₀] := .of_basis (basis K₀ F)
  have := Algebra.IsSchurSplit.finiteDimensional_of_isSimpleModule (k := F) (A := F[K₀]) M
  rcases CharP.exists F with ⟨p, _⟩; rcases Nat.eq_zero_or_pos p with rfl | hp_pos
  · have := CharP.charP_to_charZero F; have := (isIrreducible_ofModule'_iff M).mpr ‹_›
    exact finrank_dvd_card (Representation.ofModule' (k := F) (G := K₀) M)
  · have : NeZero p := ⟨hp_pos.ne'⟩; have : Fact p.Prime := CharP.char_is_prime_of_pos F p
    let _ : PerfectRing F p := IsAlgClosed.perfectRing F p
    obtain ⟨e, he_prim, ⟨eM⟩⟩ := (isSimpleModule_iff_exists_isPrimitiveIdempotent M).mp ‹_›
    have he := he_prim.isIdempotentElem
    have : IsSimpleModule F[K₀] (Ideal.span ({e} : Set F[K₀])) := IsSimpleModule.congr eM.symm
    have hfin_F : Module.finrank F (LinearMap.range (mulRightLinearMap F K₀ e)) =
        Module.finrank F M := by
      rw [range_mulRightLinearMap he]; exact (eM.symm.restrictScalars F).finrank_eq
    have hend_F : Module.finrank F (LinearMap.range (mulCornerLinearMap F K₀ e)) = 1 := by
      rw [← (endSpanEquivCorner he).finrank_eq, (endAlgEquivSelfOfIsSimpleModule (k := F)
        (A := F[K₀]) (S := Ideal.span ({e} : Set F[K₀]))).toLinearEquiv.finrank_eq,
        Module.finrank_self]
    let R := WittVector p F; have hmax : IsLocalRing.maximalIdeal R = Ideal.span {(p : R)} :=
      (IsLocalRing.eq_maximalIdeal
        (PrincipalIdealRing.isMaximal_of_irreducible (WittVector.irreducible p))).symm
    have : HenselianRing R (IsLocalRing.maximalIdeal R) := by rw [hmax]; infer_instance
    let _ : Algebra R F[K₀] := ((algebraMap F F[K₀]).comp WittVector.constantCoeff).toAlgebra'
      fun c x ↦ Algebra.commutes (WittVector.constantCoeff c) x
    let πAlg : R[K₀] →ₐ[R] F[K₀] :=
      { mapRingHom K₀ WittVector.constantCoeff with
        commutes' r := by
          change mapRingHom K₀ WittVector.constantCoeff (algebraMap R R[K₀] r) =
            algebraMap F F[K₀] (WittVector.constantCoeff r); simp [coe_algebraMap] }
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : R[K₀], mapRingHom K₀ WittVector.constantCoeff x₀ = e :=
      induction_linear e ⟨0, map_zero _⟩
        (fun _ _ ⟨x, hx⟩ ⟨y, hy⟩ ↦ ⟨x + y, by rw [map_add, hx, hy]⟩) fun k c ↦
          let ⟨r, hr⟩ := WittVector.constantCoeff_surjective p c
          ⟨single k r, hr ▸ mapRingHom_single _ k r⟩
    have hkill : ∀ r ∈ IsLocalRing.maximalIdeal R, algebraMap R F[K₀] r = 0 := fun r hr ↦ by
      rw [hmax, ← WittVector.ker_constantCoeff, RingHom.mem_ker] at hr
      change algebraMap F F[K₀] (WittVector.constantCoeff r) = 0; rw [hr, map_zero]
    have : Algebra.IsIntegral R R[K₀] := Algebra.IsIntegral.of_finite R R[K₀]
    obtain ⟨ehat, hehat, hπ_ehat⟩ := exists_isIdempotentElem_eq_of_isIntegral hkill πAlg
      (Algebra.IsIntegral.isIntegral x₀) (hx₀.symm ▸ he)
    have hπ_e : mapRingHom K₀ WittVector.constantCoeff ehat = e := hπ_ehat.trans hx₀
    let K := AlgebraicClosure (FractionRing R); let eb := mapRingHom K₀ (algebraMap R K) ehat
    have heb : IsIdempotentElem eb := hehat.map (mapRingHom K₀ (algebraMap R K))
    obtain ⟨r₁, hr₁⟩ := pid_finrank_range_idempotent (mulRightLinearMap_idem hehat)
    obtain ⟨r₂, hr₂⟩ := pid_finrank_range_idempotent (mulCornerLinearMap_idem hehat)
    have hr₁_F := hr₁ _ _ (mulRightLinearMap_idem he) fun x ↦ by rw [← hπ_e]; exact map_mul _ x ehat
    have hr₁_K := hr₁ _ _ (mulRightLinearMap_idem heb) fun x ↦ map_mul _ x ehat
    have hr₂_F := hr₂ _ _ (mulCornerLinearMap_idem he) fun x ↦ by
      change mapRingHom K₀ _ (ehat * x * ehat) = e * _ * e; rw [map_mul, map_mul, hπ_e]
    have hr₂_K := hr₂ _ _ (mulCornerLinearMap_idem heb) fun x ↦ by
      change mapRingHom K₀ _ (ehat * x * ehat) = eb * _ * eb; rw [map_mul, map_mul]
    let JK := Ideal.span ({eb} : Set K[K₀])
    have hend_K : Module.finrank K (Module.End K[K₀] JK) = 1 :=
      (endSpanEquivCorner heb).finrank_eq.trans (hr₂_K.trans (hr₂_F.symm.trans hend_F))
    have : Nontrivial (Module.End K[K₀] JK) := Module.nontrivial_of_finrank_eq_succ hend_K
    have : Nontrivial JK := ⟨⟨spanSingletonGenerator eb, 0, fun h ↦
      one_ne_zero (α := Module.End K[K₀] JK) (LinearMap.ext fun x ↦ Subtype.ext
        (by rw [coe_apply_eq_mul_apply_generator heb _ x, one_apply_eq_self,
          congrArg Subtype.val h, ZeroMemClass.coe_zero, mul_zero]; rfl))⟩⟩
    have hJK_indec := isIndecomposableModule_of_finrank_end_eq_one hend_K
    have : CharZero R := by
      rcases CharP.exists R with ⟨q, _⟩; rcases CharP.char_is_prime_or_zero R q with hq_prime | rfl
      · have hqp : q = p := (hq_prime.dvd_iff_eq (Fact.out : p.Prime).ne_one).mp <|
          (CharP.cast_eq_zero_iff F p q).mp <| by
            rw [← map_natCast (WittVector.constantCoeff (p := p) (R := F)),
              CharP.cast_eq_zero R q, map_zero]
        have hq0 : (q : R) = 0 := CharP.cast_eq_zero R q
        rw [hqp] at hq0; exact absurd hq0 (WittVector.p_ne_zero p F)
      · exact CharP.charP_to_charZero R
    have : CharZero (FractionRing R) := ⟨fun m n h ↦ CharZero.cast_injective
      (IsFractionRing.injective R (FractionRing R) (by simpa only [map_natCast] using h))⟩
    have : CharZero K := AlgebraicClosure.instCharZero (FractionRing R)
    have : NeZero (Nat.card K₀ : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
    have := hJK_indec.isSimpleModule; have := (isIrreducible_ofModule'_iff JK).mpr ‹_›
    have hsub : Module.finrank K (LinearMap.range (mulRightLinearMap K K₀ eb)) =
        Module.finrank K JK := by rw [range_mulRightLinearMap heb]; rfl
    exact (hsub.symm.trans (hr₁_K.trans (hr₁_F.symm.trans hfin_F))) ▸
      finrank_dvd_card (Representation.ofModule' (k := K) (G := K₀) JK)

/-- For $p \nmid |K_0|$, simple $F[K_0]$-module dimensions divide $|K_0|$. -/
theorem MonoidAlgebra.finrank_dvd_card_of_not_dvd_card (p : ℕ) [CharP F p]
    (hcop : ¬ p ∣ Nat.card K₀) [AddCommGroup M] [Module F M] [Module F[K₀] M]
    [IsScalarTower F F[K₀] M] [IsSimpleModule F[K₀] M] : Module.finrank F M ∣ Nat.card K₀ :=
  have : NeZero (Nat.card K₀ : F) := ⟨mt (CharP.cast_eq_zero_iff F p (Nat.card K₀)).mp hcop⟩
  MonoidAlgebra.finrank_dvd_card_of_isSimpleModule (F := F) (K₀ := K₀) (M := M)

/-- For $p \nmid |K_0|$, $p \nmid \dim_F M$ for simple $F[K_0]$-modules $M$. -/
theorem MonoidAlgebra.not_dvd_finrank_of_isSimpleModule (p : ℕ) [CharP F p]
    (hcop : ¬ p ∣ Nat.card K₀) [AddCommGroup M] [Module F M] [Module F[K₀] M]
    [IsScalarTower F F[K₀] M] [IsSimpleModule F[K₀] M] : ¬ p ∣ Module.finrank F M :=
  fun hd ↦ hcop (hd.trans (finrank_dvd_card_of_not_dvd_card (F := F) (K₀ := K₀) (M := M) p hcop))

/-- Over algebraically closed $F$ with $|K_0| \ne 0$ in $F$, irreducible degrees divide $|K_0|$. -/
theorem Representation.IsIrreducible.finrank_dvd_card_of_neZero {V : Type w}
    [NeZero (Nat.card K₀ : F)] [AddCommGroup V] [Module F V] {ρ : Representation F K₀ V}
    (hρ : IsIrreducible ρ) : Module.finrank F V ∣ Nat.card K₀ := by
  have := (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp hρ
  rw [← (asModuleEquiv ρ).finrank_eq]
  exact MonoidAlgebra.finrank_dvd_card_of_isSimpleModule (F := F) (K₀ := K₀) (M := asModule ρ)

/-- For $p \nmid |K_0|$ and simple $U : \mathrm{FDRep}\,F\,K_0$, $\dim_F U \mid |K_0|$. -/
theorem FDRep.finrank_dvd_card_of_not_dvd_card (p : ℕ) [CharP F p]
    (hcop : ¬ p ∣ Nat.card K₀) (U : FDRep F K₀) [Simple U] : Module.finrank F U ∣ Nat.card K₀ :=
  have : NeZero (Nat.card K₀ : F) := ⟨mt (CharP.cast_eq_zero_iff F p (Nat.card K₀)).mp hcop⟩
  (FDRep.isIrreducible_of_simple U).finrank_dvd_card_of_neZero

/-- For $p \nmid |K_0|$ and simple $U : \mathrm{FDRep}\,F\,K_0$, $p \nmid \dim_F U$. -/
theorem FDRep.not_dvd_finrank_of_not_dvd_card (p : ℕ) [CharP F p]
    (hcop : ¬ p ∣ Nat.card K₀) (U : FDRep F K₀) [Simple U] : ¬ p ∣ Module.finrank F U :=
  fun hd ↦ hcop (hd.trans (U.finrank_dvd_card_of_not_dvd_card p hcop))

end CoprimeDegree

/-! ### 2. Clifford Inertia Extension and Uniqueness for $p$-Power Inertia Quotients -/

section CliffordInertia

private theorem units_eq_one_of_pow_prime_pow {F : Type*} [Field F] (p : ℕ) [Fact p.Prime]
    [CharP F p] {x : Fˣ} {m : ℕ} (h : x ^ (p ^ m) = 1) : x = 1 := Units.ext <| sub_eq_zero.mp <|
  eq_zero_of_pow_eq_zero (n := p ^ m) (by rw [Units.val_one, sub_pow_char_pow, one_pow,
    ← Units.val_pow_eq_pow_val, h, Units.val_one, sub_self])

private theorem action_res_obj_ρ {R : Type u} {G : Type v} {H : Type w} [CommRing R] [Monoid G]
    [Monoid H] (f : H →* G) (S : FDRep R G) (h : H) : FDRep.ρ ((Action.res (FGModuleCat R) f).obj S)
    h = S.ρ (f h) := by
  rw [← FDRep.hom_hom_action_ρ, ← FDRep.hom_hom_action_ρ, Action.res_obj_ρ]
  exact congrArg (fun u : End S.V ↦ u.asHom.hom.hom) (MonoidHom.comp_apply (Action.ρ S) f h)

private def intertwiningMapOfResHom {R : Type u} {H : Type v} {G : Type w} [CommRing R] [Monoid H]
    [Monoid G] {φ : H →* G} {X : FDRep R H} {Y : FDRep R G}
    (f : X ⟶ (Action.res (FGModuleCat R) φ).obj Y) :
    Representation.IntertwiningMap X.ρ (Y.ρ.comp φ) where
  toLinearMap := f.hom.hom.hom
  isIntertwining' h := LinearMap.ext fun x ↦ by
    have hc := LinearMap.congr_fun (FDRep.hom_hom_hom_comm f h) x
    change f.hom.hom.hom (X.ρ h x) = FDRep.ρ ((Action.res _ φ).obj Y) h (f.hom.hom.hom x) at hc
    rwa [action_res_obj_ρ] at hc

private theorem intertwiningMapOfResHom_ne_zero {R : Type u} {H : Type v} {G : Type w} [CommRing R]
    [Monoid H] [Monoid G] {φ : H →* G} {X : FDRep R H} {Y : FDRep R G}
    {f : X ⟶ (Action.res (FGModuleCat R) φ).obj Y} (hf : f ≠ 0) : intertwiningMapOfResHom f ≠ 0 :=
  fun h0 ↦ hf (Action.Hom.ext (FGModuleCat.hom_ext (LinearMap.ext fun x ↦ DFunLike.congr_fun h0 x)))

section PGroupInertia

variable {F : Type u} {N : Type v} [Field F] [IsAlgClosed F] (p : ℕ) [Fact p.Prime] [CharP F p]
  [Group N] {K₀ : Subgroup N} [K₀.Normal]

private theorem exists_representation_inertia_of_isPGroup (U : FDRep F K₀) [Simple U]
    [Finite (inertia U ⧸ K₀.subgroupOf (inertia U))]
    (hpQ : IsPGroup p (inertia U ⧸ K₀.subgroupOf (inertia U))) : ∃ σ : Representation F (inertia U)
    U, IsIrreducible σ ∧ ∀ (n : K₀) (x : U), σ (Subgroup.inclusion (le_inertia U) n) x = U.ρ n x :=
    by
  classical
  let Q := inertia U ⧸ K₀.subgroupOf (inertia U); let _ : Fintype Q := Fintype.ofFinite Q
  have hU_irr := FDRep.isIrreducible_of_simple U; have : Nontrivial U := hU_irr.nontrivial
  obtain ⟨ρ, β, h⟩ := exists_isProjectiveInertiaExtension U
    fun f ↦ CategoryTheory.endomorphism_simple_eq_smul_id F f
  have hfs := h.isFactorSet; obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hpQ
  have hcard : Finset.univ.card = p ^ m :=
    Finset.card_univ.trans (Nat.card_eq_fintype_card.symm.trans hm)
  have hpos : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m; let d (q : Q) : Fˣ := ∏ r : Q, β q r
  have hd_mul (q₁ q₂ : Q) : d (q₁ * q₂) * (β q₁ q₂) ^ (p ^ m) = d q₂ * d q₁ := by
    rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl fun r _ ↦ hfs.cocycle q₁ q₂ r, Finset.prod_mul_distrib,
      Fintype.prod_equiv (Equiv.mulLeft q₂) (fun x ↦ β q₁ (q₂ * x)) (fun x ↦ β q₁ x) (fun _ ↦ rfl)]
  choose c hc using fun q : Q ↦ show ∃ u : Fˣ, u ^ (p ^ m) = (d q)⁻¹ by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (d q : F) hpos
    have hx0 : x ≠ 0 := fun h0 ↦ Units.ne_zero (d q) (by rw [← hx, h0, zero_pow hpos.ne'])
    exact ⟨(Units.mk0 x hx0)⁻¹, inv_pow (Units.mk0 x hx0) _ ▸
      congrArg Inv.inv (Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, hx]))⟩
  have hc1 : c 1 = 1 := units_eq_one_of_pow_prime_pow p <| by rw [hc 1]; simp [d, hfs.one_left]
  have hβ1 (q₁ q₂ : Q) : c q₁ * c q₂ * (c (q₁ * q₂))⁻¹ * β q₁ q₂ = 1 :=
    units_eq_one_of_pow_prime_pow p <| by
      rw [mul_pow, mul_pow, mul_pow, inv_pow, hc, hc, hc, inv_inv, mul_assoc (_ * _), hd_mul]
      simp [mul_assoc, mul_comm]
  have hrs := h.isProjectiveRep.rescale (fun t : inertia U ↦ c t) (by simp [hc1])
  have heq_f : (fun s t : inertia U ↦ c s * c t * (c ↑(s * t))⁻¹ * β s t) = 1 := by
    funext s t; simpa [QuotientGroup.mk_mul] using hβ1 s t
  have hrs1 : IsProjectiveRep
      (fun t : inertia U ↦ (ρ t).trans (LinearEquiv.smulOfUnit (c t))) 1 := heq_f ▸ hrs
  let σ : Representation F (inertia U) U :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp hrs1.toMonoidHom
  have hσ_res (n : K₀) (x : U) : σ (Subgroup.inclusion (le_inertia U) n) x = U.ρ n x := by
    have hmk : ((Subgroup.inclusion (le_inertia U) n : inertia U) : Q) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr n.2)
    simp [σ, Q, hmk, hc1, h.apply_inclusion]
  refine ⟨σ, ⟨fun W ↦ (hU_irr.eq_bot_or_eq_top (⟨W.toSubmodule, fun n _ hx ↦ hσ_res n _ ▸
    W.apply_mem_toSubmodule _ hx⟩ : Subrepresentation U.ρ)).imp ?_ ?_⟩, hσ_res⟩ <;> exact fun h' ↦
    Subrepresentation.toSubmodule_injective
      (by simpa using congrArg Subrepresentation.toSubmodule h')

/-- Simple $U : \mathrm{FDRep}\,F\,K_0$ extends to $I_N(U)$ when $I_N(U) / K_0$ is a $p$-group. -/
theorem FDRep.exists_inertia_extension_of_isPGroup (U : FDRep F K₀) [Simple U]
    [Finite (inertia U ⧸ K₀.subgroupOf (inertia U))]
    (hpQ : IsPGroup p (inertia U ⧸ K₀.subgroupOf (inertia U))) : ∃ Ũ : FDRep F (inertia U), Simple Ũ
    ∧ Nonempty ((Action.res (FGModuleCat F) (Subgroup.inclusion (le_inertia U))).obj Ũ ≅ U) := by
  obtain ⟨σ, hσ_irr, hσ_res⟩ := exists_representation_inertia_of_isPGroup p U hpQ
  have : Simple (FDRep.of σ) := (FDRep.simple_iff_isIrreducible _).mpr hσ_irr
  refine ⟨FDRep.of σ, inferInstance, ⟨LinearEquiv.toFDRepIso
    (X := (Action.res (FGModuleCat F) (Subgroup.inclusion (le_inertia U))).obj (FDRep.of σ))
    (Y := U) (LinearEquiv.refl F U) fun n x ↦ ?_⟩⟩
  rw [action_res_obj_ρ]; exact hσ_res n x

omit [IsAlgClosed F] in
private theorem nonempty_iso_of_sigma_liesOver {U : FDRep F K₀}
    [Finite (inertia U ⧸ K₀.subgroupOf (inertia U))]
    (hpQ : IsPGroup p (inertia U ⧸ K₀.subgroupOf (inertia U))) {σ : Representation F (inertia U) U}
    (hσ_irr : IsIrreducible σ)
    (hσ_res : ∀ (n : K₀) (x : U), σ (Subgroup.inclusion (le_inertia U) n) x = U.ρ n x)
    (S : FDRep F (inertia U)) [Simple S] (hS : S.LiesOver (Subgroup.inclusion (le_inertia U)) U) :
    Nonempty (FDRep.of σ ≅ S) := by
  let π := (LinearMap.GeneralLinearGroup.generalLinearEquiv F U).toMonoidHom.comp σ.toHomUnits
  have hπ : IsProjectiveInertiaExtension U π 1 := ⟨.of_monoidHom π, fun n x ↦ hσ_res n x⟩
  have h0 := hπ.isProjectiveRep_homAction S.ρ
  have hhom_proj : IsProjectiveRep (hπ.homAction S.ρ) 1 :=
    ⟨⟨fun _ _ _ ↦ rfl, fun _ ↦ rfl⟩, h0.map_one, fun g₁ g₂ x ↦ by simpa using h0.mul_apply g₁ g₂ x⟩
  let M₀ := Representation.IntertwiningMap U.ρ (S.ρ.comp (Subgroup.inclusion (le_inertia U)))
  let τ : Representation F (inertia U ⧸ K₀.subgroupOf (inertia U)) M₀ :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp hhom_proj.toMonoidHom
  obtain ⟨f₀, hf₀⟩ := FDRep.liesOver_iff.mp hS
  have : Nontrivial M₀ := ⟨⟨intertwiningMapOfResHom f₀, 0, intertwiningMapOfResHom_ne_zero hf₀⟩⟩
  obtain ⟨φ, hφ_ne, hφ_fix⟩ := τ.exists_ne_zero_apply_eq_self_of_forall_pow_eq_one p fun q ↦ by
    obtain ⟨m, hm⟩ := hpQ q; exact ⟨m, by rw [← map_pow, hm, map_one]⟩
  let ψ : Representation.IntertwiningMap (FDRep.of σ).ρ S.ρ :=
    { toLinearMap := φ.toLinearMap
      isIntertwining' t := LinearMap.ext fun y ↦ by
        have ht := DFunLike.congr_fun (hφ_fix t) (π t y)
        simp only [τ, MonoidHom.coe_comp, Function.comp_apply, IsProjectiveRep.coe_toMonoidHom,
          LinearEquiv.automorphismGroup.toLinearMapMonoidHom_apply, LinearEquiv.coe_coe,
          hπ.homAction_mk_apply, LinearEquiv.symm_apply_apply] at ht; exact ht.symm }
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ hφ_ne <| Representation.IntertwiningMap.ext <|
    LinearMap.ext fun x ↦ DFunLike.congr_fun h0 x
  have hS_irr := FDRep.isIrreducible_of_simple S
  exact nonempty_fdRepIso_iff.mpr ⟨ψ.ofBijective ⟨(hσ_irr.injective_or_eq_zero ψ).resolve_right
    hψ_ne, (hS_irr.surjective_or_eq_zero ψ).resolve_right hψ_ne⟩⟩

/-- When $I_N(U) / K_0$ is a $p$-group, simple $I_N(U)$-modules over $U$ are unique up to iso. -/
theorem FDRep.nonempty_iso_of_liesOver_inertia_of_isPGroup (U : FDRep F K₀) [Simple U]
    [Finite (inertia U ⧸ K₀.subgroupOf (inertia U))]
    (hpQ : IsPGroup p (inertia U ⧸ K₀.subgroupOf (inertia U))) (S₁ S₂ : FDRep F (inertia U))
    [Simple S₁] [Simple S₂] (hS₁ : S₁.LiesOver (Subgroup.inclusion (le_inertia U)) U)
    (hS₂ : S₂.LiesOver (Subgroup.inclusion (le_inertia U)) U) : Nonempty (S₁ ≅ S₂) := by
  obtain ⟨σ, hσ_irr, hσ_res⟩ := exists_representation_inertia_of_isPGroup p U hpQ
  obtain ⟨i₁⟩ := nonempty_iso_of_sigma_liesOver p hpQ hσ_irr hσ_res S₁ hS₁
  obtain ⟨i₂⟩ := nonempty_iso_of_sigma_liesOver p hpQ hσ_irr hσ_res S₂ hS₂; exact ⟨i₁.symm ≪≫ i₂⟩

end PGroupInertia

/-- If $N / K_0$ is a $p$-group, then $I_N(U) / K_0$ is a $p$-group. -/
theorem FDRep.isPGroup_inertia_quotient {F : Type u} {N : Type v} [CommRing F] {p : ℕ} [Group N]
    {K₀ : Subgroup N} [K₀.Normal] (hpQ : IsPGroup p (N ⧸ K₀)) (U : FDRep F K₀) : IsPGroup p
    (inertia U ⧸ K₀.subgroupOf (inertia U)) := by
  let φ : inertia U →* N ⧸ K₀ := (QuotientGroup.mk' K₀).comp (inertia U).subtype
  have hker : φ.ker = K₀.subgroupOf (inertia U) := by ext t; exact QuotientGroup.eq_one_iff _
  exact hpQ.of_injective (φ.range.subtype.comp ((QuotientGroup.rangeKerLift φ).comp
    (QuotientGroup.quotientMulEquivOfEq hker.symm).toMonoidHom))
    ((Subgroup.subtype_injective φ.range).comp ((QuotientGroup.rangeKerLift_injective φ).comp
      (QuotientGroup.quotientMulEquivOfEq _).injective))

/-- A simple $\widetilde{U}$ with $\mathrm{Res}_\varphi \widetilde{U} \cong U$ lies over $U$. -/
theorem FDRep.liesOver_of_iso_res {F : Type u} {H : Type v} {G : Type w} [Field F] [Group H]
    [Group G] {φ : H →* G} {U : FDRep F H} {Ũ : FDRep F G} [Simple Ũ]
    (eRes : (Action.res (FGModuleCat F) φ).obj Ũ ≅ U) : Ũ.LiesOver φ U :=
  have := (FDRep.isIrreducible_of_simple Ũ).nontrivial
  (Ũ.liesOver_res_self φ).of_iso_right eRes

/-- Every simple $F[G]$-module is isomorphic to `asModule M₀.ρ` for a simple `M₀ : FDRep F G`. -/
theorem FDRep.exists_simple_asModule_linearEquiv (F : Type u) (G : Type v) [Field F]
    [Group G] [Finite G] (M : Type w) [AddCommGroup M] [Module F M] [Module F[G] M]
    [IsScalarTower F F[G] M] [IsSimpleModule F[G] M] : ∃ (M₀ : FDRep F G) (_ : Simple M₀), Nonempty
    (asModule M₀.ρ ≃ₗ[F[G]] M) := by
  let _ := Fintype.ofFinite G; let _ : Module.Finite F F[G] := .of_basis (MonoidAlgebra.basis G F)
  have := Algebra.IsSchurSplit.finiteDimensional_of_isSimpleModule (k := F) (A := F[G]) M
  let ρM := Representation.ofModule' (k := F) (G := G) M; let M₀ : FDRep F G := FDRep.ofShrink ρM
  let eM := (asModuleLinearEquivOfEquiv (FDRep.ofShrinkEquiv ρM)).trans (ofModule'AsModuleEquiv M)
  have : Simple M₀ := (FDRep.simple_iff_isIrreducible M₀).mpr
    ((Representation.irreducible_iff_isSimpleModule_asModule M₀.ρ).mpr (IsSimpleModule.congr eM))
  exact ⟨M₀, inferInstance, ⟨eM⟩⟩

/-- Conjugating a simple representation of $K_0 \trianglelefteq N$ preserves simplicity. -/
theorem FDRep.simple_conjNormalFDRep {F : Type u} {N : Type v} [Field F] [Group N] {K₀ : Subgroup N}
    [K₀.Normal] (g : N) (U : FDRep F K₀) [Simple U] : Simple (conjNormalFDRep g U) := by
  rw [show conjNormalFDRep g U = (conjNormalFDRepEquiv g).functor.obj U by
    rw [conjNormalFDRepEquiv_functor]; rfl]; exact CategoryTheory.simple_obj _ U

/-- Conjugates $^{g_1} U$ and $^{g_2} U$ are equivalent iff $g_1 I_N(U) = g_2 I_N(U)$. -/
theorem FDRep.nonempty_equiv_conjNormalFDRep_iff {F : Type u} {N : Type v} [Field F] [Group N]
    {K₀ : Subgroup N} [K₀.Normal] (U : FDRep F K₀) (g₁ g₂ : N) : Nonempty
    (Representation.Equiv (conjNormalFDRep g₁ U).ρ (conjNormalFDRep g₂ U).ρ) ↔
    (QuotientGroup.mk g₁ : N ⧸ inertia U) = QuotientGroup.mk g₂ := by
  rw [QuotientGroup.eq, mem_inertia_iff]; refine ⟨fun heqv ↦ ?_, fun ⟨iso⟩ ↦ ?_⟩
  · obtain ⟨iso₁₂⟩ := nonempty_fdRepIso_iff.mpr heqv
    exact ⟨eqToIso (conjNormalFDRep_mul g₁⁻¹ g₂ U) ≪≫ (conjNormalFDRepFunctor g₁⁻¹).mapIso
      iso₁₂.symm ≪≫ eqToIso ((conjNormalFDRep_mul g₁⁻¹ g₁ U).symm.trans (by simp))⟩
  · have hconj : conjNormalFDRep g₁ (conjNormalFDRep (g₁⁻¹ * g₂) U) = conjNormalFDRep g₂ U := by
      rw [← conjNormalFDRep_mul, mul_inv_cancel_left]
    exact nonempty_fdRepIso_iff.mp ⟨((conjNormalFDRepFunctor g₁).mapIso iso).symm ≪≫ eqToIso hconj⟩

end CliffordInertia

/-! ### 3. Orbit Block Idempotents, Block Exhaustion, and $l(b) = 1$ -/

namespace MonoidAlgebra

private theorem asAlgebraHom_mapDomain_subtype {F N V : Type*} [CommSemiring F] [Group N]
    {H : Subgroup N} [AddCommMonoid V] [Module F V] (ρ : Representation F N V) (z : F[H]) :
    asAlgebraHom ρ (mapDomainAlgHom F F H.subtype z) = asAlgebraHom (ρ.comp H.subtype) z :=
  induction_linear z (by simp) (fun _ _ hu hv ↦ by rw [map_add, map_add, map_add, hu, hv])
    fun _ _ ↦ by simp [Representation.asAlgebraHom_single]

private theorem coeff_mapDomain_subtype_of_mem {F N : Type*} [CommSemiring F] [Group N]
    {K₀ : Subgroup N} (z : F[K₀]) {x : N} (hx : x ∈ K₀) :
    (mapDomainAlgHom F F K₀.subtype z).coeff x = z.coeff ⟨x, hx⟩ :=
  Finsupp.mapDomain_apply_of_injective K₀.subtype_injective z.coeff ⟨x, hx⟩

private theorem coeff_mapDomain_subtype_of_not_mem {F N : Type*} [CommSemiring F] [Group N]
    {K₀ : Subgroup N} (z : F[K₀]) {x : N} (hx : x ∉ K₀) :
    (mapDomainAlgHom F F K₀.subtype z).coeff x = 0 :=
  Finsupp.mapDomain_of_notMem_range z.coeff x fun ⟨k, hk⟩ ↦ hx (hk ▸ k.2)

section OrbitBlockIdempotent

variable {F : Type u} {N : Type v} [Field F] [IsAlgClosed F] [Group N] [Finite N] {K₀ : Subgroup N}

/-- Image in $F[N]$ of the primitive central idempotent $e_U \in F[K_0]$ of $U$. -/
noncomputable def liftCentralIdempotent (U : FDRep F K₀) [Simple U]
    [NeZero (Nat.card K₀ : F)] : F[N] :=
  let _ := Fintype.ofFinite K₀; let _ := invertibleOfNonzero (NeZero.ne (Nat.card K₀ : F))
  have := U.isIrreducible_of_simple
  mapDomainAlgHom F F K₀.subtype (primitiveCentralIdempotent U.ρ)

/-- Definitional expansion of `MonoidAlgebra.liftCentralIdempotent`. -/
theorem liftCentralIdempotent_def (U : FDRep F K₀) [Simple U] [NeZero (Nat.card K₀ : F)] :
    liftCentralIdempotent U = (let _ := Fintype.ofFinite K₀
      let _ : Invertible (Nat.card K₀ : F) := invertibleOfNonzero (NeZero.ne _)
      have := FDRep.isIrreducible_of_simple U
      mapDomainAlgHom F F K₀.subtype (primitiveCentralIdempotent U.ρ)) := (rfl)

private theorem isIdempotentElem_liftCentralIdempotent [NeZero (Nat.card K₀ : F)] (U : FDRep F K₀)
    [Simple U] : IsIdempotentElem (liftCentralIdempotent U) := by
  let _ := Fintype.ofFinite K₀; let _ := invertibleOfNonzero (NeZero.ne (Nat.card K₀ : F))
  have := FDRep.isIrreducible_of_simple U; dsimp only [liftCentralIdempotent]
  exact (isIdempotentElem_primitiveCentralIdempotent U.ρ).map _

variable [K₀.Normal]

/-- The **orbit block idempotent** $b_U = \mathrm{Tr}_{I_N(U)}^N(e_U) \in F[N]$ attached to a simple
representation $U : \mathrm{FDRep}\,F\,K_0$ of $K_0 \trianglelefteq N$ with $|K_0| \ne 0$ in $F$. -/
noncomputable def orbitBlockIdempotent (U : FDRep F K₀) [Simple U]
    [NeZero (Nat.card K₀ : F)] : F[N] :=
  let _ := Fintype.ofFinite (N ⧸ inertia U)
  ∑ q : N ⧸ inertia U, (Quotient.out q : N) • liftCentralIdempotent U

/-- Definitional expansion of `MonoidAlgebra.orbitBlockIdempotent`. -/
theorem orbitBlockIdempotent_def (U : FDRep F K₀) [Simple U] [NeZero (Nat.card K₀ : F)] :
    orbitBlockIdempotent U = (let _ := Fintype.ofFinite (N ⧸ inertia U)
      ∑ q : N ⧸ inertia U, (Quotient.out q : N) • liftCentralIdempotent U) := (rfl)

/-- Conjugating `liftCentralIdempotent U` by $g \in N$ gives `liftCentralIdempotent (g • U)`. -/
theorem conj_smul_liftCentralIdempotent [NeZero (Nat.card K₀ : F)] (U : FDRep F K₀) [Simple U]
    (g : N) : have := FDRep.simple_conjNormalFDRep g U
    g • liftCentralIdempotent U = liftCentralIdempotent (conjNormalFDRep g U) := by
  let _ := Fintype.ofFinite K₀; let _ := invertibleOfNonzero (NeZero.ne (Nat.card K₀ : F))
  have := FDRep.isIrreducible_of_simple U; have := FDRep.simple_conjNormalFDRep g U
  have := FDRep.isIrreducible_of_simple (conjNormalFDRep g U)
  refine MonoidAlgebra.ext (Finsupp.ext fun x ↦ ?_)
  change (g • liftCentralIdempotent U).coeff x = (liftCentralIdempotent _).coeff x
  rw [coeff_conj_smul]; dsimp only [liftCentralIdempotent]; by_cases hx : x ∈ K₀
  · have hgxg : g⁻¹ * x * g ∈ K₀ := by simpa using (inferInstance : K₀.Normal).conj_mem x hx g⁻¹
    rw [coeff_mapDomain_subtype_of_mem _ hgxg, coeff_mapDomain_subtype_of_mem _ hx,
      primitiveCentralIdempotent_coeff, primitiveCentralIdempotent_coeff,
      FDRep.character_ρ, FDRep.character_ρ, FDRep.character_ρ, FDRep.character_ρ,
      char_conjNormalFDRep_mk g U 1, char_conjNormalFDRep_mk g U (⟨x, hx⟩ : K₀)⁻¹]
    have h1 : (⟨g⁻¹ * ((1 : K₀) : N) * g,
        (inferInstance : K₀.Normal).conj_mem' _ (1 : K₀).2 g⟩ : K₀) = 1 := Subtype.ext (by simp)
    have h2 : (⟨g⁻¹ * (((⟨x, hx⟩ : K₀)⁻¹ : K₀) : N) * g,
        (inferInstance : K₀.Normal).conj_mem' _ (⟨x, hx⟩ : K₀)⁻¹.2 g⟩ : K₀) =
          (⟨g⁻¹ * x * g, hgxg⟩ : K₀)⁻¹ := Subtype.ext (by simp [mul_assoc])
    rw [h1, h2]
  · have hgxg : g⁻¹ * x * g ∉ K₀ := fun hmem ↦
      hx (by simpa [mul_assoc] using (inferInstance : K₀.Normal).conj_mem _ hmem g)
    rw [coeff_mapDomain_subtype_of_not_mem _ hgxg, coeff_mapDomain_subtype_of_not_mem _ hx]

private theorem mul_conj_smul_liftCentralIdempotent [NeZero (Nat.card K₀ : F)] (U : FDRep F K₀)
    [Simple U] (g₁ g₂ : N) : (g₁ • liftCentralIdempotent U) * (g₂ • liftCentralIdempotent U) = by
    classical exact if (QuotientGroup.mk g₁ : N ⧸ inertia U) = QuotientGroup.mk g₂ then g₂ •
    liftCentralIdempotent U else 0 := by
  classical
  let _ := Fintype.ofFinite K₀; let _ := invertibleOfNonzero (NeZero.ne (Nat.card K₀ : F))
  have := FDRep.simple_conjNormalFDRep g₁ U; have := FDRep.simple_conjNormalFDRep g₂ U
  have := (conjNormalFDRep g₁ U).isIrreducible_of_simple
  have := (conjNormalFDRep g₂ U).isIrreducible_of_simple
  rw [conj_smul_liftCentralIdempotent U g₁, conj_smul_liftCentralIdempotent U g₂]
  dsimp only [liftCentralIdempotent]
  rw [← map_mul, primitiveCentralIdempotent_mul_primitiveCentralIdempotent,
    FDRep.nonempty_equiv_conjNormalFDRep_iff]; split_ifs <;> simp

/-- `g • liftCentralIdempotent U = liftCentralIdempotent U` iff $g \in I_N(U)$. -/
theorem conj_smul_liftCentralIdempotent_eq_iff [NeZero (Nat.card K₀ : F)] (U : FDRep F K₀)
    [Simple U] (g : N) : g • liftCentralIdempotent U = liftCentralIdempotent U ↔ g ∈ inertia U := by
  classical
  let _ := Fintype.ofFinite K₀; let _ := invertibleOfNonzero (NeZero.ne (Nat.card K₀ : F))
  have := FDRep.isIrreducible_of_simple U; refine ⟨fun heq ↦ ?_, fun hg ↦ ?_⟩
  · by_cases hmk : (QuotientGroup.mk g : N ⧸ inertia U) = QuotientGroup.mk 1
    · simpa using QuotientGroup.eq.mp hmk.symm
    · have hmul := mul_conj_smul_liftCentralIdempotent U g 1
      rw [ite_eq_right hmk, heq, one_smul, (isIdempotentElem_liftCentralIdempotent U).eq] at hmul
      dsimp only [liftCentralIdempotent] at hmul
      exact (primitiveCentralIdempotent_ne_zero U.ρ (MonoidAlgebra.ext (Finsupp.ext fun k ↦ by
        rw [← coeff_mapDomain_subtype_of_mem _ k.2]
        exact congrArg (fun z : F[N] ↦ z.coeff k.1) hmul))).elim
  · have := FDRep.simple_conjNormalFDRep g U; have := (conjNormalFDRep g U).isIrreducible_of_simple
    rw [conj_smul_liftCentralIdempotent U g]; dsimp only [liftCentralIdempotent]
    exact congrArg _ (primitiveCentralIdempotent_eq_of_nonempty_equiv _ _
      (nonempty_fdRepIso_iff.mp (mem_inertia_iff.mp hg)))

/-- `orbitBlockIdempotent U` is the $N / I_N(U)$-sum of conjugates of `liftCentralIdempotent U`. -/
theorem orbitBlockIdempotent_eq_sum_liftCentralIdempotent (U : FDRep F K₀) [Simple U]
    [NeZero (Nat.card K₀ : F)] [Fintype (N ⧸ inertia U)] :
    orbitBlockIdempotent U = ∑ q : N ⧸ inertia U, (Quotient.out q : N) • liftCentralIdempotent U :=
  Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ ↦ rfl

/-- `orbitBlockIdempotent U` belongs to `centralRelTrace F N (TauCeti.inertia U)`. -/
theorem orbitBlockIdempotent_mem_centralRelTrace_inertia (U : FDRep F K₀) [Simple U]
    [NeZero (Nat.card K₀ : F)] : orbitBlockIdempotent U ∈ centralRelTrace F N (inertia U) := by
  let _ := Fintype.ofFinite (N ⧸ inertia U)
  have hfix : liftCentralIdempotent U ∈ MulAction.fixedPointsSubmodule F F[N] (inertia U) :=
    MulAction.mem_fixedPointsSubmodule_iff.mpr fun t ↦
      (conj_smul_liftCentralIdempotent_eq_iff U t.1).mpr t.2
  exact mem_centralRelTrace_iff_sum_quotient.mpr
    ⟨⟨liftCentralIdempotent U, hfix⟩, (orbitBlockIdempotent_eq_sum_liftCentralIdempotent U).symm⟩

/-- `orbitBlockIdempotent U` is a central idempotent of $F[N]$. -/
theorem orbitBlockIdempotent_mem_centralIdempotents (U : FDRep F K₀) [Simple U]
    [NeZero (Nat.card K₀ : F)] : orbitBlockIdempotent U ∈ centralIdempotents F[N] := by
  classical
  let _ := Fintype.ofFinite (N ⧸ inertia U)
  have hortho : OrthogonalIdempotents (fun q : N ⧸ inertia U ↦ (Quotient.out q : N) •
      liftCentralIdempotent U) :=
    ⟨fun _ ↦ show (_ • _) * _ = _ by rw [mul_conj_smul_liftCentralIdempotent, ite_eq_left rfl],
      fun _ _ h ↦ show (_ • _) * _ = 0 by rw [mul_conj_smul_liftCentralIdempotent,
        ite_eq_right (by rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'])]⟩
  have hidem : IsIdempotentElem (orbitBlockIdempotent U) := by
    rw [orbitBlockIdempotent_eq_sum_liftCentralIdempotent]; exact hortho.isIdempotentElem_sum
  have hcent := centralRelTrace_le_center (orbitBlockIdempotent_mem_centralRelTrace_inertia U)
  exact mem_centralIdempotents.mpr
    ⟨hidem.eq, Subring.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp hcent)⟩

/-- `orbitBlockIdempotent U` is idempotent: $b_U \cdot b_U = b_U$. -/
@[simp, grind =]
theorem orbitBlockIdempotent_mul_self (U : FDRep F K₀) [Simple U] [NeZero (Nat.card K₀ : F)] :
    orbitBlockIdempotent U * orbitBlockIdempotent U = orbitBlockIdempotent U :=
  (isIdempotentElem_of_mem_centralIdempotents (orbitBlockIdempotent_mem_centralIdempotents U)).eq

/-- `liftCentralIdempotent U * orbitBlockIdempotent U = liftCentralIdempotent U`. -/
@[simp, grind =]
theorem liftCentralIdempotent_mul_orbitBlockIdempotent (U : FDRep F K₀) [Simple U]
    [NeZero (Nat.card K₀ : F)] : liftCentralIdempotent U * orbitBlockIdempotent U =
    liftCentralIdempotent U := by
  classical
  let _ := Fintype.ofFinite (N ⧸ inertia U); let q₀ : N ⧸ inertia U := QuotientGroup.mk 1
  rw [orbitBlockIdempotent_eq_sum_liftCentralIdempotent, Finset.mul_sum, Finset.sum_eq_single q₀]
  · nth_rw 1 [← one_smul N (liftCentralIdempotent U)]
    have hout : (QuotientGroup.mk (Quotient.out q₀) : N ⧸ inertia U) = QuotientGroup.mk 1 :=
      QuotientGroup.out_eq' q₀
    rw [mul_conj_smul_liftCentralIdempotent, ite_eq_left hout.symm]
    exact (conj_smul_liftCentralIdempotent_eq_iff U _).mpr
      (by simpa using QuotientGroup.eq.mp hout.symm)
  · intro q _ hq; nth_rw 1 [← one_smul N (liftCentralIdempotent U)]
    rw [mul_conj_smul_liftCentralIdempotent,
      ite_eq_right (by rw [QuotientGroup.out_eq']; exact hq.symm)]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

end OrbitBlockIdempotent

section BlockClassification

variable {F : Type u} {N : Type v} [Field F] [IsAlgClosed F] (p : ℕ) [Fact p.Prime] [CharP F p]
  [Group N] [Finite N] {K₀ : Subgroup N} [K₀.Normal]

private def compIntertwiningInertia {U : FDRep F K₀} {Ũ : FDRep F (inertia U)} {W : FDRep F N}
    (j₁ : Representation.IntertwiningMap U.ρ (Ũ.ρ.comp (Subgroup.inclusion (le_inertia U))))
    (j₂ : Representation.IntertwiningMap Ũ.ρ (W.ρ.comp (inertia U).subtype)) :
    Representation.IntertwiningMap U.ρ (W.ρ.comp K₀.subtype) where
  toLinearMap := j₂.toLinearMap ∘ₗ j₁.toLinearMap
  isIntertwining' k := LinearMap.ext fun u ↦
    (congrArg j₂ (LinearMap.congr_fun (j₁.isIntertwining' k) u)).trans
      (LinearMap.congr_fun (j₂.isIntertwining' (Subgroup.inclusion (le_inertia U) k)) (j₁ u))

private theorem simple_indFDRep_of_iso_res (U : FDRep F K₀) [Simple U] (Ũ : FDRep F (inertia U))
    (eRes : (Action.res (FGModuleCat F) (Subgroup.inclusion (le_inertia U))).obj Ũ ≅ U) :
    Simple (indFDRep Ũ) := by
  let T := inertia U; let W := indFDRep Ũ
  have hU_irr := FDRep.isIrreducible_of_simple U; have := hU_irr.nontrivial
  have hdim_Ũ : Module.finrank F Ũ = Module.finrank F U := (FDRep.isoToLinearEquiv eRes).finrank_eq
  have hdim_W : Module.finrank F W = T.index * Module.finrank F U :=
    (finrank_indFDRep Ũ).trans (congrArg _ hdim_Ũ)
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := F)
    (hdim_W ▸ Nat.mul_pos T.index_pos (Module.finrank_pos (R := F) (M := U)))
  let MW := asModule W.ρ; have := Module.Finite.equiv (asModuleEquiv W.ρ).symm
  have : IsNoetherian F[N] MW := isNoetherian_of_tower F inferInstance
  have : Nontrivial MW := (asModuleEquiv W.ρ).toEquiv.nontrivial
  obtain ⟨𝔪, h𝔪_coat, -⟩ :=
    (IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Submodule F[N] MW)).resolve_left bot_ne_top
  have : IsSimpleModule F[N] (MW ⧸ 𝔪) := isSimpleModule_iff_isCoatom.mpr h𝔪_coat
  have := Module.Finite.of_surjective (𝔪.mkQ.restrictScalars F) 𝔪.mkQ_surjective
  let M : FDRep F N := FDRep.of (Representation.ofModule' (k := F) (G := N) (MW ⧸ 𝔪))
  have : Simple M := (M.simple_iff_isIrreducible).mpr ((isIrreducible_ofModule'_iff _).mpr ‹_›)
  let f : W ⟶ M :=
    { hom := FGModuleCat.ofHom ((𝔪.mkQ.restrictScalars F) ∘ₗ (asModuleEquiv W.ρ).symm.toLinearMap)
      comm g := FGModuleCat.hom_ext <| LinearMap.ext fun w ↦ by
        change 𝔪.mkQ ((asModuleEquiv W.ρ).symm (W.ρ g w)) =
          (of F N g) • 𝔪.mkQ ((asModuleEquiv W.ρ).symm w)
        rw [← 𝔪.mkQ.map_smul]; congr 1; apply (asModuleEquiv W.ρ).injective
        rw [LinearEquiv.apply_symm_apply, Representation.asModuleEquiv_map_smul,
          LinearEquiv.apply_symm_apply, of_apply, Representation.asAlgebraHom_single, one_smul] }
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have := IsSimpleModule.nontrivial F[N] (MW ⧸ 𝔪); obtain ⟨y, hy⟩ := exists_ne (0 : MW ⧸ 𝔪)
    obtain ⟨w, hw⟩ := (𝔪.mkQ_surjective.comp (asModuleEquiv W.ρ).symm.surjective) y
    exact hy (hw ▸ congrArg (fun m : W ⟶ M ↦ m.hom.hom.hom w) h0)
  let gT : Ũ ⟶ Subgroup.resFDRep T M := FDRep.indResFDRepHomEquiv Ũ M f
  have hgT_ne : gT ≠ 0 := fun h0 ↦
    hf_ne ((FDRep.indResFDRepHomEquiv Ũ M).injective (h0.trans (map_zero _).symm))
  let j := compIntertwiningInertia (intertwiningMapOfResHom eRes.inv) (intertwiningMapOfResHom gT)
  have hj_ne : j ≠ 0 := fun h0 ↦ hgT_ne <| Action.Hom.ext <| FGModuleCat.hom_ext <| LinearMap.ext
    fun x ↦ by
      have hx : eRes.inv.hom.hom.hom (eRes.hom.hom.hom.hom x) = x :=
        (FDRep.isoToLinearEquiv eRes).symm_apply_apply x
      have h0x := DFunLike.congr_fun h0 (eRes.hom.hom.hom.hom x)
      change gT.hom.hom.hom (eRes.inv.hom.hom.hom _) = 0 at h0x; rwa [hx] at h0x
  let σ : Subrepresentation (M.ρ.comp K₀.subtype) := j.range
  let eqvUσ : Representation.Equiv U.ρ σ.toRepresentation :=
    { toLinearEquiv := LinearEquiv.ofInjective j.toLinearMap
        ((hU_irr.injective_or_eq_zero j).resolve_right hj_ne)
      isIntertwining' k := LinearMap.ext fun u ↦
        Subtype.ext (LinearMap.congr_fun (j.isIntertwining' k) u) }
  have := (Representation.irreducible_iff_isSimpleModule_asModule U.ρ).mp hU_irr
  have : IsSimpleModule F[K₀] σ.asSubmodule := IsSimpleModule.congr <|
    ((asModuleLinearEquivOfEquiv eqvUσ).trans σ.asModuleEquivAsSubmodule).symm
  obtain ⟨isoσU⟩ :=
    (nonempty_fdRepIso_iff (X := FDRep.of σ.toRepresentation) (Y := U)).mpr ⟨eqvUσ.symm⟩
  obtain ⟨hfin_q, e, he, ⟨isoClif⟩⟩ :=
    M.clifford_restrict_iso_of_isAtom σ (Subrepresentation.isSimpleModule_asSubmodule_iff.mp ‹_›)
  let _ := hfin_q; have hdim_M : Module.finrank F M = T.index * e * Module.finrank F U := by
    have hc := (FDRep.isoToLinearEquiv isoClif).finrank_eq; change Module.finrank F M = _ at hc
    rwa [FDRep.finrank_cliffordSum, ← Subgroup.index_eq_card, inertia_congr isoσU,
      (FDRep.isoToLinearEquiv isoσU).finrank_eq] at hc
  have hsum_dim : Module.finrank F (MW ⧸ 𝔪) + Module.finrank F (𝔪.restrictScalars F) =
      Module.finrank F MW := (𝔪.restrictScalars F).finrank_quotient_add_finrank
  have hMW_eq : Module.finrank F MW = Module.finrank F W := (asModuleEquiv W.ρ).finrank_eq
  have hle_W : Module.finrank F W ≤ Module.finrank F (MW ⧸ 𝔪) := by
    change Module.finrank F W ≤ Module.finrank F M; rw [hdim_W, hdim_M]
    simpa using Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pos_of_ne_zero he))
  have h𝔪_bot : 𝔪 = ⊥ := Submodule.restrictScalars_injective F _ _
    (Submodule.finrank_eq_zero.mp (by omega))
  have : IsSimpleModule F[N] MW := IsSimpleModule.congr (Submodule.quotEquivOfEqBot 𝔪 h𝔪_bot).symm
  exact (FDRep.simple_iff_isIrreducible W).mpr
    ((Representation.irreducible_iff_isSimpleModule_asModule W.ρ).mpr ‹_›)

/-- $\mathrm{Ind}_{I_N(U)}^N(\widetilde{U})$ is simple when simple $\widetilde{U}$ lies over $U$. -/
theorem simple_indFDRep_of_inertia_extension (hpQ : IsPGroup p (N ⧸ K₀)) (U : FDRep F K₀) [Simple U]
    (Ũ : FDRep F (inertia U)) [Simple Ũ] (hŨ : Ũ.LiesOver (Subgroup.inclusion (le_inertia U)) U) :
    Simple (indFDRep Ũ) := by
  have hpI := FDRep.isPGroup_inertia_quotient hpQ U
  obtain ⟨Ũ₀, _, ⟨eRes⟩⟩ := U.exists_inertia_extension_of_isPGroup p hpI
  obtain ⟨iso⟩ := U.nonempty_iso_of_liesOver_inertia_of_isPGroup p hpI Ũ₀ Ũ
    (FDRep.liesOver_of_iso_res eRes) hŨ
  obtain ⟨isoInd⟩ := nonempty_iso_indFDRep iso
  have := simple_indFDRep_of_iso_res U Ũ₀ eRes; exact Simple.of_iso isoInd.symm

/-- $\mathrm{Ind}_{I_N(U)}^N(\widetilde{U})$ belongs to `orbitBlockIdempotent U`. -/
theorem belongsToBlock_orbitBlockIdempotent_indFDRep [NeZero (Nat.card K₀ : F)]
    (hpQ : IsPGroup p (N ⧸ K₀)) (U : FDRep F K₀) [Simple U] (Ũ : FDRep F (inertia U)) [Simple Ũ]
    (hŨ : Ũ.LiesOver (Subgroup.inclusion (le_inertia U)) U) : BelongsToBlock
    (orbitBlockIdempotent U) (asModule (indFDRep Ũ).ρ) := by
  classical
  let _ := Fintype.ofFinite K₀; let _ := invertibleOfNonzero (NeZero.ne (Nat.card K₀ : F))
  let W := indFDRep Ũ; have := simple_indFDRep_of_inertia_extension p hpQ U Ũ hŨ
  have hU_irr := U.isIrreducible_of_simple; have hŨ_irr := Ũ.isIrreducible_of_simple
  have hW_irr := W.isIrreducible_of_simple
  have := (Representation.irreducible_iff_isSimpleModule_asModule W.ρ).mp hW_irr
  obtain ⟨f₀, hf₀⟩ := FDRep.liesOver_iff.mp hŨ; let j₁ := intertwiningMapOfResHom f₀
  have hj₁_inj :=
    (hU_irr.injective_or_eq_zero j₁).resolve_right (intertwiningMapOfResHom_ne_zero hf₀)
  let η : Ũ ⟶ Subgroup.resFDRep (inertia U) W := FDRep.indResFDRepHomEquiv Ũ W (𝟙 W)
  have hη_ne : η ≠ 0 := fun h0 ↦ by
    have := hW_irr.nontrivial; obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
    have hid0 := (FDRep.indResFDRepHomEquiv Ũ W).injective (h0.trans (map_zero _).symm)
    exact hw₀ (congrArg (fun m : W ⟶ W ↦ m.hom.hom.hom w₀) hid0)
  let j₂ := intertwiningMapOfResHom η; let j := compIntertwiningInertia j₁ j₂
  have hj₂_inj :=
    (hŨ_irr.injective_or_eq_zero j₂).resolve_right (intertwiningMapOfResHom_ne_zero hη_ne)
  have := hU_irr.nontrivial; obtain ⟨u₀, hu₀⟩ := exists_ne (0 : U)
  have hjw₀ : j u₀ ≠ 0 := fun h0 ↦
    hu₀ (hj₁_inj (hj₂_inj (by simpa [j, compIntertwiningInertia] using h0)))
  have heU_fix : asAlgebraHom W.ρ (liftCentralIdempotent U) (j u₀) = j u₀ := by
    dsimp only [liftCentralIdempotent]; rw [asAlgebraHom_mapDomain_subtype, ← j.apply_asAlgebraHom,
      asAlgebraHom_primitiveCentralIdempotent, ite_eq_left ⟨Representation.Equiv.refl U.ρ⟩]; rfl
  refine (belongsToBlock_or_smul_eq_zero_of_isSimpleModule
    (orbitBlockIdempotent_mem_centralIdempotents U)).resolve_right fun hall0 ↦ hjw₀ ?_
  have hb0 : asAlgebraHom W.ρ (orbitBlockIdempotent U) (j u₀) = 0 := by
    have h := congrArg (asModuleEquiv W.ρ) (hall0 ((asModuleEquiv W.ρ).symm (j u₀)))
    rwa [Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply, map_zero] at h
  rw [← heU_fix, ← liftCentralIdempotent_mul_orbitBlockIdempotent U, map_mul, mul_apply_eq_comp,
    hb0, map_zero]

/-- **Uniqueness of the simple module in `orbitBlockIdempotent U`** ($l(b_U) = 1$): every simple
left $F[N]$-module $M$ belonging to `orbitBlockIdempotent U` is $F[N]$-linearly isomorphic to
$\mathrm{Ind}_{I_N(U)}^N(\widetilde{U})$. -/
theorem nonempty_linearEquiv_indFDRep_of_belongsToBlock_orbitBlockIdempotent
    [NeZero (Nat.card K₀ : F)] (hpQ : IsPGroup p (N ⧸ K₀)) (U : FDRep F K₀) [Simple U]
    (Ũ : FDRep F (inertia U)) [Simple Ũ] (hŨ : Ũ.LiesOver (Subgroup.inclusion (le_inertia U)) U)
    (M : Type w) [AddCommGroup M] [Module F M] [Module F[N] M] [IsScalarTower F F[N] M]
    [IsSimpleModule F[N] M] (hM : BelongsToBlock (orbitBlockIdempotent U) M) : Nonempty
    (asModule (indFDRep Ũ).ρ ≃ₗ[F[N]] M) := by
  classical
  let _ := Fintype.ofFinite K₀; let _ := Fintype.ofFinite (N ⧸ inertia U)
  let _ := invertibleOfNonzero (NeZero.ne (Nat.card K₀ : F)); let T := inertia U
  let eU := liftCentralIdempotent U
  obtain ⟨M₀, _, ⟨eM⟩⟩ := FDRep.exists_simple_asModule_linearEquiv F N M
  have hM₀_irr := M₀.isIrreducible_of_simple
  have hM₀_blk : asAlgebraHom M₀.ρ (orbitBlockIdempotent U) = 1 :=
    (belongsToBlock_asModule_iff M₀.ρ _).mp (belongsToBlock_iff.mpr fun x ↦
      eM.injective (by rw [eM.map_smul, belongsToBlock_iff.mp hM (eM x)]))
  have heU_ne : asAlgebraHom M₀.ρ eU ≠ 0 := fun h0 ↦ by
    have := hM₀_irr.nontrivial; obtain ⟨v₀, hv₀⟩ := exists_ne (0 : M₀)
    have hsum : asAlgebraHom M₀.ρ (orbitBlockIdempotent U) v₀ = 0 := by
      rw [orbitBlockIdempotent_eq_sum_liftCentralIdempotent, map_sum, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun q _ ↦ by
        rw [← Representation.conj_asAlgebraHom M₀.ρ (Quotient.out q) eU v₀, h0,
          LinearMap.zero_apply, map_zero]
    rw [hM₀_blk, one_apply_eq_self] at hsum; exact hv₀ hsum
  let E_sub : Subrepresentation (M₀.ρ.comp T.subtype) :=
    { toSubmodule := LinearMap.range (asAlgebraHom M₀.ρ eU)
      apply_mem_toSubmodule := by
        rintro t _ ⟨v, hv⟩; refine ⟨M₀.ρ t.1 v, ?_⟩; rw [← hv]
        have hfix : t.1 • eU = eU := (conj_smul_liftCentralIdempotent_eq_iff U t.1).mpr t.2
        have hc := Representation.conj_asAlgebraHom M₀.ρ t.1 eU (M₀.ρ t.1 v)
        rw [hfix, ← mul_apply_eq_comp (M₀.ρ (t.1)⁻¹), ← map_mul, inv_mul_cancel, map_one,
          one_apply_eq_self] at hc; exact hc.symm }
  have hE_ne : E_sub ≠ ⊥ := fun hbot ↦ heU_ne <| LinearMap.ext fun v ↦
    (Submodule.eq_bot_iff _).mp (congrArg Subrepresentation.toSubmodule hbot) _ ⟨v, rfl⟩
  obtain ⟨_, ⟨S_sub, ⟨hS_ne, hS_le⟩, rfl⟩, hS_min⟩ := (wellFounded_lt (α := Submodule F M₀)).has_min
    (Subrepresentation.toSubmodule '' {S | S ≠ ⊥ ∧ S ≤ E_sub})
    ⟨E_sub.toSubmodule, E_sub, ⟨hE_ne, le_rfl⟩, rfl⟩
  have hS_atom : IsAtom S_sub := ⟨hS_ne, fun B hB ↦ by
    by_contra hB_ne; exact hS_min B.toSubmodule ⟨B, ⟨hB_ne, hB.le.trans hS_le⟩, rfl⟩
      (lt_of_le_of_ne hB.le fun heq ↦ hB.ne (Subrepresentation.toSubmodule_injective heq))⟩
  have hS_irr := Representation.isIrreducible_toRepresentation_of_isAtom hS_atom
  let S_rep : FDRep F T := .of S_sub.toRepresentation
  have : Simple S_rep := S_rep.simple_iff_isIrreducible.mpr hS_irr
  have hS_liesOver : S_rep.LiesOver (Subgroup.inclusion (le_inertia U)) U := by
    have := FDRep.isIrreducible_of_simple U; have := hS_irr.nontrivial
    let σK : Representation F K₀ S_rep := S_rep.ρ.comp (Subgroup.inclusion (le_inertia U))
    obtain ⟨s₀, hs₀_ne⟩ := exists_ne (0 : S_rep); obtain ⟨v, hv⟩ := hS_le s₀.2
    let e₀ := primitiveCentralIdempotent U.ρ
    let ιK : Representation.IntertwiningMap σK (M₀.ρ.comp K₀.subtype) :=
      ⟨S_sub.toSubmodule.subtype, fun _ ↦ rfl⟩
    have he₀_s₀ : asAlgebraHom σK e₀ s₀ = s₀ := Subtype.ext <| by
      change ιK (asAlgebraHom σK e₀ s₀) = s₀.1
      rw [ιK.apply_asAlgebraHom, ← asAlgebraHom_mapDomain_subtype M₀.ρ]
      change asAlgebraHom M₀.ρ eU s₀.1 = s₀.1
      rw [← hv, ← mul_apply_eq_comp, ← map_mul, (isIdempotentElem_liftCentralIdempotent U).eq]
    have h_iso_ne : isotypicComponent F[K₀] (asModule σK) (asModule U.ρ) ≠ ⊥ :=
      fun hbot ↦ hs₀_ne <| by
      have hmem : s₀ ∈ LinearMap.range (asAlgebraHom σK e₀) := ⟨s₀, he₀_s₀⟩
      rwa [Representation.range_asAlgebraHom_primitiveCentralIdempotent U.ρ σK, hbot,
        Submodule.restrictScalars_bot, Submodule.comap_bot, LinearEquiv.ker] at hmem
    obtain ⟨m, ⟨eNU⟩, hm_ne⟩ : ∃ m : Submodule F[K₀] (asModule σK),
        Nonempty (m ≃ₗ[F[K₀]] asModule U.ρ) ∧ m ≠ ⊥ := by
      rw [isotypicComponent] at h_iso_ne; contrapose! h_iso_ne
      exact sSup_eq_bot.mpr fun m hm ↦ h_iso_ne m hm
    let τ : Subrepresentation σK := Subrepresentation.ofSubmodule' m
    have hτ_ne : τ ≠ ⊥ := fun h0 ↦ hm_ne <| (Submodule.eq_bot_iff _).mpr fun y hy ↦
      (asModuleEquiv σK).injective <| (Submodule.eq_bot_iff _).mp
        (congrArg Subrepresentation.toSubmodule h0) _
        (Subrepresentation.mem_ofSubmodule'_iff.mpr hy)
    obtain ⟨isoτU⟩ := (nonempty_fdRepIso_iff (X := FDRep.of τ.toRepresentation) (Y := U)).mpr
      ⟨equivOfAsModuleLinearEquiv (τ.asModuleEquivAsSubmodule.trans eNU)⟩
    exact (S_rep.liesOver_of_ne_bot (Subgroup.inclusion (le_inertia U)) hτ_ne).of_iso_right isoτU
  obtain ⟨isoŨS⟩ := U.nonempty_iso_of_liesOver_inertia_of_isPGroup p
    (FDRep.isPGroup_inertia_quotient hpQ U) Ũ S_rep hŨ hS_liesOver
  obtain ⟨fT, hfT_ne⟩ := FDRep.liesOver_iff.mp
    ((M₀.liesOver_of_ne_bot T.subtype hS_ne).of_iso_right isoŨS.symm)
  let fN : indFDRep Ũ ⟶ M₀ := (FDRep.indResFDRepHomEquiv Ũ M₀).symm fT
  have hfN_ne : fN ≠ 0 := fun h0 ↦
    hfT_ne ((FDRep.indResFDRepHomEquiv Ũ M₀).symm.injective (h0.trans (map_zero _).symm))
  have := simple_indFDRep_of_inertia_extension p hpQ U Ũ hŨ
  have : IsIso fN := isIso_of_hom_simple hfN_ne
  obtain ⟨eqvIndM₀⟩ := nonempty_fdRepIso_iff.mp ⟨asIso fN⟩
  exact ⟨(asModuleLinearEquivOfEquiv eqvIndM₀).trans eM⟩

/-- Every `orbitBlockIdempotent U` is a block idempotent (`Ring.IsBlockIdempotent`) of $F[N]$. -/
theorem isBlockIdempotent_orbitBlockIdempotent [NeZero (Nat.card K₀ : F)]
    (hpQ : IsPGroup p (N ⧸ K₀)) (U : FDRep F K₀) [Simple U] : Ring.IsBlockIdempotent
    (orbitBlockIdempotent U) := by
  let _ := Fintype.ofFinite N; let _ : Module.Finite F F[N] := .of_basis (basis N F)
  have : IsNoetherianRing F[N] := .of_finite F F[N]
  have hpI := FDRep.isPGroup_inertia_quotient hpQ U
  obtain ⟨Ũ, _, ⟨eRes⟩⟩ := U.exists_inertia_extension_of_isPGroup p hpI
  have hŨ := FDRep.liesOver_of_iso_res eRes; let W := asModule (indFDRep Ũ).ρ
  have := simple_indFDRep_of_iso_res U Ũ eRes; have : IsSimpleModule F[N] W :=
    (Representation.irreducible_iff_isSimpleModule_asModule _).mp (FDRep.isIrreducible_of_simple _)
  have := IsSimpleModule.nontrivial F[N] W; obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
  have hW_bU := belongsToBlock_orbitBlockIdempotent_indFDRep p hpQ U Ũ hŨ
  obtain ⟨_, b, hb, hblk⟩ := Ring.exists_completeOrthogonalIdempotents_isBlockIdempotent F[N]
  obtain ⟨i₀, hi₀, huni⟩ := existsUnique_belongsToBlock_of_isSimpleModule (S := W) hb
    fun i ↦ (hblk i).mem_centralIdempotents; let Φ := centralIdempotentsOrderIsoFinset hb hblk
  let c : centralIdempotents F[N] := ⟨_, orbitBlockIdempotent_mem_centralIdempotents U⟩
  have hΦ : Φ c = {i₀} := by
    ext j; rw [mem_centralIdempotentsOrderIsoFinset_iff, Finset.mem_singleton]
    refine ⟨fun hj ↦ huni j ?_, ?_⟩
    · obtain ⟨𝔪, _, hSj⟩ := exists_isSimpleModule_belongsToBlock (hblk j)
      have hSj_bU : BelongsToBlock (orbitBlockIdempotent U) (F[N] ⧸ 𝔪) := belongsToBlock_iff.mpr
        fun x ↦ by rw [← belongsToBlock_iff.mp hSj x, ← mul_smul, hj, belongsToBlock_iff.mp hSj x]
      obtain ⟨eSW⟩ := nonempty_linearEquiv_indFDRep_of_belongsToBlock_orbitBlockIdempotent p hpQ U Ũ
        hŨ (F[N] ⧸ 𝔪) hSj_bU
      exact belongsToBlock_iff.mpr fun w ↦
        eSW.injective (by rw [eSW.map_smul, belongsToBlock_iff.mp hSj (eSW w)])
    · rintro rfl; refine (hblk j).mul_eq_zero_or_eq c.2 |>.resolve_left fun h0 ↦ hw₀ ?_
      exact (belongsToBlock_iff.mp hi₀ w₀).symm.trans
        (by rw [← belongsToBlock_iff.mp hW_bU (b j • w₀), ← mul_smul, h0, zero_smul])
  have h := congrArg (fun t ↦ ((Φ.symm t : centralIdempotents F[N]) : F[N])) hΦ
  rw [OrderIso.symm_apply_apply, coe_centralIdempotentsOrderIsoFinset_symm_apply,
    Finset.sum_singleton] at h
  change orbitBlockIdempotent U = b i₀ at h; exact h.symm ▸ hblk i₀

/-- Every block idempotent $b \in F[N]$ equals `orbitBlockIdempotent U` for some simple $U$. -/
theorem exists_eq_orbitBlockIdempotent_of_isBlockIdempotent [NeZero (Nat.card K₀ : F)]
    (hpQ : IsPGroup p (N ⧸ K₀)) {b : F[N]} (hb : Ring.IsBlockIdempotent b) : ∃ (U : FDRep F K₀)
    (_ : Simple U), b = orbitBlockIdempotent U := by
  classical
  let _ := Fintype.ofFinite K₀; let _ := Fintype.ofFinite (ConjClasses K₀)
  let _ := invertibleOfNonzero (NeZero.ne (Nat.card K₀ : F))
  obtain ⟨𝔪, _, hbS⟩ := exists_isSimpleModule_belongsToBlock hb
  obtain ⟨_, ρfam, hfam_irr, hfam_ind, -⟩ := exists_irreducible_family_conjClasses F K₀
  have hsum1 := sum_primitiveCentralIdempotent ρfam hfam_ind rfl
  have := IsSimpleModule.nontrivial F[N] (F[N] ⧸ 𝔪); obtain ⟨m₀, hm₀⟩ := exists_ne (0 : F[N] ⧸ 𝔪)
  have hex_C : ∃ C : ConjClasses K₀,
      mapDomainAlgHom F F K₀.subtype (primitiveCentralIdempotent (ρfam C)) • m₀ ≠ 0 := by
    by_contra! hall; refine hm₀ ?_
    calc m₀ = mapDomainAlgHom F F K₀.subtype (1 : F[K₀]) • m₀ := by rw [map_one, one_smul]
      _ = ∑ C, mapDomainAlgHom F F K₀.subtype (primitiveCentralIdempotent (ρfam C)) • m₀ := by
          rw [← hsum1, map_sum, Finset.sum_smul]
      _ = 0 := Finset.sum_eq_zero fun C _ ↦ hall C
  obtain ⟨C, hC_ne⟩ := hex_C; let U : FDRep F K₀ := .of (ρfam C)
  have : Simple U := U.simple_iff_isIrreducible.mpr (hfam_irr C)
  have hbU_blk := isBlockIdempotent_orbitBlockIdempotent p hpQ U
  have hbU_M : BelongsToBlock (orbitBlockIdempotent U) (F[N] ⧸ 𝔪) := by
    refine (belongsToBlock_or_smul_eq_zero_of_isSimpleModule
      (orbitBlockIdempotent_mem_centralIdempotents U)).resolve_right fun hall0 ↦ hC_ne ?_
    have heq_e : mapDomainAlgHom F F K₀.subtype (primitiveCentralIdempotent (ρfam C)) =
        liftCentralIdempotent U := by dsimp only [liftCentralIdempotent]; congr 1
    rw [heq_e, ← liftCentralIdempotent_mul_orbitBlockIdempotent U, mul_smul, hall0 m₀, smul_zero]
  rw [belongsToBlock_iff] at hbS hbU_M
  have hprod_ne : orbitBlockIdempotent U * b ≠ 0 := fun h0 ↦
    hm₀ ((hbS m₀).symm.trans (by rw [← hbU_M (b • m₀), ← mul_smul, h0, zero_smul]))
  have h1 := (hb.mul_eq_zero_or_eq hbU_blk.mem_centralIdempotents).resolve_left hprod_ne
  have h2 := (hbU_blk.mul_eq_zero_or_eq hb.mem_centralIdempotents).resolve_left fun h0 ↦
    hprod_ne ((mul_comm_of_mem_centralIdempotents hbU_blk.mem_centralIdempotents b).trans h0)
  exact ⟨U, inferInstance, h1.symm.trans
    ((mul_comm_of_mem_centralIdempotents hbU_blk.mem_centralIdempotents b).trans h2)⟩

/-- **Uniqueness of simple modules per block** ($l(b) = 1$) for $F[N]$. -/
theorem nonempty_linearEquiv_of_belongsToBlock_of_isSimpleModule (hcop : ¬ p ∣ Nat.card K₀)
    (hpQ : IsPGroup p (N ⧸ K₀)) {b : F[N]} (hb : Ring.IsBlockIdempotent b) (M₁ : Type w)
    (M₂ : Type w') [AddCommGroup M₁] [Module F M₁] [Module F[N] M₁] [IsScalarTower F F[N] M₁]
    [IsSimpleModule F[N] M₁] [AddCommGroup M₂] [Module F M₂] [Module F[N] M₂]
    [IsScalarTower F F[N] M₂] [IsSimpleModule F[N] M₂] (hM₁ : BelongsToBlock b M₁)
    (hM₂ : BelongsToBlock b M₂) : Nonempty (M₁ ≃ₗ[F[N]] M₂) := by
  have : NeZero (Nat.card K₀ : F) := ⟨mt (CharP.cast_eq_zero_iff F p (Nat.card K₀)).mp hcop⟩
  obtain ⟨U, _, rfl⟩ := exists_eq_orbitBlockIdempotent_of_isBlockIdempotent p hpQ hb
  obtain ⟨Ũ, _, ⟨eRes⟩⟩ := U.exists_inertia_extension_of_isPGroup p
    (FDRep.isPGroup_inertia_quotient hpQ U); have hŨ := FDRep.liesOver_of_iso_res eRes
  obtain ⟨e₁⟩ := nonempty_linearEquiv_indFDRep_of_belongsToBlock_orbitBlockIdempotent p hpQ U Ũ hŨ
    M₁ hM₁
  obtain ⟨e₂⟩ := nonempty_linearEquiv_indFDRep_of_belongsToBlock_orbitBlockIdempotent p hpQ U Ũ hŨ
    M₂ hM₂; exact ⟨e₁.symm.trans e₂⟩

end BlockClassification

/-- `[Nontrivial]` non-vacuity witness for `orbitBlockIdempotent` on $C_2$ ($p = 2$). -/
theorem exists_isBlockIdempotent_orbitBlockIdempotent_zmod_two :
    let F := AlgebraicClosure (ZMod 2); let N := Multiplicative (ZMod 2)
    Nontrivial N ∧ ∃ (U : FDRep F (⊥ : Subgroup N)) (_ : Simple U)
      (_ : NeZero (Nat.card (⊥ : Subgroup N) : F)),
      Ring.IsBlockIdempotent (orbitBlockIdempotent U) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := AlgebraicClosure (ZMod 2); let N := Multiplicative (ZMod 2)
  have : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  have : NeZero (Nat.card (⊥ : Subgroup N) : F) :=
    ⟨by rw [Subgroup.card_bot, Nat.cast_one]; exact one_ne_zero⟩
  let U : FDRep F (⊥ : Subgroup N) := FDRep.of (Representation.trivial F (⊥ : Subgroup N) F)
  have : Simple U := (FDRep.simple_iff_isIrreducible U).mpr
    (inferInstanceAs (IsIrreducible (Representation.trivial F (⊥ : Subgroup N) F)))
  have hpN : IsPGroup 2 N := .of_card (n := 1) (by rw [Nat.card_eq_fintype_card]; decide)
  exact ⟨inferInstance, U, ‹_›, ‹_›, isBlockIdempotent_orbitBlockIdempotent 2 (hpN.to_quotient ⊥) U⟩

end MonoidAlgebra

end
