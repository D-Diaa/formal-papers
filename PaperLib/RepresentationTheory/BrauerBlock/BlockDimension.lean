module

public import PaperLib.GroupTheory.Finite.UpperPSeries
public import PaperLib.RepresentationTheory.BrauerBlock.BlockDefectCover
public import PaperLib.RepresentationTheory.BrauerBlock.BrauerCharacter
public import PaperLib.RepresentationTheory.BrauerBlock.HenselianLift
public import PaperLib.RepresentationTheory.BrauerBlock.SchurGroupAlgebra
public import TauCeti.RepresentationTheory.Symmetric.Standard

import PaperLib.RepresentationTheory.BrauerBlock.CoprimeRadical
import PaperLib.RepresentationTheory.BrauerBlock.PNilpotentBlock
import TauCeti.Algebra.Module.ProjectiveCover.Existence
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.SymmetricThree.CharThree.Simple
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.SymmetricThree.CharTwo.Simple

/-!
# Block Algebra Dimension Formula and Holm--Willems Inequality for $p$-Length at Most One

For a finite group $G$ of $p$-length at most $1$ over a field $F$ of characteristic $p$ with
`Algebra.IsSchurSplit F F[G]`: (1) $O_{p',p}(G)$ is $p$-nilpotent of $p'$-index; (2) projective
covers $P \to S$ in $b \in \mathrm{Bl}(G)$ satisfy $\dim_F P = |D| \dim_F S$; (3)
$\dim_F(b F[G]) = |D| \sum_{S \in \mathrm{IBr}(b)} (\dim_F S)^2$; and (4) Holm--Willems holds with
equality iff $|\mathrm{IBr}(b)| = 1$, witnessed on $\mathrm{Sym}(3)$ across $p = 2$ and $p = 3$.

## Main declarations

* `Group.isPNilpotent_upperPSeries_two`,
  `Subgroup.not_dvd_index_upperPSeries_two_of_isPLengthAtMostOne`: $O_{p',p}(G)$ properties.
* `MonoidAlgebra.finrank_projectiveCover_eq_of_isPLengthAtMostOne`,
  `MonoidAlgebra.finrank_span_singleton_eq_of_isPLengthAtMostOne`,
  `MonoidAlgebra.finrank_span_div_card_eq_sum_brauerCharacter_sq`: projective & block dimensions.
* `MonoidAlgebra.finrank_span_le_card_belongsToBlock_mul_of_isPLengthAtMostOne`,
  `MonoidAlgebra.finrank_span_eq_card_belongsToBlock_mul_iff`,
  `MonoidAlgebra.holm_willems_perm_fin_three_char_two_and_three`: Holm--Willems inequality.
-/

public section

open CategoryTheory
open scoped MonoidAlgebra MonoidAlgebra.Conj Pointwise TensorProduct ModuleCat.Algebra

universe u v w w'

/-- In any finite group $G$, the second upper $p$-series term $O_{p',p}(G)$ is $p$-nilpotent. -/
theorem Group.isPNilpotent_upperPSeries_two (p : ℕ) (G : Type*) [Group G] [Finite G] :
    Group.IsPNilpotent p (Subgroup.upperPSeries p G 2) := by
  let U := Subgroup.upperPSeries p G 2; let O := Subgroup.piCore ({p}ᶜ : Set ℕ) G
  let OU := Subgroup.piCore ({p}ᶜ : Set ℕ) U; rw [Group.isPNilpotent_iff_isPGroup_quotient_piCore]
  let ι : ↥(O.subgroupOf U) →* O := ⟨⟨fun x ↦ ⟨x.1.1, x.2⟩, rfl⟩, fun _ _ ↦ rfl⟩
  have hle : O.subgroupOf U ≤ OU := Subgroup.le_piCore_of_isPiGroup
    ((Subgroup.isPiGroup_piCore ({p}ᶜ : Set ℕ) G).of_injective ι fun _ _ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : O ↦ (z : G)) h)))
  refine (Subgroup.isPGroup_upperPSeries_two_quotient_piCore p G).of_surjective
    (QuotientGroup.map (O.subgroupOf U) OU (MonoidHom.id U) (show O.subgroupOf U ≤ _ from hle))
    fun q ↦ ?_
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective OU q; exact ⟨QuotientGroup.mk' _ u, rfl⟩

/-- If a finite group $G$ has $p$-length at most $1$ at a prime $p$, $p \nmid [G : O_{p',p}(G)]$. -/
theorem Subgroup.not_dvd_index_upperPSeries_two_of_isPLengthAtMostOne {p : ℕ} {G : Type*}
    [Group G] [Finite G] (hp : p.Prime) (hG : Group.IsPLengthAtMostOne p G) :
    ¬ p ∣ (Subgroup.upperPSeries p G 2).index := by
  have hQ := Group.isPiGroup_quotient_upperPSeries_two_iff_isPLengthAtMostOne.mpr hG
  rw [Subgroup.index_eq_card]
  exact fun hdvd ↦ (isPiGroup_iff_prime_dvd_card.mp hQ p hp hdvd) (Set.mem_singleton p)

namespace MonoidAlgebra

private theorem isProjectiveCover_piMap {R ι : Type*} [Ring R] [Finite ι] {P W : ι → Type*}
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)] [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
    {f : ∀ i, P i →ₗ[R] W i} (hf : ∀ i, TauCeti.IsProjectiveCover (f i)) :
    TauCeti.IsProjectiveCover (LinearMap.piMap f) := by
  classical
  let _ := Fintype.ofFinite ι; have : ∀ i, Module.Projective R (P i) := fun i ↦ (hf i).projective
  have : Module.Projective R (∀ i, P i) :=
    Module.Projective.of_equiv (DFinsupp.linearEquivFunOnFintype (R := R) (ι := ι) (M := P))
  refine ⟨inferInstance, fun y ↦ ⟨fun i ↦ ((hf i).surjective (y i)).choose,
    funext fun i ↦ ((hf i).surjective (y i)).choose_spec⟩,
    (Finset.sup_induction (s := (Finset.univ : Finset ι)) TauCeti.isSuperfluous_bot
      (fun _ ha _ hb ↦ ha.sup hb) fun i _ ↦
        (hf i).isSuperfluous_ker.map (LinearMap.single R P i)).mono fun g hg ↦ ?_⟩
  rw [← Finset.univ_sum_single g]; exact Submodule.sum_mem _ fun i _ ↦ (Finset.le_sup
    (f := fun j : ι ↦ (LinearMap.ker (f j)).map (LinearMap.single R P j))
    (Finset.mem_univ i)) ⟨g i, congrFun (LinearMap.mem_ker.mp hg) i, rfl⟩

private theorem exists_finset_isSimpleModule_pi_equiv_of_isSemisimpleModule {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [IsArtinian R M] [IsSemisimpleModule R M] :
    ∃ (s : Finset (Submodule R M)) (_ : ∀ W : s, IsSimpleModule R W.1),
      Nonempty ((∀ W : s, ↥W.1) ≃ₗ[R] M) := by
  classical
  obtain ⟨s, hind, hint⟩ := TauCeti.exists_isInternal_isIndecomposableModule (A := R) (M := M)
  refine ⟨s, fun W ↦ ?_, ⟨(DFinsupp.linearEquivFunOnFintype (R := R) (ι := s)
    (M := fun W : s ↦ ↥W.1)).symm.trans
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun W : s ↦ W.1) hint)⟩⟩
  have hW := hind W.1 W.2; have := hW.nontrivial
  refine (isSimpleModule_iff R W.1).mpr { eq_bot_or_eq_top := fun U ↦ ?_ }
  obtain ⟨Q, hUQ⟩ := exists_isCompl U
  exact (hW.eq_bot_or_eq_bot hUQ).imp id fun hQ ↦
    top_unique (by rw [← hUQ.sup_eq_top, hQ, sup_bot_eq])

private theorem jacobson_smul_top_eq_bot_of_isSimpleModule {R S : Type*} [Ring R]
    [IsArtinianRing R] [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
    Ring.jacobson R • (⊤ : Submodule R S) = ⊥ := by
  have := IsSimpleModule.nontrivial R S
  have hsup : TauCeti.IsSuperfluous (Ring.jacobson R • (⊤ : Submodule R S)) :=
    TauCeti.isSuperfluous_smul_top_of_isNilpotent IsSemiprimaryRing.isNilpotent
  exact (eq_bot_or_eq_top (Ring.jacobson R • (⊤ : Submodule R S))).resolve_right fun htop ↦
    bot_ne_top (α := Submodule R S) <| hsup.eq_top_of_sup_eq_top (by rw [htop, top_sup_eq])

private theorem exists_ideal_isProjectiveCover_of_isSimpleModule {R V : Type*} [Ring R]
    [IsSemiprimaryRing R] [AddCommGroup V] [Module R V] [IsSimpleModule R V] :
    ∃ (P : Ideal R) (f : ↥P →ₗ[R] V), TauCeti.IsProjectiveCover f := by
  have := IsSimpleModule.nontrivial R V; obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let p : R →ₗ[R] V := LinearMap.toSpanSingleton R V v
  have hp : Function.Surjective p := LinearMap.range_eq_top.mp <|
    (eq_bot_or_eq_top (LinearMap.range p)).resolve_left fun hbot ↦ hv <| by
      simpa [p] using (Submodule.eq_bot_iff _).mp hbot (p 1) (LinearMap.mem_range_self p 1)
  obtain ⟨P, hP⟩ := TauCeti.exists_isProjectiveCover_comp_subtype p hp
  exact ⟨P, p ∘ₗ P.subtype, hP⟩

private theorem mapRingHom_smul_tmul {F : Type u} {L : Type*} {G : Type v} [CommRing F]
    [CommRing L] [Algebra F L] [Monoid G] {M : Type w} [AddCommGroup M] [Module F M]
    [Module F[G] M] [IsScalarTower F F[G] M] (x : F[G]) (c : L) (m : M) :
    (mapRingHom G (algebraMap F L) x : L[G]) • (c ⊗ₜ[F] m) = c ⊗ₜ[F] (x • m) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, add_smul, add_smul, TensorProduct.tmul_add, hu, hv]
  | single g a =>
    rw [mapRingHom_single, single_smul_tmul, ← Algebra.smul_def, TensorProduct.smul_tmul,
      ← smul_assoc, smul_single, smul_eq_mul, mul_one]

section ProjectiveCoverDimension

variable (p : ℕ) [Fact p.Prime] {F : Type u} {G : Type v} [Field F] [CharP F p] [Group G] [Finite G]
  {b : F[G]} {D : Subgroup G} {S : Type w} [AddCommGroup S] [Module F S] [Module F[G] S]
  [IsScalarTower F F[G] S] [IsSimpleModule F[G] S] {P : Type w'} [AddCommGroup P] [Module F P]
  [Module F[G] P] [IsScalarTower F F[G] P] {f : P →ₗ[F[G]] S}

/-- **Projective cover dimension over algebraically closed fields**: $\dim_F P = |D| \dim_F S$. -/
theorem finrank_projectiveCover_eq_of_normal_isPNilpotent_of_isAlgClosed [IsAlgClosed F]
    (N : Subgroup G) [N.Normal] (hN : Group.IsPNilpotent p N) (hndvd : ¬ p ∣ N.index)
    (hb : Ring.IsBlockIdempotent b) (hD : IsDefectGroup b D) (hS : BelongsToBlock b S)
    (hf : TauCeti.IsProjectiveCover f) :
    Module.finrank F P = Nat.card D * Module.finrank F S := by
  classical
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite N
  have hcop : IsUnit (N.index : F) := Ne.isUnit (mt (CharP.cast_eq_zero_iff F p N.index).mp hndvd)
  let _ : Module.Finite F F[G] := .of_basis (basis G F)
  let _ : Module.Finite F F[N] := .of_basis (basis N F)
  have : IsArtinianRing F[G] := .of_finite F F[G]; have : IsArtinianRing F[N] := .of_finite F F[N]
  have : FiniteDimensional F S :=
    Algebra.IsSchurSplit.finiteDimensional_of_isSimpleModule (k := F) (A := F[G]) S
  let _ : Module F[N] F[G] := (mapDomainRingHom F N.subtype).toModule
  let _ : Module F[N] P := Module.compHom P (mapDomainRingHom F N.subtype)
  let _ : Module F[N] S := Module.compHom S (mapDomainRingHom F N.subtype)
  have : IsScalarTower F[N] F[G] P := ⟨fun r y x ↦ mul_smul (mapDomain N.subtype r) y x⟩
  have : IsScalarTower F[N] F[G] S := ⟨fun r y x ↦ mul_smul (mapDomain N.subtype r) y x⟩
  have halg (c : F) : mapDomain N.subtype (algebraMap F F[N] c) = algebraMap F F[G] c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, mapDomain_smul,
      mapDomain_one]
  have : IsScalarTower F F[N] P := .of_algebraMap_smul fun c x ↦
    (halg c ▸ algebraMap_smul F[G] c x : mapDomain N.subtype (algebraMap F F[N] c) • x = c • x)
  have : IsScalarTower F F[N] S := .of_algebraMap_smul fun c x ↦
    (halg c ▸ algebraMap_smul F[G] c x : mapDomain N.subtype (algebraMap F F[N] c) • x = c • x)
  have : IsArtinian F[N] S := isArtinian_of_tower F inferInstance
  have hfN := hf.restrictScalars_monoidAlgebra_of_normal N hcop
  have hJN_bot : Ring.jacobson F[N] • (⊤ : Submodule F[N] S) = ⊥ := by
    rw [← jacobson_smul_top_restrictScalars_of_normal N hcop (P := S),
      jacobson_smul_top_eq_bot_of_isSimpleModule (R := F[G]), Submodule.restrictScalars_bot]
  have := TauCeti.isSemisimpleModule_quotient_jacobson_smul_top F[N] S
  have : IsSemisimpleModule F[N] S := IsSemisimpleModule.congr
    (Submodule.quotEquivOfEqBot (Ring.jacobson F[N] • (⊤ : Submodule F[N] S)) hJN_bot).symm
  obtain ⟨s, hW_simp, ⟨eS⟩⟩ :=
    exists_finset_isSimpleModule_pi_equiv_of_isSemisimpleModule (R := F[N]) (M := S)
  obtain ⟨e, he, hbe⟩ := exists_isBlockIdempotent_mul_conjOrbitSum_eq N hb
  obtain ⟨D_e, hDe⟩ := he.exists_isDefectGroup
  have hcard_eq := natCard_defectGroup_eq_of_not_dvd_index p N hndvd hb he hbe hD hDe
  have heg_blk (g : G) : Ring.IsBlockIdempotent (domCongr F F (MulAut.conjNormal g) e) := by
    let φ : F[N] ≃+* F[N] := (domCongr F F (MulAut.conjNormal g)).toRingEquiv
    exact (φ.isBlockIdempotent_iff (b := e)).mpr he
  have hex_conj (W : s) : ∃ g : G, BelongsToBlock (domCongr F F (MulAut.conjNormal g) e) W.1 := by
    by_contra! hnone; have := hW_simp W; have := IsSimpleModule.nontrivial F[N] W.1
    obtain ⟨w₀, hw₀⟩ := exists_ne (0 : ↥W.1)
    have horb_fix : conjOrbitSum (mapDomain N.subtype e) • w₀.1 = w₀.1 := by
      calc conjOrbitSum (mapDomain N.subtype e) • w₀.1
          = conjOrbitSum (mapDomain N.subtype e) • (b • w₀.1) := by
              rw [belongsToBlock_iff.mp hS w₀.1]
        _ = (b * conjOrbitSum (mapDomain N.subtype e)) • w₀.1 := by
              rw [← mul_smul, TauCeti.mul_comm_of_mem_centralIdempotents hb.mem_centralIdempotents]
        _ = w₀.1 := by rw [hbe, belongsToBlock_iff.mp hS w₀.1]
    have hsum0 : conjOrbitSum (mapDomain N.subtype e) • w₀.1 = 0 := by
      rw [conjOrbitSum_def, Finset.sum_smul]; refine Finset.sum_eq_zero fun z hz ↦ ?_
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hz
      have h0 := (belongsToBlock_or_smul_eq_zero_of_isSimpleModule
        (heg_blk g).mem_centralIdempotents).resolve_left (hnone g) w₀
      rw [conj_smul_mapDomain_subtype]; exact congrArg Subtype.val h0
    exact hw₀ (Subtype.ext (horb_fix.symm.trans hsum0))
  have hcov_ex (W : s) :
      ∃ (PW : Ideal F[N]) (fW : ↥PW →ₗ[F[N]] ↥W.1), TauCeti.IsProjectiveCover fW :=
    have := hW_simp W; exists_ideal_isProjectiveCover_of_isSimpleModule
  choose PW fW hfW using hcov_ex
  have : ∀ W : s, FiniteDimensional F ↥W.1 := fun W ↦
    Submodule.finiteDimensional_of_le (le_top : W.1.restrictScalars F ≤ ⊤)
  have : ∀ W : s, FiniteDimensional F ↥(PW W) := fun W ↦
    Submodule.finiteDimensional_of_le (le_top : (PW W).restrictScalars F ≤ ⊤)
  have hdim_PW (W : s) : Module.finrank F ↥(PW W) = Nat.card D * Module.finrank F ↥W.1 := by
    have := hW_simp W; obtain ⟨g, hW_blk⟩ := hex_conj W; let α : N ≃* N := MulAut.conjNormal g
    have hDeg := (isDefectGroup_domCongr_iff (k := F) α (D := D_e) (b := e)).mpr hDe
    rw [finrank_projectiveCover_eq_of_isPNilpotent p hN (heg_blk g) hDeg ↥W.1 hW_blk (hfW W),
      hcard_eq, Subgroup.card_map_of_injective (f := (α : N →* N)) α.injective]
  obtain ⟨eP, -⟩ := hfN.exists_linearEquiv
    ((isProjectiveCover_piMap hfW).comp (g := eS.toLinearMap) eS.surjective
      (by rw [LinearEquiv.ker]; exact TauCeti.isSuperfluous_bot))
  calc Module.finrank F P
      = ∑ W : s, Module.finrank F ↥(PW W) :=
          (eP.restrictScalars F).finrank_eq.trans (Module.finrank_pi_fintype F)
    _ = Nat.card D * ∑ W : s, Module.finrank F ↥W.1 :=
          (Finset.sum_congr rfl fun W _ ↦ hdim_PW W).trans (Finset.mul_sum _ _ _).symm
    _ = Nat.card D * Module.finrank F S := by
          rw [← Module.finrank_pi_fintype F, (eS.restrictScalars F).finrank_eq]

/-- **Projective cover dimension over Schur-split fields**: $\dim_F P = |D| \cdot \dim_F S$. -/
theorem finrank_projectiveCover_eq_of_normal_isPNilpotent [Algebra.IsSchurSplit F F[G]]
    (N : Subgroup G) [N.Normal] (hN : Group.IsPNilpotent p N) (hndvd : ¬ p ∣ N.index)
    (hb : Ring.IsBlockIdempotent b) (hD : IsDefectGroup b D) (hS : BelongsToBlock b S)
    (hf : TauCeti.IsProjectiveCover f) :
    Module.finrank F P = Nat.card D * Module.finrank F S := by
  let L := AlgebraicClosure F; let bL : L[G] := mapRingHom G (algebraMap F L) b
  have : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  have : FiniteDimensional F S :=
    Algebra.IsSchurSplit.finiteDimensional_of_isSimpleModule (k := F) (A := F[G]) S
  have : Module.Finite F[G] S := .of_restrictScalars_finite F F[G] S
  have hbL := (Ring.isBlockIdempotent_mapRingHom_iff (k := F) (L := L) (G := G) b).mpr hb
  have hDL := (isDefectGroup_mapRingHom_iff (F := F) (L := L) (b := b) (D := D)).mpr hD
  have : IsSimpleModule L[G] (L ⊗[F] S) := isSimpleModule_baseChange (k := F) (L := L) (G := G) S
  have hfL := isProjectiveCover_baseChange (k := F) (L := L) (G := G) hf
  have hSL : BelongsToBlock bL (L ⊗[F] S) := belongsToBlock_iff.mpr fun z ↦
    TensorProduct.inductionOn z (fun c s ↦ by
      change (mapRingHom G (algebraMap F L) b : L[G]) • (c ⊗ₜ[F] s) = c ⊗ₜ[F] s
      rw [mapRingHom_smul_tmul, belongsToBlock_iff.mp hS s])
      fun x y hx hy ↦ by rw [smul_add, hx, hy]
  have hdimL := finrank_projectiveCover_eq_of_normal_isPNilpotent_of_isAlgClosed p N hN hndvd
    hbL hDL hSL hfL
  rwa [Module.finrank_tensorProduct, Module.finrank_tensorProduct, Module.finrank_self, one_mul,
    one_mul] at hdimL

/-- **Projective cover dimension formula for $p$-length at most $1$**: $\dim_F P = |D| \dim_F S$. -/
theorem finrank_projectiveCover_eq_of_isPLengthAtMostOne [Algebra.IsSchurSplit F F[G]]
    (hG : Group.IsPLengthAtMostOne p G) (hb : Ring.IsBlockIdempotent b) (hD : IsDefectGroup b D)
    (hS : BelongsToBlock b S) (hf : TauCeti.IsProjectiveCover f) :
    Module.finrank F P = Nat.card D * Module.finrank F S :=
  finrank_projectiveCover_eq_of_normal_isPNilpotent p (Subgroup.upperPSeries p G 2)
    (Group.isPNilpotent_upperPSeries_two p G)
    (Subgroup.not_dvd_index_upperPSeries_two_of_isPLengthAtMostOne Fact.out hG) hb hD hS hf

end ProjectiveCoverDimension

section CornerEquiv

variable {k : Type u} {G : Type v} [CommRing k] [Monoid G] {b : k[G]}

/-- Canonical $k$-linear equivalence between `b k[G] b` and `Ideal.span {b}`. -/
@[expose]
noncomputable def cornerLinearEquivSpanSingleton (hb : b ∈ TauCeti.centralIdempotents k[G]) :
    (TauCeti.isIdempotentElem_of_mem_centralIdempotents hb).Corner ≃ₗ[k]
      Ideal.span ({b} : Set k[G]) where
  toFun c := ⟨c.1, (TauCeti.mem_span_singleton_iff_mul_eq_self
    (TauCeti.isIdempotentElem_of_mem_centralIdempotents hb)).mpr
      ((TauCeti.isIdempotentElem_of_mem_centralIdempotents hb).corner_val_mul c)⟩
  map_add' x y := Subtype.ext (IsIdempotentElem.Corner.val_add x y)
  map_smul' r x := Subtype.ext (IsIdempotentElem.Corner.val_smul r x)
  invFun x := (TauCeti.isIdempotentElem_of_mem_centralIdempotents hb).compress x.1
  left_inv c := Subtype.ext <| by
    let hi := TauCeti.isIdempotentElem_of_mem_centralIdempotents hb
    rw [IsIdempotentElem.val_compress, hi.mul_corner_val, hi.corner_val_mul]
  right_inv x := Subtype.ext <| by
    have hxb := (TauCeti.mem_span_singleton_iff_mul_eq_self
      (TauCeti.isIdempotentElem_of_mem_centralIdempotents hb)).mp x.2
    rw [IsIdempotentElem.val_compress, mul_assoc, hxb,
      TauCeti.mul_comm_of_mem_centralIdempotents hb x.1, hxb]

@[simp, grind =]
theorem coe_cornerLinearEquivSpanSingleton_apply (hb : b ∈ TauCeti.centralIdempotents k[G])
    (c : (TauCeti.isIdempotentElem_of_mem_centralIdempotents hb).Corner) :
    (cornerLinearEquivSpanSingleton hb c : k[G]) = c.1 := (rfl)

@[simp, grind =]
theorem val_cornerLinearEquivSpanSingleton_symm_apply (hb : b ∈ TauCeti.centralIdempotents k[G])
    (x : Ideal.span ({b} : Set k[G])) :
    ((cornerLinearEquivSpanSingleton hb).symm x).1 = b * x.1 * b :=
  (TauCeti.isIdempotentElem_of_mem_centralIdempotents hb).val_compress x.1

/-- For any central idempotent $b \in k[G]$, `b k[G] b` and `Ideal.span {b}` have equal $k$-rank. -/
theorem finrank_corner_eq_finrank_span_singleton (hb : b ∈ TauCeti.centralIdempotents k[G]) :
    Module.finrank k (TauCeti.isIdempotentElem_of_mem_centralIdempotents hb).Corner =
      Module.finrank k (Ideal.span ({b} : Set k[G])) :=
  (cornerLinearEquivSpanSingleton hb).finrank_eq

end CornerEquiv

private noncomputable def homSpanSingletonEquiv {F : Type u} {G : Type v} [Field F] [Group G]
    {b : F[G]} (hb : b ∈ TauCeti.centralIdempotents F[G]) {M : Type w} [AddCommGroup M]
    [Module F M] [Module F[G] M] [IsScalarTower F F[G] M] (hM : BelongsToBlock b M) :
    (Ideal.span ({b} : Set F[G]) →ₗ[F[G]] M) ≃ₗ[F] M :=
  { toFun := fun φ ↦ φ ⟨b, Ideal.mem_span_singleton_self b⟩, map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    invFun := fun m ↦ { toFun := fun x ↦ x.1 • m, map_add' := fun x y ↦ add_smul x.1 y.1 m
                        map_smul' := fun r x ↦ mul_smul r x.1 m }
    left_inv := fun φ ↦ LinearMap.ext fun x ↦ by
      change x.1 • φ ⟨b, Ideal.mem_span_singleton_self b⟩ = φ x; rw [← φ.map_smul]; congr 1
      exact Subtype.ext ((TauCeti.mem_span_singleton_iff_mul_eq_self
        (TauCeti.isIdempotentElem_of_mem_centralIdempotents hb)).mp x.2)
    right_inv := fun m ↦ belongsToBlock_iff.mp hM m }

private theorem finrank_end_eq_one_of_isSchurSplit {F : Type u} {A : Type v} {M : Type w}
    [Field F] [Ring A] [Algebra F A] [AddCommGroup M] [Module F M] [Module A M]
    [IsScalarTower F A M] (hM : Module.IsSchurSplit F A M) :
    Module.finrank F (Module.End A M) = 1 := by
  have := hM.isSimpleModule; have := IsSimpleModule.nontrivial A M
  refine (LinearEquiv.ofBijective (Algebra.linearMap F (Module.End A M))
    ⟨(algebraMap F (Module.End A M)).injective, fun φ ↦ ?_⟩).symm.finrank_eq.trans
      (Module.finrank_self F)
  obtain ⟨c, hc⟩ := hM.exists_smul_eq φ; refine ⟨c, LinearMap.ext fun v ↦ ?_⟩
  rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
    one_apply_eq_self, hc v]

private noncomputable def piHomLinearEquiv {F R ι N : Type*} [CommSemiring F] [Semiring R]
    [Fintype ι] [DecidableEq ι] {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [AddCommMonoid N] [Module F N] [Module R N] [SMulCommClass R F N] :
    (∀ i : ι, (M i →ₗ[R] N)) ≃ₗ[F] ((∀ i : ι, M i) →ₗ[R] N) where
  toFun g :=
    { toFun := fun x ↦ (Finset.univ : Finset ι).sum fun i ↦ g i (x i)
      map_add' := fun _ _ ↦ by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ map_add (g i) _ _
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (g i).map_smul r (x i) }
  map_add' _ _ := LinearMap.ext fun _ ↦ Finset.sum_add_distrib
  map_smul' c g := LinearMap.ext fun x ↦
    (Finset.smul_sum (r := c) (s := (Finset.univ : Finset ι)) (f := fun i ↦ g i (x i))).symm
  invFun ψ i := ψ ∘ₗ LinearMap.single R M i
  left_inv g := funext fun i ↦ LinearMap.ext fun x ↦ by
    change ((Finset.univ : Finset ι).sum fun j ↦ g j (LinearMap.single R M i x j)) = g i x
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [LinearMap.single_apply, hji.symm])
      (fun h ↦ (h (Finset.mem_univ i)).elim)]; simp
  right_inv ψ := LinearMap.ext fun x ↦ by
    change ((Finset.univ : Finset ι).sum fun i ↦ ψ (LinearMap.single R M i (x i))) = ψ x
    have hs : ((Finset.univ : Finset ι).sum fun i ↦ LinearMap.single R M i (x i)) = x :=
      Finset.univ_sum_single x
    rw [← map_sum, hs]

/-- **Schur-split block dimension decomposition**: $\dim_F(b F[G]) = \sum \dim_F S_i \dim_F P_i$. -/
theorem finrank_span_singleton_eq_sum_mul_projectiveCover {F : Type u} {G : Type v} {I : Type*}
    [Field F] [Group G] [Finite G] [Algebra.IsSchurSplit F F[G]]
    {b : F[G]} (hb : b ∈ TauCeti.centralIdempotents F[G])
    (S : I → FGModuleCat.{max u v} F[G]) [∀ i, IsSimpleModule F[G] (S i)]
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type (max u v)) ≃ₗ[F[G]] S j))
    (hSexhaustive : TauCeti.IsExhaustiveSimpleFamily S) [Fintype {i : I // BelongsToBlock b (S i)}]
    {P : {i : I // BelongsToBlock b (S i)} → Type w} [∀ i, AddCommGroup (P i)]
    [∀ i, Module F (P i)] [∀ i, Module F[G] (P i)] [∀ i, IsScalarTower F F[G] (P i)]
    {f : ∀ i, P i →ₗ[F[G]] S i.1} (hf : ∀ i, TauCeti.IsProjectiveCover (f i)) :
    Module.finrank F (Ideal.span ({b} : Set F[G])) = ∑ i : {i : I // BelongsToBlock b (S i)},
      Module.finrank F (S i.1) * Module.finrank F (P i) := by
  classical
  let _ := Fintype.ofFinite G; let _ : Module.Finite F F[G] := .of_basis (basis G F)
  have : IsArtinianRing F[G] := .of_finite F F[G]; let B : Ideal F[G] := Ideal.span ({b} : Set F[G])
  let JB : Submodule F[G] B := Ring.jacobson F[G] • ⊤; let H := B ⧸ JB
  have hb_idem := TauCeti.isIdempotentElem_of_mem_centralIdempotents hb
  have : Module.Projective F[G] B := Module.Projective.of_split B.subtype
    { toFun := fun x ↦ ⟨x * b, Submodule.smul_mem _ x (Ideal.mem_span_singleton_self b)⟩
      map_add' := fun x y ↦ Subtype.ext (add_mul x y b)
      map_smul' := fun r x ↦ Subtype.ext (mul_assoc r x b) }
    (LinearMap.ext fun x ↦
      Subtype.ext ((TauCeti.mem_span_singleton_iff_mul_eq_self hb_idem).mp x.2))
  have hcovB : TauCeti.IsProjectiveCover JB.mkQ :=
    TauCeti.isProjectiveCover_mkQ_smul_top_of_isNilpotent IsSemiprimaryRing.isNilpotent
  have : FiniteDimensional F B :=
    Submodule.finiteDimensional_of_le (le_top : B.restrictScalars F ≤ ⊤)
  have : FiniteDimensional F H := .of_surjective (JB.mkQ.restrictScalars F) JB.mkQ_surjective
  have : IsArtinian F[G] H := isArtinian_of_tower F inferInstance
  have : IsSemisimpleModule F[G] H := TauCeti.isSemisimpleModule_quotient_jacobson_smul_top F[G] B
  obtain ⟨s, hW_simp, ⟨eH⟩⟩ :=
    exists_finset_isSimpleModule_pi_equiv_of_isSemisimpleModule (R := F[G]) (M := H)
  have hH_blk : BelongsToBlock b H := belongsToBlock_iff.mpr fun q ↦ by
    obtain ⟨x, rfl⟩ := JB.mkQ_surjective q; rw [← JB.mkQ.map_smul]; congr 1; apply Subtype.ext
    change b * x.1 = x.1; rw [TauCeti.mul_comm_of_mem_centralIdempotents hb x.1]
    exact (TauCeti.mem_span_singleton_iff_mul_eq_self hb_idem).mp x.2
  let J := {i : I // BelongsToBlock b (S i)}
  have : ∀ k : J, FiniteDimensional F (P k) := fun k ↦
    have := (hf k).finite; Module.Finite.trans F[G] (P k)
  have hex_idx (W : s) : ∃ j : J, Nonempty (↥W.1 ≃ₗ[F[G]] S j.1) := by
    have := hW_simp W
    have : FiniteDimensional F ↥W.1 :=
      Submodule.finiteDimensional_of_le (le_top : W.1.restrictScalars F ≤ ⊤)
    have : Module.Finite F[G] ↥W.1 := .of_restrictScalars_finite F F[G] ↥W.1
    obtain ⟨i, ⟨eWi⟩⟩ := (TauCeti.isExhaustiveSimpleFamily_iff S).mp hSexhaustive
      (FGModuleCat.of F[G] ↥W.1) inferInstance
    refine ⟨⟨i, belongsToBlock_iff.mpr fun y ↦ ?_⟩, ⟨eWi⟩⟩
    obtain ⟨w, rfl⟩ := eWi.surjective y; rw [← eWi.map_smul]; congr 1
    exact Subtype.ext (belongsToBlock_iff.mp hH_blk w.1)
  let idx (W : s) : J := (hex_idx W).choose
  let ePi : (∀ W : s, S (idx W).1) ≃ₗ[F[G]] H :=
    (LinearEquiv.piCongrRight fun W : s ↦ (hex_idx W).choose_spec.some.symm).trans eH
  obtain ⟨eB, -⟩ := hcovB.exists_linearEquiv
    ((isProjectiveCover_piMap fun W : s ↦ hf (idx W)).comp (g := ePi.toLinearMap) ePi.surjective
      (by rw [LinearEquiv.ker]; exact TauCeti.isSuperfluous_bot))
  have hcard_fiber (j : J) :
      (Finset.univ.filter fun W : s ↦ idx W = j).card = Module.finrank F (S j.1) := by
    have hJS_bot := jacobson_smul_top_eq_bot_of_isSimpleModule (R := F[G]) (S := S j.1)
    have hvan (φ : B →ₗ[F[G]] S j.1) : JB ≤ LinearMap.ker φ :=
      (Submodule.smul_top_le_comap_smul_top (Ring.jacobson F[G]) φ).trans
        (by rw [hJS_bot, Submodule.comap_bot])
    let eHomQ : (H →ₗ[F[G]] S j.1) ≃ₗ[F] (B →ₗ[F[G]] S j.1) :=
      { toFun := fun ψ ↦ ψ.comp JB.mkQ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        invFun := fun φ ↦ JB.liftQ φ (hvan φ),
        left_inv := fun ψ ↦ LinearMap.ext fun q ↦ by obtain ⟨x, rfl⟩ := JB.mkQ_surjective q; rfl,
        right_inv := fun _ ↦ LinearMap.ext fun _ ↦ rfl }
    let eHomPi : (∀ W : s, (S (idx W).1 →ₗ[F[G]] S j.1)) ≃ₗ[F] (H →ₗ[F[G]] S j.1) :=
      (piHomLinearEquiv (F := F) (R := F[G]) (ι := s)).trans (ePi.congrLeft (S j.1) F)
    have hhom_dim (W : s) : Module.finrank F (S (idx W).1 →ₗ[F[G]] S j.1) =
        if idx W = j then 1 else 0 := by
      by_cases hWj : idx W = j
      · subst hWj; rw [ite_eq_left rfl]; exact finrank_end_eq_one_of_isSchurSplit
          (Algebra.IsSchurSplit.isSchurSplit (k := F) (A := F[G]) (S (idx W).1))
      · rw [ite_eq_right hWj]
        have : Subsingleton (S (idx W).1 →ₗ[F[G]] S j.1) := ⟨fun φ₁ φ₂ ↦ by
          by_contra hdiff; have hne0 : φ₁ - φ₂ ≠ 0 := sub_ne_zero.mpr hdiff
          have hker := (eq_bot_or_eq_top (LinearMap.ker (φ₁ - φ₂))).resolve_right fun htop ↦
            hne0 (LinearMap.ker_eq_top.mp htop)
          have hrange := (eq_bot_or_eq_top (LinearMap.range (φ₁ - φ₂))).resolve_left fun hbot ↦
            hne0 (LinearMap.range_eq_bot.mp hbot)
          exact (hSnoniso (fun h1 ↦ hWj (Subtype.ext h1))).false (LinearEquiv.ofBijective
            (φ₁ - φ₂) ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hrange⟩)⟩
        exact Module.finrank_zero_of_subsingleton
    have : ∀ k : J, FiniteDimensional F (S k.1) := fun k ↦ Module.Finite.trans F[G] (S k.1)
    have : ∀ W : s, FiniteDimensional F (S (idx W).1 →ₗ[F[G]] S j.1) := fun W ↦
      .of_injective (LinearMap.restrictScalarsₗ F F[G] (S (idx W).1) (S j.1) F)
        (fun _ _ h ↦ LinearMap.ext fun x ↦ LinearMap.congr_fun h x)
    symm
    calc Module.finrank F (S j.1)
        = Module.finrank F (∀ W : s, (S (idx W).1 →ₗ[F[G]] S j.1)) :=
            ((homSpanSingletonEquiv hb j.2).symm.finrank_eq.trans eHomQ.symm.finrank_eq).trans
              eHomPi.symm.finrank_eq
      _ = ∑ W : s, if idx W = j then 1 else 0 :=
            (Module.finrank_pi_fintype F).trans (Finset.sum_congr rfl fun W _ ↦ hhom_dim W)
      _ = (Finset.univ.filter fun W : s ↦ idx W = j).card := by simp
  calc Module.finrank F B
      = ∑ W : s, Module.finrank F (P (idx W)) :=
          (eB.restrictScalars F).finrank_eq.trans (Module.finrank_pi_fintype F)
    _ = ∑ j : J, ∑ W ∈ Finset.univ.filter (fun W : s ↦ idx W = j), Module.finrank F (P (idx W)) :=
          (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
    _ = ∑ j : J, Module.finrank F (S j.1) * Module.finrank F (P j) := Finset.sum_congr rfl
          fun j _ ↦ by
            rw [Finset.sum_congr rfl (fun W hW ↦ by rw [(Finset.mem_filter.mp hW).2] :
              ∀ W ∈ Finset.univ.filter (fun W : s ↦ idx W = j),
                Module.finrank F (P (idx W)) = Module.finrank F (P j)),
              Finset.sum_const, smul_eq_mul, hcard_fiber j]

/-- Every defect group $D$ of a block idempotent $b \in F[G]$ satisfies $0 < |D|$. -/
theorem IsDefectGroup.natCard_pos (p : ℕ) [Fact p.Prime] {F : Type u} {G : Type v} [Field F]
    [CharP F p] [Group G] [Finite G] {b : F[G]} (hb : Ring.IsBlockIdempotent b) {D : Subgroup G}
    (hD : IsDefectGroup b D) : 0 < Nat.card D :=
  (hD.exists_card_eq_pow p hb).choose_spec.2

section PLengthOneFormulas

variable (p : ℕ) [Fact p.Prime] {F : Type u} {G : Type v} {I : Type*}
  [Field F] [CharP F p] [Group G] [Finite G] [Algebra.IsSchurSplit F F[G]]
  {b : F[G]} {D : Subgroup G} (S : I → FGModuleCat.{max u v} F[G]) [∀ i, IsSimpleModule F[G] (S i)]
  [Fintype {i : I // BelongsToBlock b (S i)}]

/-- **Block dimension formula ($p$-length $\le 1$)**: $\dim_F(b F[G]) = |D| \sum (\dim_F S_i)^2$. -/
theorem finrank_span_singleton_eq_of_isPLengthAtMostOne (hG : Group.IsPLengthAtMostOne p G)
    (hb : Ring.IsBlockIdempotent b) (hD : IsDefectGroup b D)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type (max u v)) ≃ₗ[F[G]] S j))
    (hSexhaustive : TauCeti.IsExhaustiveSimpleFamily S) :
    Module.finrank F (Ideal.span ({b} : Set F[G])) =
      Nat.card D * ∑ i : {i : I // BelongsToBlock b (S i)}, Module.finrank F (S i.1) ^ 2 := by
  let _ := Fintype.ofFinite G; let _ : Module.Finite F F[G] := .of_basis (basis G F)
  have : IsArtinianRing F[G] := .of_finite F F[G]
  have hcov_ex : ∀ j : {i : I // BelongsToBlock b (S i)},
      ∃ (Pj : Ideal F[G]) (f : ↥Pj →ₗ[F[G]] S j.1), TauCeti.IsProjectiveCover f :=
    fun _ ↦ exists_ideal_isProjectiveCover_of_isSimpleModule
  choose Pj f hf using hcov_ex
  rw [finrank_span_singleton_eq_sum_mul_projectiveCover (P := fun j ↦ ↥(Pj j))
    hb.mem_centralIdempotents S hSnoniso hSexhaustive hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [finrank_projectiveCover_eq_of_isPLengthAtMostOne p hG hb hD j.2 (hf j), sq]; ring

/-- **Corner-algebra block dimension formula**: $\dim_F(b F[G] b) = |D| \sum (\dim_F S_i)^2$. -/
theorem finrank_corner_eq_of_isPLengthAtMostOne (hG : Group.IsPLengthAtMostOne p G)
    (hb : Ring.IsBlockIdempotent b) (hD : IsDefectGroup b D)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type (max u v)) ≃ₗ[F[G]] S j))
    (hSexhaustive : TauCeti.IsExhaustiveSimpleFamily S) :
    Module.finrank F hb.isIdempotentElem.Corner =
      Nat.card D * ∑ i : {i : I // BelongsToBlock b (S i)}, Module.finrank F (S i.1) ^ 2 :=
  (finrank_corner_eq_finrank_span_singleton hb.mem_centralIdempotents).trans
    (finrank_span_singleton_eq_of_isPLengthAtMostOne p S hG hb hD hSnoniso hSexhaustive)

/-- **Divided $\mathbb{Q}$-cast block dimension formula** for $p$-length at most $1$. -/
theorem rat_finrank_span_div_card_eq_sum_sq (hG : Group.IsPLengthAtMostOne p G)
    (hb : Ring.IsBlockIdempotent b) (hD : IsDefectGroup b D)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type (max u v)) ≃ₗ[F[G]] S j))
    (hSexhaustive : TauCeti.IsExhaustiveSimpleFamily S) :
    (Module.finrank F (Ideal.span ({b} : Set F[G])) : ℚ) / (Nat.card D : ℚ) =
      ∑ i : {i : I // BelongsToBlock b (S i)}, (Module.finrank F (S i.1) : ℚ) ^ 2 := by
  rw [finrank_span_singleton_eq_of_isPLengthAtMostOne p S hG hb hD hSnoniso hSexhaustive,
    Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (hD.natCard_pos p hb).ne'),
    Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Nat.cast_pow _ 2

/-- **Divided $\mathbb{R}$-cast block dimension formula** for $p$-length at most $1$. -/
theorem real_finrank_span_div_card_eq_sum_sq (hG : Group.IsPLengthAtMostOne p G)
    (hb : Ring.IsBlockIdempotent b) (hD : IsDefectGroup b D)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type (max u v)) ≃ₗ[F[G]] S j))
    (hSexhaustive : TauCeti.IsExhaustiveSimpleFamily S) :
    (Module.finrank F (Ideal.span ({b} : Set F[G])) : ℝ) / (Nat.card D : ℝ) =
      ∑ i : {i : I // BelongsToBlock b (S i)}, (Module.finrank F (S i.1) : ℝ) ^ 2 := by
  rw [finrank_span_singleton_eq_of_isPLengthAtMostOne p S hG hb hD hSnoniso hSexhaustive,
    Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (hD.natCard_pos p hb).ne'),
    Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Nat.cast_pow _ 2

end PLengthOneFormulas

/-- **Brauer-character degree-square block dimension identity** over $(K, R, F)$. -/
theorem finrank_span_div_card_eq_sum_brauerCharacter_sq {p : ℕ} [Fact p.Prime]
    {R K F G : Type u} {I : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Field K] [CharZero K] [Algebra R K]
    [IsFractionRing R K] [Field F] [Algebra R F] [CharP F p] [Group G] [Finite G]
    [Algebra.IsSchurSplit F F[G]] (hπ_surj : Function.Surjective (algebraMap R F))
    (hπ_ker : RingHom.ker (algebraMap R F) = IsLocalRing.maximalIdeal R)
    (hG : Group.IsPLengthAtMostOne p G) {b : F[G]} (hb : Ring.IsBlockIdempotent b)
    {D : Subgroup G} (hD : IsDefectGroup b D) (S : I → FGModuleCat.{u} F[G])
    [∀ i, IsSimpleModule F[G] (S i)]
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[F[G]] S j))
    (hSexhaustive : TauCeti.IsExhaustiveSimpleFamily S)
    [Fintype {i : I // BelongsToBlock b (S i)}] :
    (Module.finrank F (Ideal.span ({b} : Set F[G])) : K) / (Nat.card D : K) =
      ∑ i : {i : I // BelongsToBlock b (S i)},
        TauCeti.brauerCharacter (p := p) (K := K) hπ_surj hπ_ker (S i.1) 1 ^ 2 := by
  rw [finrank_span_singleton_eq_of_isPLengthAtMostOne p S hG hb hD hSnoniso hSexhaustive,
    Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (hD.natCard_pos p hb).ne'),
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_pow, TauCeti.brauerCharacter_apply_one hπ_surj hπ_ker (S i.1)]

private theorem exists_belongsToBlock_exhaustive {F : Type u} {G : Type v} {I : Type*} [Ring F]
    [Monoid G] {b : F[G]} (hb : Ring.IsBlockIdempotent b)
    (S : I → FGModuleCat.{max u v} F[G]) (hSexhaustive : TauCeti.IsExhaustiveSimpleFamily S) :
    ∃ i : I, BelongsToBlock b (S i) := by
  obtain ⟨𝔪, hsimp, hbQ⟩ := exists_isSimpleModule_belongsToBlock hb
  have : Module.Finite F[G] (F[G] ⧸ 𝔪) := .of_surjective 𝔪.mkQ 𝔪.mkQ_surjective
  obtain ⟨i, ⟨e⟩⟩ := (TauCeti.isExhaustiveSimpleFamily_iff S).mp hSexhaustive
    (FGModuleCat.of F[G] (F[G] ⧸ 𝔪)) hsimp
  exact ⟨i, belongsToBlock_iff.mpr fun s ↦
    e.symm.injective (by rw [e.symm.map_smul, belongsToBlock_iff.mp hbQ (e.symm s)])⟩

/-- Every block idempotent $b \in F[G]$ has strictly positive $|\mathrm{IBr}(b)|$. -/
theorem natCard_belongsToBlock_pos {F : Type u} {G : Type v} {I : Type*} [Field F] [Group G]
    {b : F[G]} (hb : Ring.IsBlockIdempotent b) (S : I → FGModuleCat.{max u v} F[G])
    (hSexhaustive : TauCeti.IsExhaustiveSimpleFamily S)
    [Finite {i : I // BelongsToBlock b (S i)}] :
    0 < Nat.card {i : I // BelongsToBlock b (S i)} := by
  obtain ⟨i₀, hi₀⟩ := exists_belongsToBlock_exhaustive hb S hSexhaustive
  have : Nonempty {i : I // BelongsToBlock b (S i)} := ⟨⟨i₀, hi₀⟩⟩; exact Nat.card_pos

/-- Explicit denominator positivity guard: $0 < |\mathrm{IBr}(b)| \cdot |D|$. -/
theorem natCard_belongsToBlock_mul_defectGroup_pos (p : ℕ) [Fact p.Prime] {F : Type u} {G : Type v}
    {I : Type*} [Field F] [CharP F p] [Group G] [Finite G] {b : F[G]}
    (hb : Ring.IsBlockIdempotent b) {D : Subgroup G} (hD : IsDefectGroup b D)
    (S : I → FGModuleCat.{max u v} F[G]) (hSexhaustive : TauCeti.IsExhaustiveSimpleFamily S)
    [Finite {i : I // BelongsToBlock b (S i)}] :
    0 < Nat.card {i : I // BelongsToBlock b (S i)} * Nat.card D :=
  Nat.mul_pos (natCard_belongsToBlock_pos hb S hSexhaustive) (hD.natCard_pos p hb)

private theorem sum_finrank_sq_belongsToBlock_pos {F : Type u} {G : Type v} {I : Type*} [Field F]
    [Group G] [Finite G] {b : F[G]} (hb : Ring.IsBlockIdempotent b)
    (S : I → FGModuleCat.{max u v} F[G]) [∀ i, IsSimpleModule F[G] (S i)]
    (hSexhaustive : TauCeti.IsExhaustiveSimpleFamily S)
    [Fintype {i : I // BelongsToBlock b (S i)}] :
    0 < ∑ i : {i : I // BelongsToBlock b (S i)}, Module.finrank F (S i.1) ^ 2 := by
  let _ := Fintype.ofFinite G; let _ : Module.Finite F F[G] := .of_basis (basis G F)
  obtain ⟨i₀, hi₀⟩ := exists_belongsToBlock_exhaustive hb S hSexhaustive
  let j₀ : {i : I // BelongsToBlock b (S i)} := ⟨i₀, hi₀⟩
  have : Nontrivial (S j₀.1) := IsSimpleModule.nontrivial F[G] (S j₀.1)
  have : FiniteDimensional F (S j₀.1) := Module.Finite.trans F[G] (S j₀.1)
  exact (pow_pos (Module.finrank_pos (R := F) (M := S j₀.1)) 2).trans_le (Finset.single_le_sum
    (f := fun i : {i : I // BelongsToBlock b (S i)} ↦ Module.finrank F (S i.1) ^ 2)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀))

section HolmWillemsInequality

variable (p : ℕ) [Fact p.Prime] {F : Type u} {G : Type v} {I : Type*}
  [Field F] [CharP F p] [Group G] [Finite G] [Algebra.IsSchurSplit F F[G]]
  {b : F[G]} {D : Subgroup G} (S : I → FGModuleCat.{max u v} F[G]) [∀ i, IsSimpleModule F[G] (S i)]
  [Fintype {i : I // BelongsToBlock b (S i)}]

/-- **Holm--Willems block degree inequality** for finite groups of $p$-length at most $1$. -/
theorem finrank_span_le_card_belongsToBlock_mul_of_isPLengthAtMostOne
    (hG : Group.IsPLengthAtMostOne p G) (hb : Ring.IsBlockIdempotent b) (hD : IsDefectGroup b D)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type (max u v)) ≃ₗ[F[G]] S j))
    (hSexhaustive : TauCeti.IsExhaustiveSimpleFamily S) :
    Module.finrank F (Ideal.span ({b} : Set F[G])) ≤
      Nat.card {i : I // BelongsToBlock b (S i)} * Nat.card D *
        ∑ i : {i : I // BelongsToBlock b (S i)}, Module.finrank F (S i.1) ^ 2 := by
  rw [finrank_span_singleton_eq_of_isPLengthAtMostOne p S hG hb hD hSnoniso hSexhaustive, mul_assoc]
  exact (one_mul _).symm.trans_le
    (Nat.mul_le_mul_right _ (natCard_belongsToBlock_pos hb S hSexhaustive))

/-- **Holm--Willems equality criterion**: equality holds iff $|\mathrm{IBr}(b)| = 1$. -/
theorem finrank_span_eq_card_belongsToBlock_mul_iff (hG : Group.IsPLengthAtMostOne p G)
    (hb : Ring.IsBlockIdempotent b) (hD : IsDefectGroup b D)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type (max u v)) ≃ₗ[F[G]] S j))
    (hSexhaustive : TauCeti.IsExhaustiveSimpleFamily S) :
    Module.finrank F (Ideal.span ({b} : Set F[G])) =
      Nat.card {i : I // BelongsToBlock b (S i)} * Nat.card D *
        ∑ i : {i : I // BelongsToBlock b (S i)}, Module.finrank F (S i.1) ^ 2 ↔
      Nat.card {i : I // BelongsToBlock b (S i)} = 1 := by
  have hM_pos := Nat.mul_pos (hD.natCard_pos p hb)
    (sum_finrank_sq_belongsToBlock_pos hb S hSexhaustive)
  rw [finrank_span_singleton_eq_of_isPLengthAtMostOne p S hG hb hD hSnoniso hSexhaustive,
    mul_assoc, eq_comm, mul_eq_right₀ hM_pos.ne']

/-- **Divided $\mathbb{R}$ form of the Holm--Willems inequality**. -/
theorem real_finrank_span_div_le_sum_sq_of_isPLengthAtMostOne (hG : Group.IsPLengthAtMostOne p G)
    (hb : Ring.IsBlockIdempotent b) (hD : IsDefectGroup b D)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type (max u v)) ≃ₗ[F[G]] S j))
    (hSexhaustive : TauCeti.IsExhaustiveSimpleFamily S) :
    (Module.finrank F (Ideal.span ({b} : Set F[G])) : ℝ) /
        (Nat.card {i : I // BelongsToBlock b (S i)} * Nat.card D : ℝ) ≤
      ∑ i : {i : I // BelongsToBlock b (S i)}, (Module.finrank F (S i.1) : ℝ) ^ 2 := by
  have hden_pos : (0 : ℝ) < (Nat.card {i : I // BelongsToBlock b (S i)} * Nat.card D : ℝ) := by
    exact_mod_cast natCard_belongsToBlock_mul_defectGroup_pos p hb hD S hSexhaustive
  rw [div_le_iff₀' hden_pos]
  exact_mod_cast finrank_span_le_card_belongsToBlock_mul_of_isPLengthAtMostOne p S hG hb hD
    hSnoniso hSexhaustive

/-- **Divided $\mathbb{R}$ Holm--Willems equality criterion**: iff $|\mathrm{IBr}(b)| = 1$. -/
theorem real_finrank_span_div_eq_sum_sq_iff (hG : Group.IsPLengthAtMostOne p G)
    (hb : Ring.IsBlockIdempotent b) (hD : IsDefectGroup b D)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type (max u v)) ≃ₗ[F[G]] S j))
    (hSexhaustive : TauCeti.IsExhaustiveSimpleFamily S) :
    (Module.finrank F (Ideal.span ({b} : Set F[G])) : ℝ) /
        (Nat.card {i : I // BelongsToBlock b (S i)} * Nat.card D : ℝ) =
      (∑ i : {i : I // BelongsToBlock b (S i)}, (Module.finrank F (S i.1) : ℝ) ^ 2) ↔
      Nat.card {i : I // BelongsToBlock b (S i)} = 1 := by
  have hden_ne : (Nat.card {i : I // BelongsToBlock b (S i)} * Nat.card D : ℝ) ≠ 0 := by
    exact_mod_cast (natCard_belongsToBlock_mul_defectGroup_pos p hb hD S hSexhaustive).ne'
  rw [div_eq_iff hden_ne, mul_comm]
  exact Iff.trans ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
    (finrank_span_eq_card_belongsToBlock_mul_iff p S hG hb hD hSnoniso hSexhaustive)

end HolmWillemsInequality

private theorem finrank_fgModuleCat_of_asModule_equiv {F G : Type u} [Field F] [Group G]
    {M : FGModuleCat.{u} F[G]} {V : Type u} [AddCommGroup V] [Module F V]
    {ρ : Representation F G V} (eG : (M : Type u) ≃ₗ[F[G]] ρ.asModule) :
    Module.finrank F M = Module.finrank F V :=
  ({ toFun := fun m ↦ ρ.asModuleEquiv (eG m), invFun := fun v ↦ eG.symm (ρ.asModuleEquiv.symm v)
     left_inv := fun _ ↦ by dsimp only; rw [LinearEquiv.symm_apply_apply, eG.symm_apply_apply]
     right_inv := fun _ ↦ by dsimp only; rw [eG.apply_symm_apply, LinearEquiv.apply_symm_apply]
     map_add' := fun _ _ ↦ by rw [map_add, map_add]
     map_smul' := fun c m ↦ by
       rw [RingHom.id_apply, show c • m = algebraMap F F[G] c • m from rfl, eG.map_smul,
         algebraMap_smul]; exact ρ.asModuleEquiv.map_smul c (eG m) } :
    (M : Type u) ≃ₗ[F] V).finrank_eq

/-- Trivial + standard two-element `Sym(3)` family (exhaustive simple in characteristic $2$). -/
@[expose]
noncomputable def permFinThreeCharTwoSimpleFamily (k : Type u) [Field k] :
    Bool → FGModuleCat.{u} k[Equiv.Perm (Fin 3)]
  | false => FGModuleCat.of k[Equiv.Perm (Fin 3)]
      (Representation.trivial k (Equiv.Perm (Fin 3)) k).asModule
  | true =>
      let _ : Module.Finite k[Equiv.Perm (Fin 3)]
          (TauCeti.standardRepresentation k (Fin 3)).asModule :=
        .of_restrictScalars_finite k k[Equiv.Perm (Fin 3)] _
      FGModuleCat.of k[Equiv.Perm (Fin 3)] (TauCeti.standardRepresentation k (Fin 3)).asModule

@[simp, grind =]
theorem permFinThreeCharTwoSimpleFamily_false (k : Type u) [Field k] :
    permFinThreeCharTwoSimpleFamily k false = FGModuleCat.of k[Equiv.Perm (Fin 3)]
      (Representation.trivial k (Equiv.Perm (Fin 3)) k).asModule := rfl

@[simp, grind =]
theorem permFinThreeCharTwoSimpleFamily_true (k : Type u) [Field k] :
    permFinThreeCharTwoSimpleFamily k true =
      (let _ : Module.Finite k[Equiv.Perm (Fin 3)]
          (TauCeti.standardRepresentation k (Fin 3)).asModule :=
        .of_restrictScalars_finite k k[Equiv.Perm (Fin 3)] _
      FGModuleCat.of k[Equiv.Perm (Fin 3)] (TauCeti.standardRepresentation k (Fin 3)).asModule) :=
  rfl

/-- Every member of `permFinThreeCharTwoSimpleFamily k` is simple when `CharP k 2`. -/
instance instIsSimpleModulePermFinThreeCharTwoSimpleFamily (k : Type u) [Field k] [CharP k 2]
    (i : Bool) : IsSimpleModule k[Equiv.Perm (Fin 3)] (permFinThreeCharTwoSimpleFamily k i) := by
  cases i
  · exact (Representation.irreducible_iff_isSimpleModule_asModule
      (Representation.trivial k (Equiv.Perm (Fin 3)) k)).mp inferInstance
  · exact (Representation.irreducible_iff_isSimpleModule_asModule
      (TauCeti.standardRepresentation k (Fin 3))).mp
        (TauCeti.isIrreducible_standardRepresentation_fin_three
        (CharP.cast_ne_zero_of_ne_of_prime k (by decide : Nat.Prime 3) (by decide : 2 ≠ 3)))

/-- Trivial + sign two-element `Sym(3)` family (exhaustive simple in characteristic $3$). -/
@[expose]
noncomputable def permFinThreeCharThreeSimpleFamily (k : Type u) [Field k] :
    Bool → FGModuleCat.{u} k[Equiv.Perm (Fin 3)]
  | false => FGModuleCat.of k[Equiv.Perm (Fin 3)]
      (Representation.trivial k (Equiv.Perm (Fin 3)) k).asModule
  | true => FGModuleCat.of k[Equiv.Perm (Fin 3)]
      (Representation.ofLinearCharacter (TauCeti.signLinearCharacter k (Fin 3))).asModule

@[simp, grind =]
theorem permFinThreeCharThreeSimpleFamily_false (k : Type u) [Field k] :
    permFinThreeCharThreeSimpleFamily k false = FGModuleCat.of k[Equiv.Perm (Fin 3)]
      (Representation.trivial k (Equiv.Perm (Fin 3)) k).asModule := (rfl)

@[simp, grind =]
theorem permFinThreeCharThreeSimpleFamily_true (k : Type u) [Field k] :
    permFinThreeCharThreeSimpleFamily k true = FGModuleCat.of k[Equiv.Perm (Fin 3)]
      (Representation.ofLinearCharacter (TauCeti.signLinearCharacter k (Fin 3))).asModule := (rfl)

/-- Every member of `permFinThreeCharThreeSimpleFamily k` is simple over any field `k`. -/
instance instIsSimpleModulePermFinThreeCharThreeSimpleFamily (k : Type u) [Field k] (i : Bool) :
    IsSimpleModule k[Equiv.Perm (Fin 3)] (permFinThreeCharThreeSimpleFamily k i) := by
  cases i
  · exact (Representation.irreducible_iff_isSimpleModule_asModule
      (Representation.trivial k (Equiv.Perm (Fin 3)) k)).mp inferInstance
  · exact (Representation.irreducible_iff_isSimpleModule_asModule
      (Representation.ofLinearCharacter (TauCeti.signLinearCharacter k (Fin 3)))).mp inferInstance

private theorem permFinThreeCharTwo_pairwise_and_exhaustive (k : Type u) [Field k] [CharP k 2] :
    (Pairwise fun i j ↦ IsEmpty ((permFinThreeCharTwoSimpleFamily k i : Type u)
      ≃ₗ[k[Equiv.Perm (Fin 3)]] permFinThreeCharTwoSimpleFamily k j)) ∧
      TauCeti.IsExhaustiveSimpleFamily (permFinThreeCharTwoSimpleFamily k) := by
  let _ : Module.Finite k k[Equiv.Perm (Fin 3)] := .of_basis (basis (Equiv.Perm (Fin 3)) k)
  have : IsArtinianRing k[Equiv.Perm (Fin 3)] := .of_finite k k[Equiv.Perm (Fin 3)]
  have hnot : IsEmpty ((Representation.trivial k (Equiv.Perm (Fin 3)) k).asModule
      ≃ₗ[k[Equiv.Perm (Fin 3)]] (TauCeti.standardRepresentation k (Fin 3)).asModule) := ⟨fun e ↦ by
    have h := (TauCeti.Representation.equivOfAsModuleLinearEquiv e).toLinearEquiv.finrank_eq
    rw [Module.finrank_self, TauCeti.finrank_augmentationSubrepresentation, Fintype.card_fin] at h
    norm_num at h⟩
  refine ⟨fun i j hij ↦ ?_, TauCeti.isExhaustiveSimpleFamily_of_forall_isIrreducible
    (permFinThreeCharTwoSimpleFamily k) fun {V} _ _ ρ hρ ↦ ?_⟩
  · cases i <;> cases j
    exacts [(hij rfl).elim, hnot, ⟨fun e ↦ hnot.false e.symm⟩, (hij rfl).elim]
  · rcases hρ.nonempty_equiv_trivial_or_standard_perm_fin_three with h | h
    · obtain ⟨e⟩ := h; have he := TauCeti.Representation.asModuleLinearEquivOfEquiv e
      exact ⟨false, ⟨he⟩⟩
    · obtain ⟨e⟩ := h; have he := TauCeti.Representation.asModuleLinearEquivOfEquiv e
      exact ⟨true, ⟨he⟩⟩

private theorem permFinThreeCharThree_pairwise_and_exhaustive (k : Type u) [Field k] [CharP k 3] :
    (Pairwise fun i j ↦ IsEmpty ((permFinThreeCharThreeSimpleFamily k i : Type u)
      ≃ₗ[k[Equiv.Perm (Fin 3)]] permFinThreeCharThreeSimpleFamily k j)) ∧
      TauCeti.IsExhaustiveSimpleFamily (permFinThreeCharThreeSimpleFamily k) := by
  let _ : Module.Finite k k[Equiv.Perm (Fin 3)] := .of_basis (basis (Equiv.Perm (Fin 3)) k)
  have : IsArtinianRing k[Equiv.Perm (Fin 3)] := .of_finite k k[Equiv.Perm (Fin 3)]
  have hnot : IsEmpty ((Representation.trivial k (Equiv.Perm (Fin 3)) k).asModule
      ≃ₗ[k[Equiv.Perm (Fin 3)]]
        (Representation.ofLinearCharacter (TauCeti.signLinearCharacter k (Fin 3))).asModule) :=
    ⟨fun e ↦ by
      rw [← Representation.ofLinearCharacter_one] at e
      have hswap := congrFun (Representation.char_iso
        (TauCeti.Representation.equivOfAsModuleLinearEquiv e)) (Equiv.swap (0 : Fin 3) 1)
      have hne : (1 : k) ≠ -1 := fun h1 ↦ by
        have hdvd := (CharP.cast_eq_zero_iff k 3 2).mp (by linear_combination h1 : (2 : k) = 0)
        norm_num at hdvd
      exact hne (by simpa only [Representation.char_ofLinearCharacter, MonoidHom.one_apply,
        Units.val_one, TauCeti.signLinearCharacter_swap (show (0 : Fin 3) ≠ 1 by decide),
        Units.val_neg] using hswap)⟩
  refine ⟨fun i j hij ↦ ?_, TauCeti.isExhaustiveSimpleFamily_of_forall_isIrreducible
    (permFinThreeCharThreeSimpleFamily k) fun {V} _ _ ρ hρ ↦ ?_⟩
  · cases i <;> cases j
    exacts [(hij rfl).elim, hnot, ⟨fun e ↦ hnot.false e.symm⟩, (hij rfl).elim]
  · rcases hρ.nonempty_equiv_trivial_or_sign_perm_fin_three with h | h
    · obtain ⟨e⟩ := h; have he := TauCeti.Representation.asModuleLinearEquivOfEquiv e
      exact ⟨false, ⟨he⟩⟩
    · obtain ⟨e⟩ := h; have he := TauCeti.Representation.asModuleLinearEquivOfEquiv e
      exact ⟨true, ⟨he⟩⟩

private theorem belongsToBlock_sign_of_mem_center_char_three {F : Type*} [Field F] [CharP F 3]
    {z : F[Equiv.Perm (Fin 3)]} (hz : z ∈ Subalgebra.center F F[Equiv.Perm (Fin 3)])
    (haug : MonoidAlgebra.augmentation F (Equiv.Perm (Fin 3)) z = 1) :
    BelongsToBlock z
      (Representation.ofLinearCharacter (TauCeti.signLinearCharacter F (Fin 3))).asModule := by
  let G := Equiv.Perm (Fin 3); let χ := TauCeti.signLinearCharacter F (Fin 3)
  let ρ := Representation.ofLinearCharacter χ; let r : G := finRotate 3
  have hz_fix : z ∈ MulAction.fixedPointsSubmodule F F[G] (⊤ : Subgroup G) :=
    (fixedPointsSubmodule_top_eq_center (k := F) (G := G)).symm ▸
      (hz : z ∈ (Subalgebra.center F F[G]).toSubmodule)
  have hconj (g x : G) : z.coeff (g⁻¹ * x * g) = z.coeff x := by
    simpa only [coeff_conj_smul] using congrArg (fun w : F[G] ↦ w.coeff x) (hz_fix ⟨g, trivial⟩)
  let s₀ : G := Equiv.swap 0 1; let s₁ : G := Equiv.swap 1 2; let s₂ : G := Equiv.swap 0 2
  have hs₁ : z.coeff s₁ = z.coeff s₀ := (show s₁ = r * s₀ * r⁻¹ by decide) ▸ hconj r⁻¹ s₀
  have hs₂ : z.coeff s₂ = z.coeff s₀ := (show s₂ = r⁻¹ * s₀ * r by decide) ▸ hconj r s₀
  have hρ_single (g : G) (c : F) : ρ.asAlgebraHom (single g c) (1 : F) = c * (χ g : F) := by
    rw [Representation.asAlgebraHom_single, LinearMap.smul_apply,
      Representation.ofLinearCharacter_apply, mul_one, smul_eq_mul]
  have hz_sum : z = ∑ g : G, single g (z.coeff g) := by ext x; simp [coeff_sum, coeff_single]
  have hdiff : MonoidAlgebra.augmentation F G z - ρ.asAlgebraHom z (1 : F) =
      ∑ g : G, z.coeff g * (1 - (χ g : F)) := by
    conv_lhs => rw [hz_sum]
    rw [map_sum, map_sum, LinearMap.sum_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [MonoidAlgebra.augmentation_single F, hρ_single, mul_sub, mul_one]
  have hchis (i j : Fin 3) (hij : i ≠ j) : (χ (Equiv.swap i j) : F) = -1 := by
    change ((TauCeti.signLinearCharacter F (Fin 3)) (Equiv.swap i j) : F) = -1
    rw [TauCeti.signLinearCharacter_swap hij, Units.val_neg, Units.val_one]
  have hchir : (χ r : F) = 1 := by
    rw [show r = s₀ * s₁ by decide, map_mul, Units.val_mul, hchis 0 1 (by decide),
      hchis 1 2 (by decide)]; ring
  have hchir2 : (χ (r ^ 2) : F) = 1 := by rw [sq, map_mul, Units.val_mul, hchir, mul_one]
  have hsum0 : ∑ g : G, z.coeff g * (1 - (χ g : F)) = 0 := by
    rw [show (Finset.univ : Finset G) = {1, r, r ^ 2, s₀, s₁, s₂} by decide]
    repeat rw [Finset.sum_insert (by decide)]
    have hchi1 : (χ 1 : F) = 1 := by simp
    rw [Finset.sum_singleton, hchi1, hchir, hchir2, hchis 0 1 (by decide),
      hchis 1 2 (by decide), hchis 0 2 (by decide), hs₁, hs₂]
    linear_combination 2 * z.coeff s₀ * (CharP.cast_eq_zero F 3)
  have hρ1 : ρ.asAlgebraHom z (1 : F) = 1 := by
    have h0 := hdiff.trans hsum0; rw [haug] at h0; linear_combination -h0
  rw [belongsToBlock_asModule_iff]; refine LinearMap.ext fun c ↦ ?_
  conv_lhs => rw [show c = c • (1 : F) from (mul_one c).symm]
  rw [one_apply_eq_self, LinearMap.map_smul, hρ1, smul_eq_mul, mul_one]

/-- **`[Nontrivial]` separation witness on $\mathrm{Sym}(3)$ across $p = 2$ and $p = 3$**. -/
theorem holm_willems_perm_fin_three_char_two_and_three :
    let G := Equiv.Perm (Fin 3); let N : Subgroup G := alternatingGroup (Fin 3)
    let F₂ := AlgebraicClosure (ZMod 2); let F₃ := AlgebraicClosure (ZMod 3)
    have : CharP F₂ 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F₂).injective 2
    have : CharP F₃ 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) F₃).injective 3
    let b₂ := principalBlockIdempotent F₂ G; let b₃ := principalBlockIdempotent F₃ G
    let S₂ := permFinThreeCharTwoSimpleFamily F₂; let S₃ := permFinThreeCharThreeSimpleFamily F₃
    let _ : DecidablePred (fun i : Bool ↦ BelongsToBlock b₂ (S₂ i)) := Classical.decPred _
    let _ : DecidablePred (fun i : Bool ↦ BelongsToBlock b₃ (S₃ i)) := Classical.decPred _
    Nontrivial G ∧
      (Group.IsPLengthAtMostOne 2 G ∧ ∀ P₂ : Sylow 2 G,
        IsDefectGroup b₂ P₂.toSubgroup ∧ Nat.card {i : Bool // BelongsToBlock b₂ (S₂ i)} = 1 ∧
        Module.finrank F₂ (Ideal.span ({b₂} : Set F₂[G])) = 2 ∧
        Module.finrank F₂ (Ideal.span ({b₂} : Set F₂[G])) =
          Nat.card {i : Bool // BelongsToBlock b₂ (S₂ i)} * Nat.card P₂.toSubgroup *
            ∑ i : {i : Bool // BelongsToBlock b₂ (S₂ i)}, Module.finrank F₂ (S₂ i.1) ^ 2) ∧
      (Group.IsPLengthAtMostOne 3 G ∧ IsDefectGroup b₃ N ∧ Nat.card N = 3 ∧ b₃ = 1 ∧
        Nat.card {i : Bool // BelongsToBlock b₃ (S₃ i)} = 2 ∧
        Module.finrank F₃ (Ideal.span ({b₃} : Set F₃[G])) = 6 ∧
        Nat.card {i : Bool // BelongsToBlock b₃ (S₃ i)} * Nat.card N *
          (∑ i : {i : Bool // BelongsToBlock b₃ (S₃ i)}, Module.finrank F₃ (S₃ i.1) ^ 2) = 12 ∧
        Module.finrank F₃ (Ideal.span ({b₃} : Set F₃[G])) <
          Nat.card {i : Bool // BelongsToBlock b₃ (S₃ i)} * Nat.card N *
            ∑ i : {i : Bool // BelongsToBlock b₃ (S₃ i)}, Module.finrank F₃ (S₃ i.1) ^ 2) := by
  intro G N F₂ F₃ _ _ b₂ b₃ S₂ S₃ instD₂ instD₃
  let _ := instD₂; let _ := instD₃
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨hntG_raw, hnil2_raw, hb₂_raw, hSylow2_raw, hdim_b₂_raw, -⟩ :=
    principal_and_defect_zero_blocks_perm_fin_three
  have hntG : Nontrivial G := hntG_raw; have hb₂ : Ring.IsBlockIdempotent b₂ := hb₂_raw
  have hdim_b₂ : Module.finrank F₂ (Ideal.span ({b₂} : Set F₂[G])) = 2 := hdim_b₂_raw
  have hplen2 := hnil2_raw.isPLengthAtMostOne
  obtain ⟨hS₂_noniso, hS₂_exh⟩ := permFinThreeCharTwo_pairwise_and_exhaustive F₂
  obtain ⟨hS₃_noniso, hS₃_exh⟩ := permFinThreeCharThree_pairwise_and_exhaustive F₃
  have hfalse₂ : BelongsToBlock b₂ (S₂ false) := belongsToBlock_principalBlockIdempotent_trivial _ _
  have hdim_std : Module.finrank F₂ (S₂ true) = 2 :=
    (finrank_fgModuleCat_of_asModule_equiv
      (ρ := TauCeti.standardRepresentation F₂ (Fin 3)) (.refl _ _)).trans
      (by rw [TauCeti.finrank_augmentationSubrepresentation, Fintype.card_fin])
  have hpart2 (P₂ : Sylow 2 G) :
      IsDefectGroup b₂ P₂.toSubgroup ∧ Nat.card {i : Bool // BelongsToBlock b₂ (S₂ i)} = 1 ∧
      Module.finrank F₂ (Ideal.span ({b₂} : Set F₂[G])) = 2 ∧
      Module.finrank F₂ (Ideal.span ({b₂} : Set F₂[G])) =
        Nat.card {i : Bool // BelongsToBlock b₂ (S₂ i)} * Nat.card P₂.toSubgroup *
          ∑ i : {i : Bool // BelongsToBlock b₂ (S₂ i)}, Module.finrank F₂ (S₂ i.1) ^ 2 := by
    obtain ⟨hDP₂, hcardD₂⟩ : IsDefectGroup b₂ P₂.toSubgroup ∧ Nat.card P₂.toSubgroup = 2 :=
      hSylow2_raw P₂
    have hnot_true₂ : ¬ BelongsToBlock b₂ (S₂ true) := fun htrue₂ ↦ by
      have hform := finrank_span_singleton_eq_of_isPLengthAtMostOne 2 S₂ hplen2 hb₂ hDP₂
        hS₂_noniso hS₂_exh
      let jTrue : {i : Bool // BelongsToBlock b₂ (S₂ i)} := ⟨true, htrue₂⟩
      have hge : 4 ≤ ∑ i : {i : Bool // BelongsToBlock b₂ (S₂ i)}, Module.finrank F₂ (S₂ i.1) ^ 2 :=
        (show 4 = Module.finrank F₂ (S₂ jTrue.1) ^ 2 by
          change 4 = Module.finrank F₂ (S₂ true) ^ 2; rw [hdim_std]; norm_num).trans_le
          (Finset.single_le_sum (f := fun i : {i : Bool // BelongsToBlock b₂ (S₂ i)} ↦
            Module.finrank F₂ (S₂ i.1) ^ 2) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ jTrue))
      rw [hdim_b₂, hcardD₂] at hform; omega
    have hcard_J₂ : Nat.card {i : Bool // BelongsToBlock b₂ (S₂ i)} = 1 := by
      have : Unique {i : Bool // BelongsToBlock b₂ (S₂ i)} :=
        { default := ⟨false, hfalse₂⟩
          uniq := fun ⟨i, hi⟩ ↦ Bool.rec (motive := fun b ↦ ∀ hb, (⟨b, hb⟩ :
            {j : Bool // BelongsToBlock b₂ (S₂ j)}) = ⟨false, hfalse₂⟩)
            (fun _ ↦ rfl) (fun hb ↦ (hnot_true₂ hb).elim) i hi }
      exact Nat.card_unique
    exact ⟨hDP₂, hcard_J₂, hdim_b₂,
      (finrank_span_eq_card_belongsToBlock_mul_iff 2 S₂ hplen2 hb₂ hDP₂ hS₂_noniso hS₂_exh).mpr
        hcard_J₂⟩
  have hcardG : Nat.card G = 6 := by rw [Nat.card_perm, Nat.card_fin]; decide
  have hidxN : N.index = 2 := alternatingGroup.index_eq_two
  have hcardN : Nat.card N = 3 := by
    have hm : Nat.card N * N.index = Nat.card G := N.card_mul_index; rw [hidxN, hcardG] at hm; omega
  have hNP3 : IsPGroup 3 N := IsPGroup.iff_card.mpr ⟨1, by omega⟩
  have hN_le_U2 : N ≤ Subgroup.upperPSeries 3 G 2 := Subgroup.le_upperPSeries_two_iff_of_normal.mpr
    (hNP3.map (QuotientGroup.mk' (Subgroup.piCore ({3}ᶜ : Set ℕ) G)))
  have hplen3 : Group.IsPLengthAtMostOne 3 G :=
    Group.isPiGroup_quotient_upperPSeries_two_iff_isPLengthAtMostOne.mp
      (isPiGroup_iff_prime_dvd_card.mpr fun q _ hqdvd hq3 ↦ by
        rw [Set.mem_singleton_iff] at hq3; subst hq3; rw [← Subgroup.index_eq_card] at hqdvd
        have hdvd2 : 3 ∣ 2 := hidxN ▸ dvd_trans hqdvd (Subgroup.index_dvd_of_le hN_le_U2); omega)
  have hb₃ : Ring.IsBlockIdempotent b₃ := isBlockIdempotent_principalBlockIdempotent F₃ G
  have he₃ := (isBlockIdempotent_iff_eq_one_of_isPGroup (F := F₃) 3 hNP3).mpr rfl
  have hDe₃ := (isDefectGroup_one_iff_eq_top_of_isPGroup (F := F₃) 3 hNP3 ⊤).mpr rfl
  have hDb₃ : IsDefectGroup b₃ N := by
    have hD := isDefectGroup_map_subtype_of_not_dvd_index 3 N (by rw [hidxN]; decide) hb₃ he₃
      (by rw [mapDomain_one, conjOrbitSum_one, mul_one]) hDe₃
    rwa [Subgroup.map_top, Subgroup.range_subtype] at hD
  have hall_blk₃ (i : Bool) : BelongsToBlock b₃ (S₃ i) := by
    cases i; exacts [belongsToBlock_principalBlockIdempotent_trivial F₃ G,
      belongsToBlock_sign_of_mem_center_char_three hb₃.mem_center_subalgebra
        (augmentation_principalBlockIdempotent F₃ G)]
  have hcard_J₃ : Nat.card {i : Bool // BelongsToBlock b₃ (S₃ i)} = 2 := by
    rw [Nat.card_congr ⟨Subtype.val, fun i ↦ ⟨i, hall_blk₃ i⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩,
      Nat.card_eq_fintype_card]; rfl
  have hdim_S₃ (i : Bool) : Module.finrank F₃ (S₃ i) = 1 := by
    cases i
    · exact (finrank_fgModuleCat_of_asModule_equiv (ρ := .trivial F₃ G F₃) (.refl _ _)).trans
        (Module.finrank_self F₃)
    · exact (finrank_fgModuleCat_of_asModule_equiv
        (ρ := .ofLinearCharacter (TauCeti.signLinearCharacter F₃ (Fin 3))) (.refl _ _)).trans
        (Module.finrank_self F₃)
  have hsum_sq₃ :
      ∑ i : {i : Bool // BelongsToBlock b₃ (S₃ i)}, Module.finrank F₃ (S₃ i.1) ^ 2 = 2 := by
    simp_rw [hdim_S₃, one_pow, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      hcard_J₃]; rfl
  have hdim_b₃ : Module.finrank F₃ (Ideal.span ({b₃} : Set F₃[G])) = 6 := by
    rw [finrank_span_singleton_eq_of_isPLengthAtMostOne 3 S₃ hplen3 hb₃ hDb₃ hS₃_noniso hS₃_exh,
      hcardN, hsum_sq₃]
  have hb₃_eq_one : b₃ = 1 := by
    let _ : Module.Finite F₃ F₃[G] := .of_basis (basis G F₃)
    have hdimFG : Module.finrank F₃ F₃[G] = 6 :=
      (Module.finrank_eq_card_basis (basis G F₃)).trans (Nat.card_eq_fintype_card.symm.trans hcardG)
    have htop : (Ideal.span ({b₃} : Set F₃[G])).restrictScalars F₃ = ⊤ :=
      Submodule.eq_top_of_finrank_eq (hdim_b₃.trans hdimFG.symm)
    have h1b := (TauCeti.mem_span_singleton_iff_mul_eq_self hb₃.isIdempotentElem).mp
      (Submodule.restrictScalars_mem F₃ _ _ |>.mp (htop ▸ Submodule.mem_top) :
        (1 : F₃[G]) ∈ Ideal.span ({b₃} : Set F₃[G]))
    rwa [one_mul] at h1b
  have hrhs₃ : Nat.card {i : Bool // BelongsToBlock b₃ (S₃ i)} * Nat.card N *
      (∑ i : {i : Bool // BelongsToBlock b₃ (S₃ i)}, Module.finrank F₃ (S₃ i.1) ^ 2) = 12 := by
    rw [hcard_J₃, hcardN, hsum_sq₃]
  exact ⟨hntG, ⟨hplen2, hpart2⟩, ⟨hplen3, hDb₃, hcardN, hb₃_eq_one, hcard_J₃, hdim_b₃, hrhs₃,
    by omega⟩⟩

end MonoidAlgebra

end
