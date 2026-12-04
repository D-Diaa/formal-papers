module

public import PaperLib.RepresentationTheory.GaloisLattice.PontryaginDuality
public import Mathlib.RepresentationTheory.FiniteIndex
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Sylow
public import TauCeti.RepresentationTheory.Induction.Mackey.Decomposition
public import TauCeti.RepresentationTheory.Pi.Basic
public import TauCeti.RepresentationTheory.Rep.DirectSum.Basic

import PaperLib.RepresentationTheory.GaloisLattice.Permutation
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
import TauCeti.RepresentationTheory.Homological.GroupCohomology.LowDegree
import TauCeti.RepresentationTheory.Homological.TateCohomology.Permutation.Basic
import TauCeti.RepresentationTheory.Homological.TateCohomology.Pi
import TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.AllDegrees
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic

/-!
# Contragredient Induction Duality, Mackey Stability, Sylow Descent, and Endo–Miyata Covers

For finite groups `G`, this module establishes the structural descent and resolution-building
pillars underlying flasque and coflasque integral `G`-lattices:

1. **Contragredient duality of subgroup induction** (`Rep.indDualIsoCoindDual` and
   `Rep.indDualIsoIndDual`): `(Rep.ind H.subtype N).dual ≅ Rep.coind H.subtype N.dual`, and
   `≅ Rep.ind H.subtype N.dual` when `[H.FiniteIndex]`.
2. **Mackey stability of subgroup-universal cohomological vanishing**:
   - In positive group-cohomology degrees (`m + 1`, in particular degree `1`), vanishing of
     `H^{m+1}(L, N)` for all `L ≤ H` implies vanishing of `H^{m+1}(K, Ind_H^G N)` and
     `H^{m+1}(K, Coind_H^G N)` for all `K ≤ G` via `Rep.mackeyDecomposition` and Shapiro's lemma.
   - Dually, via contragredient Pontryagin duality and `Rep.indDualIsoCoindDual`, for any
     finitely generated `ℤ`-projective `H`-representation `N : Rep ℤ H`, vanishing of
     `Ĥ⁻¹(L, N)` for all `L ≤ H` implies vanishing of `Ĥ⁻¹(K, Ind_H^G N)` and
     `Ĥ⁻¹(K, Coind_H^G N)` for all `K ≤ G`.
3. **Sylow subgroup-family detection**: subgroup-universal vanishing of `H^{m+1}(H, M)` (for all
   `H ≤ G`) or of `Ĥⁿ(H, M)` in any integer Tate degree `n : ℤ` holds if and only if for every
   prime `p ∣ Nat.card G` there exists a Sylow `p`-subgroup `S : Sylow p G` on whose subgroups `Q`
   the restricted cohomology vanishes.
4. **Equivariant splitting over permutation modules and Endo–Miyata's universal coflasque cover**:
   - Any short exact sequence `0 → C → E → R[X] → 0` in `Rep R G` with `H¹(H, C) = 0` for all
     `H ≤ G` admits a `G`-equivariant section `s : R[X] ⟶ E` (`s ≫ π = 𝟙 _`).
   - Every finitely generated integral representation `M : Rep ℤ G` admits a surjective
     permutation cover `0 → C → ℤ[X] → M → 0` with `X` finite and `C` finite free over `ℤ`
     satisfying `H¹(K, C) = 0` for every subgroup `K ≤ G`.

## Main declarations

* `Rep.indDualIsoCoindDual`, `Rep.indDualIsoIndDual`, `Rep.directSumIsoPi`: contragredient dual of
  subgroup induction and finite direct-sum/product comparison in `Rep`.
* `TauCeti.groupCohomology.isZero_res_ind_of_forall_isZero_res`,
  `TauCeti.groupCohomology.isZero_res_coind_of_forall_isZero_res`: Mackey stability of
  subgroup-universal `groupCohomology` vanishing under `Rep.ind` and `Rep.coind`.
* `TauCeti.TateCohomology.isZero_negOne_res_coind_of_forall_isZero_res`,
  `TauCeti.TateCohomology.isZero_negOne_res_ind_of_forall_isZero_res`: contragredient Mackey
  stability of subgroup-universal `Ĥ⁻¹` vanishing under `Rep.coind` and `Rep.ind`.
* `TauCeti.groupCohomology.forall_isZero_res_iff_sylow`,
  `TauCeti.TateCohomology.isZero_of_isZero_sylow`,
  `TauCeti.TateCohomology.forall_isZero_res_iff_sylow`: Sylow detection of subgroup-universal
  cohomological vanishing in positive group cohomology and in all integer Tate degrees.
* `TauCeti.groupCohomology.isZero_groupCohomology_one_ofMulAction`,
  `TauCeti.groupCohomology.exists_section_of_shortExact_ofMulAction`,
  `TauCeti.groupCohomology.exists_coflasque_cover`,
  `TauCeti.groupCohomology.exists_nontrivial_sylowDescent_and_coflasque_cover_zmod2`: vanishing of
  `H¹(G, ℤ[X])`, equivariant splitting of extensions by permutation lattices, Endo–Miyata's
  universal coflasque cover, and an explicit example on `Multiplicative (ZMod 2)` comparing the
  trivial and sign lattices.
-/

public section

open CategoryTheory Limits Representation
open scoped MonoidAlgebra TensorProduct Pointwise

namespace Rep

section IndDual

universe u v w

variable {R : Type u} [CommRing R] {G : Type v} [Group G] (H : Subgroup G) (N : Rep.{w} R H)

private noncomputable def indDualToCoindDual :
    Module.Dual R (IndV H.subtype N.ρ) →ₗ[R] coindV H.subtype N.ρ.dual where
  toFun φ := ⟨fun g ↦ φ ∘ₗ IndV.mk H.subtype N.ρ g, fun h g ↦ by
    ext n
    change φ (IndV.mk H.subtype N.ρ (H.subtype h * g) n) =
      φ (IndV.mk H.subtype N.ρ g (N.ρ h⁻¹ n))
    exact congrArg φ (TauCeti.indV_mk_apply_inv H.subtype N.ρ h g n).symm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def coindDualToIndDual :
    coindV H.subtype N.ρ.dual →ₗ[R] Module.Dual R (IndV H.subtype N.ρ) where
  toFun F := Coinvariants.lift _
    (TensorProduct.lift <|
      (Finsupp.lift (Module.Dual R N) R G F.1) ∘ₗ (MonoidAlgebra.coeffLinearEquiv R).toLinearMap)
    fun h ↦ by
      ext g n
      simp only [LinearMap.coe_comp, Function.comp_apply, MonoidAlgebra.lsingle_apply,
        tprod_apply, MonoidHom.coe_comp]
      have hF := LinearMap.congr_fun (F.2 h g) (N.ρ h n)
      simpa [dual_apply, Module.Dual.transpose_apply, ← mul_apply_eq_comp, ← map_mul] using hF
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Contragredient duality exchanges subgroup induction with coinduction: for any subgroup
`H ≤ G` and representation `N : Rep R H`, `(Rep.ind H.subtype N).dual ≅ Rep.coind H.subtype N.dual`
by sending `φ : Ind_H^G N →ₗ[R] R` to `g ↦ (n ↦ φ (IndV.mk H.subtype N.ρ g n))`. -/
noncomputable def indDualIsoCoindDual :
    (Rep.ind H.subtype N).dual ≅ Rep.coind H.subtype N.dual :=
  Rep.mkIso <| Representation.Equiv.mk
    (LinearEquiv.ofLinearMap (indDualToCoindDual H N) (coindDualToIndDual H N)
      (by ext F g n; simp [indDualToCoindDual, coindDualToIndDual])
      (by ext φ g n; simp [indDualToCoindDual, coindDualToIndDual]))
    fun x ↦ by
      ext φ g n
      change (indDualToCoindDual H N (((N.ρ.ind H.subtype).dual x) φ)).1 g n =
        (indDualToCoindDual H N φ).1 (g * x) n
      simp [indDualToCoindDual, dual_apply, Module.Dual.transpose_apply]

/-- Evaluation of `indDualIsoCoindDual` on a linear functional `φ` and group element `g`. -/
@[simp, grind =]
theorem coe_indDualIsoCoindDual_hom_apply (φ : (Rep.ind H.subtype N).dual) (g : G) :
    ((indDualIsoCoindDual H N).hom.hom φ).1 g = φ ∘ₗ IndV.mk H.subtype N.ρ g := by
  rfl

/-- Inverse evaluation of `Rep.indDualIsoCoindDual` on an induced generator `IndV.mk`. -/
@[simp↓, grind =]
theorem indDualIsoCoindDual_inv_apply_mk (F : Rep.coind H.subtype N.dual) (g : G) (n : N) :
    (indDualIsoCoindDual H N).inv.hom F (IndV.mk H.subtype N.ρ g n) = F.1 g n := by
  simp [indDualIsoCoindDual, coindDualToIndDual]

/-- When `H ≤ G` has finite index, contragredient duality commutes with subgroup induction:
`(Rep.ind H.subtype N).dual ≅ Rep.ind H.subtype N.dual`. -/
noncomputable def indDualIsoIndDual [H.FiniteIndex] :
    (Rep.ind H.subtype N).dual ≅ Rep.ind H.subtype N.dual := by
  classical
  exact indDualIsoCoindDual H N ≪≫ (Rep.indCoindIso.{w, u, v} N.dual).symm

/-- Unfolded definition of `indDualIsoIndDual` as `indDualIsoCoindDual` composed with
`(Rep.indCoindIso N.dual).symm`. -/
theorem indDualIsoIndDual_def [H.FiniteIndex] :
    indDualIsoIndDual H N =
      by classical exact indDualIsoCoindDual H N ≪≫ (Rep.indCoindIso.{w, u, v} N.dual).symm := by
  rfl

end IndDual

section DirectSumIsoPi

universe u

variable {R G ι : Type u} [CommRing R] [Group G] [Finite ι] (M : ι → Rep.{u} R G)

/-- A finite direct sum of representations `Rep.of (directSum ...)` is canonically isomorphic in
`Rep R G` to the product representation `Rep.pi M`. -/
noncomputable def directSumIsoPi :
    Rep.of (Representation.directSum fun i ↦ (M i).ρ) ≅ Rep.pi M := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  exact Rep.mkIso <| Representation.Equiv.mk
    (DirectSum.linearEquivFunOnFintype R ι fun i ↦ (M i : Type u))
    fun g ↦ by
      apply LinearMap.ext
      intro x
      funext i
      simp [DirectSum.linearEquivFunOnFintype_apply, Representation.directSum_apply]

/-- Unfolded component evaluation of `directSumIsoPi`. -/
@[simp, grind =]
theorem directSumIsoPi_hom_apply (x : DirectSum ι fun i ↦ (M i : Type u)) (i : ι) :
    (directSumIsoPi M).hom.hom x i = x i := by
  classical
  simp [directSumIsoPi]

/-- Inverse component evaluation of `Rep.directSumIsoPi`. -/
@[simp, grind =]
theorem directSumIsoPi_inv_apply (f : Rep.pi M) (i : ι) :
    (directSumIsoPi M).inv.hom f i = f i := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have h := congrFun
    ((DirectSum.linearEquivFunOnFintype R ι fun j ↦ (M j : Type u)).apply_symm_apply f) i
  rwa [DirectSum.linearEquivFunOnFintype_apply] at h

end DirectSumIsoPi

end Rep

namespace TauCeti.groupCohomology

private noncomputable def conjSubgroupMulEquiv {G : Type*} [Group G] {p : ℕ} {H : Subgroup G}
    (P : Sylow p H) (S' : Sylow p G)
    (hle : (P : Subgroup H).map H.subtype ≤ (S' : Subgroup G)) (g : G) :
    P ≃* ((MulAut.conj g • ((P : Subgroup H).map H.subtype)).subgroupOf
      (g • S' : Sylow p G)) := by
  let P' : Subgroup G := (P : Subgroup H).map H.subtype
  let Q : Subgroup (g • S' : Sylow p G) :=
    (MulAut.conj g • P').subgroupOf (g • S' : Sylow p G)
  have hconj_le : MulAut.conj g • P' ≤ ((g • S' : Sylow p G) : Subgroup G) := by
    change MulAut.conj g • P' ≤ MulAut.conj g • (S' : Subgroup G)
    exact Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hle
  have hmemP' (x : P) : g * ((x : H) : G) * g⁻¹ ∈ MulAut.conj g • P' := by
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply]
    have hxP' : ((x : H) : G) ∈ P' := Subgroup.mem_map_of_mem H.subtype x.2
    convert hxP' using 1
    group
  let φ : P →* Q :=
    { toFun x := ⟨⟨g * ((x : H) : G) * g⁻¹, hconj_le (hmemP' x)⟩,
        Subgroup.mem_subgroupOf.mpr (hmemP' x)⟩
      map_one' := by ext; change g * (1 : G) * g⁻¹ = 1; group
      map_mul' a b := by
        ext
        change g * (((a : H) : G) * ((b : H) : G)) * g⁻¹ =
          (g * ((a : H) : G) * g⁻¹) * (g * ((b : H) : G) * g⁻¹)
        group }
  refine MulEquiv.ofBijective φ ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
  · have hval : g * ((a : H) : G) * g⁻¹ = g * ((b : H) : G) * g⁻¹ :=
      congrArg (fun z : Q ↦ ((z : (g • S' : Sylow p G)) : G)) hab
    have hmul : ((a : H) : G) = ((b : H) : G) := by
      calc ((a : H) : G) = g⁻¹ * (g * ((a : H) : G) * g⁻¹) * g := by group
        _ = g⁻¹ * (g * ((b : H) : G) * g⁻¹) * g := by rw [hval]
        _ = ((b : H) : G) := by group
    exact Subtype.ext (Subtype.ext hmul)
  · have hy : ((y : (g • S' : Sylow p G)) : G) ∈ MulAut.conj g • P' :=
      Subgroup.mem_subgroupOf.mp y.2
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
      MulAut.conj_inv_apply] at hy
    obtain ⟨xH, hxP, hxval⟩ := Subgroup.mem_map.mp hy
    refine ⟨⟨xH, hxP⟩, ?_⟩
    ext
    change g * (xH : G) * g⁻¹ = ((y : (g • S' : Sylow p G)) : G)
    have hxval' : (xH : G) = g⁻¹ * ((y : (g • S' : Sylow p G)) : G) * g := hxval
    rw [hxval']
    group

section MackeyAndSylow

universe u

variable {R G : Type u} [CommRing R] [Group G] [Finite G]

/-- **Mackey stability of subgroup-universal vanishing under induction**: if `H^{m+1}(L, N) = 0`
for every subgroup `L ≤ H`, then `H^{m+1}(K, Ind_H^G N) = 0` for every subgroup `K ≤ G`. -/
theorem isZero_res_ind_of_forall_isZero_res {H : Subgroup G} (N : Rep.{u} R H) (m : ℕ)
    (hN : ∀ (L : Subgroup H), IsZero (_root_.groupCohomology (Rep.res L.subtype N) (m + 1)))
    (K : Subgroup G) :
    IsZero (_root_.groupCohomology (Rep.res K.subtype (Rep.ind H.subtype N)) (m + 1)) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype K := Subgroup.fintypeOfFinite K
  let ι := DoubleCoset.Quotient (K : Set G) (H : Set G)
  let fam : ι → Rep.{u} R K := fun D ↦ Rep.mackeySummand H K D.out N
  have h1 : Rep.res K.subtype (Rep.ind H.subtype N) ≅ Rep.pi fam :=
    Rep.mackeyDecomposition N ≪≫ Rep.directSumIsoPi fam
  have hsummand (D : ι) : IsZero (_root_.groupCohomology (fam D) (m + 1)) := by
    let s := D.out
    let M_s : Subgroup K := (TauCeti.mackeySubgroup s H K).subgroupOf K
    let fH : M_s →* H := TauCeti.mackeyToH s H K
    have hfH : Function.Injective fH := by
      intro x y hxy
      have hval : (fH x : G) = (fH y : G) := congrArg Subtype.val hxy
      rw [TauCeti.coe_mackeyToH_apply, TauCeti.coe_mackeyToH_apply] at hval
      have hmul : ((x : K) : G) = ((y : K) : G) := by
        calc ((x : K) : G) = s * (s⁻¹ * ((x : K) : G) * s) * s⁻¹ := by group
          _ = s * (s⁻¹ * ((y : K) : G) * s) * s⁻¹ := by rw [hval]
          _ = ((y : K) : G) := by group
      exact Subtype.ext (Subtype.ext hmul)
    let L : Subgroup H := fH.range
    let eGrp : M_s ≃* L := MonoidHom.ofInjective hfH
    let iso1 : _root_.groupCohomology (fam D) (m + 1) ≅
        _root_.groupCohomology (Rep.res fH N) (m + 1) :=
      ((_root_.groupCohomology.functor R K (m + 1)).mapIso
        (Rep.indCoindIso (Rep.res fH N))) ≪≫
        _root_.groupCohomology.coindIso (Rep.res fH N) (m + 1)
    let iso2 : _root_.groupCohomology (Rep.res L.subtype N) (m + 1) ≅
        _root_.groupCohomology (Rep.res fH N) (m + 1) :=
      _root_.groupCohomology.mapIso eGrp.symm (LinearEquiv.refl R N.V) (fun x ↦
        LinearMap.ext fun v ↦ by
          change N.ρ (L.subtype x) v = N.ρ (fH (eGrp.symm x)) v
          have hx : fH (eGrp.symm x) = L.subtype x :=
            congrArg Subtype.val (eGrp.apply_symm_apply x)
          rw [hx]) (m + 1)
    exact (iso1 ≪≫ iso2.symm).isZero_iff.mpr (hN L)
  have hpi : IsZero (tateCohomology (Rep.pi fam) ((m + 1 : ℕ) : ℤ)) := by
    have hsub (D : ι) : Subsingleton (tateCohomology (fam D) ((m + 1 : ℕ) : ℤ)) :=
      ModuleCat.subsingleton_of_isZero <|
        ((_root_.TateCohomology.isoGroupCohomology (m + 1)).app (fam D)).isZero_iff.mpr
          (hsummand D)
    have : Subsingleton (tateCohomology (Rep.pi fam) ((m + 1 : ℕ) : ℤ)) :=
      (TauCeti.TateCohomology.linearEquivPi fam ((m + 1 : ℕ) : ℤ)).toEquiv.subsingleton
    exact ModuleCat.isZero_of_subsingleton _
  have hpiG : IsZero (_root_.groupCohomology (Rep.pi fam) (m + 1)) :=
    ((_root_.TateCohomology.isoGroupCohomology (m + 1)).app (Rep.pi fam)).isZero_iff.mp hpi
  exact ((_root_.groupCohomology.functor R K (m + 1)).mapIso h1).isZero_iff.mpr hpiG

/-- **Mackey stability of subgroup-universal vanishing under coinduction**: if `H^{m+1}(L, N) = 0`
for every subgroup `L ≤ H`, then `H^{m+1}(K, Coind_H^G N) = 0` for every subgroup `K ≤ G`. -/
theorem isZero_res_coind_of_forall_isZero_res {H : Subgroup G} (N : Rep.{u} R H) (m : ℕ)
    (hN : ∀ (L : Subgroup H), IsZero (_root_.groupCohomology (Rep.res L.subtype N) (m + 1)))
    (K : Subgroup G) :
    IsZero (_root_.groupCohomology (Rep.res K.subtype (Rep.coind H.subtype N)) (m + 1)) := by
  classical
  let iso : Rep.res K.subtype (Rep.ind H.subtype N) ≅ Rep.res K.subtype (Rep.coind H.subtype N) :=
    (Rep.resFunctor K.subtype).mapIso (Rep.indCoindIso N)
  exact ((_root_.groupCohomology.functor R K (m + 1)).mapIso iso).isZero_iff.mp
    (isZero_res_ind_of_forall_isZero_res N m hN K)

/-- **Sylow detection of subgroup-universal group cohomology vanishing**: `H^{m+1}(H, M) = 0` for
every subgroup `H ≤ G` if and only if for every prime `p` dividing `Nat.card G` there exists a
Sylow `p`-subgroup `S : Sylow p G` such that `H^{m+1}(Q, Res_S^G M) = 0` for all `Q ≤ S`. -/
theorem forall_isZero_res_iff_sylow (M : Rep.{u} R G) (m : ℕ) :
    (∀ (H : Subgroup G), IsZero (_root_.groupCohomology (Rep.res H.subtype M) (m + 1))) ↔
      ∀ (p : ℕ) [Fact p.Prime], p ∣ Nat.card G →
        ∃ S : Sylow p G, ∀ (Q : Subgroup S),
          IsZero (_root_.groupCohomology
            (Rep.res Q.subtype (Rep.res (S : Subgroup G).subtype M)) (m + 1)) := by
  refine ⟨fun h p _ _ ↦ ?_, fun h H ↦ ?_⟩
  · obtain ⟨S⟩ := (inferInstance : Nonempty (Sylow p G))
    refine ⟨S, fun Q ↦ ?_⟩
    let Q' : Subgroup G := Q.map (S : Subgroup G).subtype
    let eGrp : Q ≃* Q' := Q.equivMapOfInjective (S : Subgroup G).subtype Subtype.val_injective
    let iso : _root_.groupCohomology (Rep.res Q'.subtype M) (m + 1) ≅
        _root_.groupCohomology (Rep.res Q.subtype (Rep.res (S : Subgroup G).subtype M)) (m + 1) :=
      _root_.groupCohomology.mapIso eGrp.symm (LinearEquiv.refl R M.V) (fun x ↦
        LinearMap.ext fun v ↦ by
          change M.ρ (Q'.subtype x) v = M.ρ ((S : Subgroup G).subtype (Q.subtype (eGrp.symm x))) v
          have hx : ((S : Subgroup G).subtype (Q.subtype (eGrp.symm x)) : G) = Q'.subtype x := by
            change ((eGrp (eGrp.symm x) : Q') : G) = Q'.subtype x
            rw [eGrp.apply_symm_apply]
            rfl
          rw [hx]) (m + 1)
    exact iso.isZero_iff.mp (h Q')
  · refine isZero_of_isZero_sylow (Rep.res H.subtype M) m fun p _ hpH ↦ ?_
    have hpG : p ∣ Nat.card G := hpH.trans ((Subgroup.card_dvd_of_le (le_top : H ≤ ⊤)).trans
      (by rw [Nat.card_congr Subgroup.topEquiv.toEquiv]))
    obtain ⟨S, hS⟩ := h p hpG
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p H))
    refine ⟨P, ?_⟩
    have hP' : IsPGroup p ((P : Subgroup H).map H.subtype) := P.isPGroup.map H.subtype
    obtain ⟨S', hle⟩ := hP'.exists_le_sylow
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G S' S
    let Q : Subgroup (g • S' : Sylow p G) :=
      (MulAut.conj g • ((P : Subgroup H).map H.subtype)).subgroupOf (g • S' : Sylow p G)
    let ePQ : P ≃* Q := conjSubgroupMulEquiv P S' hle g
    let eLin : M.V ≃ₗ[R] M.V := LinearEquiv.ofLinearMap (M.ρ g) (M.ρ g⁻¹)
      (by ext v; simp [← mul_apply_eq_comp, ← map_mul])
      (by ext v; simp [← mul_apply_eq_comp, ← map_mul])
    let iso : _root_.groupCohomology (Rep.res (P : Subgroup H).subtype (Rep.res H.subtype M))
          (m + 1) ≅
        _root_.groupCohomology
          (Rep.res Q.subtype (Rep.res ((g • S' : Sylow p G) : Subgroup G).subtype M)) (m + 1) :=
      _root_.groupCohomology.mapIso (A := Rep.res Q.subtype
          (Rep.res ((g • S' : Sylow p G) : Subgroup G).subtype M))
        (B := Rep.res (P : Subgroup H).subtype (Rep.res H.subtype M))
        ePQ eLin (fun x ↦ LinearMap.ext fun v ↦ by
          change M.ρ g (M.ρ ((x : H) : G) v) =
            M.ρ (((ePQ x : Q) : (g • S' : Sylow p G)) : G) (M.ρ g v)
          change M.ρ g (M.ρ ((x : H) : G) v) = M.ρ (g * ((x : H) : G) * g⁻¹) (M.ρ g v)
          simp only [← mul_apply_eq_comp, ← map_mul]
          congr 2
          group) (m + 1)
    exact iso.isZero_iff.mpr (hS Q)

end MackeyAndSylow

end TauCeti.groupCohomology

namespace TauCeti.TateCohomology

section SylowTate

universe u

variable {R G : Type u} [CommRing R] [Group G]

/-- **Sylow reduction for Tate cohomology in any integer degree**: if for every prime `p` dividing
`Nat.card G` there exists a Sylow `p`-subgroup `S` of `G` with `Ĥⁿ(S, A) = 0`, then
`Ĥⁿ(G, A) = 0`. -/
theorem isZero_of_isZero_sylow [Fintype G] (A : Rep.{u} R G) (n : ℤ)
    (h : ∀ (p : ℕ) [Fact p.Prime], p ∣ Nat.card G →
      ∃ S : Sylow p G, have : Fintype S := Subgroup.fintypeOfFinite (S : Subgroup G)
        IsZero (tateCohomology (Rep.res (S : Subgroup G).subtype A) n)) :
    IsZero (tateCohomology A n) := by
  suffices hsub : ∀ (m : ℕ) (y : tateCohomology A n), m ∣ Nat.card G → 0 < m → m • y = 0 → y = 0 by
    have : Subsingleton (tateCohomology A n) :=
      subsingleton_of_forall_eq 0 fun x ↦ hsub _ x dvd_rfl Nat.card_pos (natCard_nsmul_eq_zero x)
    exact ModuleCat.isZero_of_subsingleton _
  intro m
  induction m using Nat.recOnPrimePow with
  | zero => exact fun _ _ h0 _ ↦ absurd h0 (lt_irrefl 0)
  | one => exact fun y _ _ hy ↦ by simpa using hy
  | prime_pow_mul a p k hp _ hk ih =>
    intro y hdiv hpos hy
    have : Fact p.Prime := ⟨hp⟩
    have hpdiv : p ∣ Nat.card G :=
      ((dvd_pow_self p hk.ne').trans (dvd_mul_right _ _)).trans hdiv
    obtain ⟨S, hS⟩ := h p hpdiv
    let _ : Fintype (S : Subgroup G) := Subgroup.fintypeOfFinite (S : Subgroup G)
    have hcop : Nat.Coprime (p ^ k) (S : Subgroup G).index :=
      Nat.Coprime.pow_left k <|
        (Nat.Prime.coprime_iff_not_dvd hp).2 (Sylow.not_dvd_index S)
    have hay : a • y = 0 := by
      refine (nsmul_eq_zero_iff_of_coprime hcop).1 ⟨by rw [← mul_smul, hy], ?_⟩
      rw [← res_comp_cor_apply A (S : Subgroup G) n (a • y),
        (ModuleCat.subsingleton_of_isZero hS).elim (res A (S : Subgroup G) n (a • y)) 0,
        map_zero]
    exact ih y ((dvd_mul_left _ _).trans hdiv) (Nat.pos_of_mul_pos_left hpos) hay

/-- **Sylow detection of subgroup-universal Tate cohomology vanishing**: in any integer degree
`n : ℤ`, `Ĥⁿ(H, M) = 0` for every subgroup `H ≤ G` if and only if for every prime `p` dividing
`Nat.card G` there exists a Sylow `p`-subgroup `S : Sylow p G` such that
`Ĥⁿ(Q, Res_S^G M) = 0` for all `Q ≤ S`. -/
theorem forall_isZero_res_iff_sylow [Finite G] (M : Rep.{u} R G) (n : ℤ) :
    (∀ (H : Subgroup G) [Fintype H], IsZero (tateCohomology (Rep.res H.subtype M) n)) ↔
      ∀ (p : ℕ) [Fact p.Prime], p ∣ Nat.card G →
        ∃ S : Sylow p G, ∀ (Q : Subgroup S) [Fintype Q],
          IsZero (tateCohomology
            (Rep.res Q.subtype (Rep.res (S : Subgroup G).subtype M)) n) := by
  let _ : Fintype G := Fintype.ofFinite G
  refine ⟨fun h p _ _ ↦ ?_, fun h H _ ↦ ?_⟩
  · obtain ⟨S⟩ := (inferInstance : Nonempty (Sylow p G))
    refine ⟨S, fun Q _ ↦ ?_⟩
    let Q' : Subgroup G := Q.map (S : Subgroup G).subtype
    let _ : Fintype Q' := Subgroup.fintypeOfFinite Q'
    let eGrp : Q ≃* Q' := Q.equivMapOfInjective (S : Subgroup G).subtype Subtype.val_injective
    let hφ : (Rep.res Q.subtype (Rep.res (S : Subgroup G).subtype M)).ρ.IsIntertwiningMap
        ((Rep.res Q'.subtype M).ρ.comp (eGrp : Q →* Q')) (LinearEquiv.refl R M.V) :=
      ⟨fun x v ↦ by
        change M.ρ ((S : Subgroup G).subtype (Q.subtype x)) v = M.ρ (Q'.subtype (eGrp x)) v
        rfl⟩
    exact (mapIso (e := eGrp) (e' := LinearEquiv.refl R M.V) hφ n).isZero_iff.mpr (h Q')
  · refine isZero_of_isZero_sylow (Rep.res H.subtype M) n fun p _ hpH ↦ ?_
    have hpG : p ∣ Nat.card G := hpH.trans ((Subgroup.card_dvd_of_le (le_top : H ≤ ⊤)).trans
      (by rw [Nat.card_congr Subgroup.topEquiv.toEquiv]))
    obtain ⟨S, hS⟩ := h p hpG
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p H))
    refine ⟨P, ?_⟩
    let _ : Fintype (P : Subgroup H) := Subgroup.fintypeOfFinite (P : Subgroup H)
    have hP' : IsPGroup p ((P : Subgroup H).map H.subtype) := P.isPGroup.map H.subtype
    obtain ⟨S', hle⟩ := hP'.exists_le_sylow
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G S' S
    let Q : Subgroup (g • S' : Sylow p G) :=
      (MulAut.conj g • ((P : Subgroup H).map H.subtype)).subgroupOf (g • S' : Sylow p G)
    let _ : Fintype Q := Subgroup.fintypeOfFinite Q
    let ePQ : P ≃* Q := TauCeti.groupCohomology.conjSubgroupMulEquiv P S' hle g
    let eLin : M.V ≃ₗ[R] M.V := LinearEquiv.ofLinearMap (M.ρ g) (M.ρ g⁻¹)
      (by ext v; simp [← mul_apply_eq_comp, ← map_mul])
      (by ext v; simp [← mul_apply_eq_comp, ← map_mul])
    let hInter : (Rep.res (P : Subgroup H).subtype (Rep.res H.subtype M)).ρ.IsIntertwiningMap
        ((Rep.res Q.subtype
          (Rep.res ((g • S' : Sylow p G) : Subgroup G).subtype M)).ρ.comp (ePQ : P →* Q)) eLin :=
      ⟨fun x v ↦ by
        change M.ρ g (M.ρ ((x : H) : G) v) =
          M.ρ (((ePQ x : Q) : (g • S' : Sylow p G)) : G) (M.ρ g v)
        change M.ρ g (M.ρ ((x : H) : G) v) = M.ρ (g * ((x : H) : G) * g⁻¹) (M.ρ g v)
        simp only [← mul_apply_eq_comp, ← map_mul]
        congr 2
        group⟩
    exact (mapIso (e := ePQ) (e' := eLin) hInter n).isZero_iff.mpr (hS Q)

end SylowTate

private theorem moduleProjective_coind {R G : Type} [CommRing R] [Group G] [Finite G]
    (H : Subgroup G) (N : Rep R H) [Module.Free R N] :
    Module.Projective R (Rep.coind H.subtype N) := by
  let _ : Finite (G ⧸ H) := inferInstance
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite _
  let _ : Fintype (Quotient (QuotientGroup.rightRel H)) := QuotientGroup.fintypeQuotientRightRel
  have : Module.Free R (Rep.coind H.subtype N) :=
    Module.Free.of_equiv (TauCeti.Rep.coindSubtypeEquivPi N).symm
  exact inferInstance

section MackeyDualNegOne

variable {G : Type} [Group G] [Finite G]

/-- **Mackey stability of subgroup-universal `Ĥ⁻¹` vanishing under coinduction**: for a finite
group `G`, subgroup `H ≤ G`, and `N : Rep ℤ H` finitely generated and projective over `ℤ`, if
`Ĥ⁻¹(L, N) = 0` for all `L ≤ H`, then `Ĥ⁻¹(K, Coind_H^G N) = 0` for all `K ≤ G`. -/
theorem isZero_negOne_res_coind_of_forall_isZero_res {H : Subgroup G} (N : Rep ℤ H)
    [Module.Projective ℤ N] [Module.Finite ℤ N]
    (hN : ∀ (L : Subgroup H) [Fintype L], IsZero (tateCohomology (Rep.res L.subtype N) (-1)))
    (K : Subgroup G) [Fintype K] :
    IsZero (tateCohomology (Rep.res K.subtype (Rep.coind H.subtype N)) (-1)) := by
  let _ : Fintype G := Fintype.ofFinite G
  have hNdual (L : Subgroup H) :
      IsZero (_root_.groupCohomology (Rep.res L.subtype N.dual) 1) := by
    let _ : Fintype L := Subgroup.fintypeOfFinite L
    exact (isZero_groupCohomology_one_res_dual_iff L N).mpr (hN L)
  have hCoindDual :
      IsZero (_root_.groupCohomology (Rep.res K.subtype (Rep.coind H.subtype N.dual)) 1) :=
    TauCeti.groupCohomology.isZero_res_coind_of_forall_isZero_res N.dual 0 hNdual K
  classical
  have : Module.IsTorsionFree ℤ N := inferInstance
  have : Module.Free ℤ N := Module.free_of_finite_type_torsion_free'
  have hpCoind := moduleProjective_coind (R := ℤ) H N
  have hmCoind : (Representation.coindV H.subtype N.ρ).module =
      AddCommGroup.toIntModule (Rep.coind H.subtype N) :=
    Subsingleton.elim _ _
  have : Module.Projective ℤ (Rep.coind H.subtype N) := hmCoind ▸ hpCoind
  let iso : Rep.res K.subtype (Rep.coind H.subtype N).dual ≅
      Rep.res K.subtype (Rep.coind H.subtype N.dual) :=
    (Rep.resFunctor K.subtype).mapIso
      (Rep.dualCongrIso (Rep.indCoindIso N) ≪≫ Rep.indDualIsoCoindDual H N)
  have hDualCoind :
      IsZero (_root_.groupCohomology (Rep.res K.subtype (Rep.coind H.subtype N).dual) 1) :=
    ((_root_.groupCohomology.functor ℤ K 1).mapIso iso).isZero_iff.mpr hCoindDual
  exact (isZero_groupCohomology_one_res_dual_iff K (Rep.coind H.subtype N)).mp hDualCoind

/-- **Mackey stability of subgroup-universal `Ĥ⁻¹` vanishing under induction**: for a finite
group `G`, subgroup `H ≤ G`, and `N : Rep ℤ H` finitely generated and projective over `ℤ`, if
`Ĥ⁻¹(L, N) = 0` for all `L ≤ H`, then `Ĥ⁻¹(K, Ind_H^G N) = 0` for all `K ≤ G`. -/
theorem isZero_negOne_res_ind_of_forall_isZero_res {H : Subgroup G} (N : Rep ℤ H)
    [Module.Projective ℤ N] [Module.Finite ℤ N]
    (hN : ∀ (L : Subgroup H) [Fintype L], IsZero (tateCohomology (Rep.res L.subtype N) (-1)))
    (K : Subgroup G) [Fintype K] :
    IsZero (tateCohomology (Rep.res K.subtype (Rep.ind H.subtype N)) (-1)) := by
  classical
  let iso : Rep.res K.subtype (Rep.ind H.subtype N) ≅ Rep.res K.subtype (Rep.coind H.subtype N) :=
    (Rep.resFunctor K.subtype).mapIso (Rep.indCoindIso N)
  exact ((tateCohomologyFunctor (-1)).mapIso iso).isZero_iff.mpr
    (isZero_negOne_res_coind_of_forall_isZero_res N hN K)

end MackeyDualNegOne

end TauCeti.TateCohomology

namespace TauCeti.groupCohomology

private structure EndoMiyataIndex (G : Type) [Group G] (r : Subgroup G → ℕ) where
  subgrp : Subgroup G
  idx : Fin (r subgrp)
  coset : G ⧸ subgrp

private local instance instMulActionEndoMiyataIndex {G : Type} [Group G] {r : Subgroup G → ℕ} :
    MulAction G (EndoMiyataIndex G r) where
  smul g p := ⟨p.subgrp, p.idx, g • p.coset⟩
  one_smul p := by
    rcases p with ⟨H, l, q⟩
    change EndoMiyataIndex.mk H l ((1 : G) • q) = EndoMiyataIndex.mk H l q
    rw [one_smul]
  mul_smul g₁ g₂ p := by
    rcases p with ⟨H, l, q⟩
    change EndoMiyataIndex.mk H l ((g₁ * g₂) • q) = EndoMiyataIndex.mk H l (g₁ • g₂ • q)
    rw [mul_smul]

private def endoMiyataEquivSigma {G : Type} [Group G] {r : Subgroup G → ℕ} :
    EndoMiyataIndex G r ≃ Σ H : Subgroup G, Fin (r H) × (G ⧸ H) where
  toFun p := ⟨p.subgrp, p.idx, p.coset⟩
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv p := by cases p; rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl

section PermutationExtensionsAndCover

variable {G : Type} [Group G]

/-- First group cohomology `H¹(G, ℤ[X])` vanishes for every finite group `G` and finite `G`-set
`X`, by contragredient Pontryagin duality with `Ĥ⁻¹(G, ℤ[X]) = 0` and self-duality of `ℤ[X]`. -/
theorem isZero_groupCohomology_one_ofMulAction [Finite G] (X : Type) [MulAction G X] [Finite X] :
    IsZero (_root_.groupCohomology (Rep.ofMulAction ℤ G X) 1) := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (⊤ : Subgroup G) := Subgroup.fintypeOfFinite ⊤
  have h1 : IsZero (tateCohomology (Rep.ofMulAction ℤ G X) 1) :=
    ((TauCeti.TateCohomology.resIso Subgroup.topEquiv 1).app
      (Rep.ofMulAction ℤ G X)).isZero_iff.mp
      (TauCeti.TateCohomology.isZero_tateCohomology_one_res_ofMulAction X ⊤)
  exact ((_root_.TateCohomology.isoGroupCohomology 1).app _).isZero_iff.mp h1

/-- **Equivariant splitting against permutation representations**: for any short exact sequence
`0 → C → E → R[X] → 0` in `Rep R G` over a group `G` such that `H¹(H, C) = 0` for every subgroup
`H ≤ G`, the projection `π : E ⟶ R[X]` admits a `G`-equivariant section `s : R[X] ⟶ E` satisfying
`s ≫ π = 𝟙 _`. -/
theorem exists_section_of_shortExact_ofMulAction {R : Type} [CommRing R]
    {X : Type} [MulAction G X] {C E : Rep.{0} R G}
    (i : C ⟶ E) (π : E ⟶ Rep.ofMulAction R G X) (hzero : i ≫ π = 0)
    (hS : (ShortComplex.mk i π hzero).ShortExact)
    (hC : ∀ H : Subgroup G, IsZero (_root_.groupCohomology (Rep.res H.subtype C) 1)) :
    ∃ s : Rep.ofMulAction R G X ⟶ E, s ≫ π = 𝟙 (Rep.ofMulAction R G X) := by
  let S := ShortComplex.mk i π hzero
  let Ω := MulAction.orbitRel.Quotient G X
  have hlift (ω : Ω) : ∃ v : E,
      v ∈ (Rep.res (MulAction.stabilizer G ω.out).subtype E).ρ.invariants ∧
        π.hom v = MonoidAlgebra.single ω.out 1 := by
    let H := MulAction.stabilizer G ω.out
    have hSH : (S.map (Rep.resFunctor H.subtype)).ShortExact :=
      (Rep.shortExact_res H.subtype).2 hS
    have hexact := shortExact_map_invariantsFunctor R H hSH (hC H)
    have hsurj := (ModuleCat.epi_iff_surjective ((S.map (Rep.resFunctor H.subtype)).map
      (Rep.invariantsFunctor R H)).g).mp hexact.epi_g
    have hinv : MonoidAlgebra.single ω.out (1 : R) ∈
        (Rep.res H.subtype (Rep.ofMulAction R G X)).ρ.invariants := by
      intro h
      change Representation.ofMulAction R G X (h : G) (MonoidAlgebra.single ω.out 1) =
        MonoidAlgebra.single ω.out 1
      rw [Representation.ofMulAction_single, MulAction.mem_stabilizer_iff.mp h.2]
    obtain ⟨⟨v, hv⟩, hv_eq⟩ := hsurj ⟨MonoidAlgebra.single ω.out 1, hinv⟩
    exact ⟨v, hv, congrArg Subtype.val hv_eq⟩
  choose v hv hv_eq using hlift
  have horb (x : X) : ∃ g : G, g • (Quotient.mk'' x : Ω).out = x := by
    have hrel : MulAction.orbitRel G X x (Quotient.mk'' x : Ω).out :=
      Quotient.exact' (Quotient.out_eq' (Quotient.mk'' x)).symm
    exact MulAction.mem_orbit_iff.mp hrel
  choose γ hγ using horb
  let f : X → E := fun x ↦ E.ρ (γ x) (v (Quotient.mk'' x))
  have hf_smul (g : G) (x : X) : f (g • x) = E.ρ g (f x) := by
    dsimp only [f]
    have hω : (Quotient.mk'' (g • x) : Ω) = Quotient.mk'' x := Quotient.sound' ⟨g, rfl⟩
    have hstab : (γ (g • x))⁻¹ * g * γ x ∈ MulAction.stabilizer G (Quotient.mk'' x : Ω).out := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hγ x,
        inv_smul_eq_iff, ← hω, hγ (g • x)]
    have hfix := hv (Quotient.mk'' x) ⟨(γ (g • x))⁻¹ * g * γ x, hstab⟩
    have hfix' : E.ρ ((γ (g • x))⁻¹ * g * γ x) (v (Quotient.mk'' x)) = v (Quotient.mk'' x) := hfix
    have hv_congr : v (Quotient.mk'' (g • x)) = v (Quotient.mk'' x) := congrArg v hω
    calc E.ρ (γ (g • x)) (v (Quotient.mk'' (g • x)))
        = E.ρ (γ (g • x)) (v (Quotient.mk'' x)) := by rw [hv_congr]
      _ = E.ρ (γ (g • x)) (E.ρ ((γ (g • x))⁻¹ * g * γ x) (v (Quotient.mk'' x))) := by rw [hfix']
      _ = E.ρ g (E.ρ (γ x) (v (Quotient.mk'' x))) := by
          simp only [← mul_apply_eq_comp, ← map_mul]
          congr 2
          group
  let s : Rep.ofMulAction R G X ⟶ E :=
    Rep.ofHom
      { toLinearMap := Finsupp.linearCombination R f ∘ₗ
          (MonoidAlgebra.coeffLinearEquiv R).toLinearMap
        isIntertwining' g := by
          apply MonoidAlgebra.lhom_ext'
          intro x
          apply LinearMap.ext_ring
          simp [Representation.ofMulAction_single, hf_smul] }
  refine ⟨s, ?_⟩
  apply Rep.ofMulAction_hom_ext
  intro x
  change π.hom (s.hom (MonoidAlgebra.single x 1)) = MonoidAlgebra.single x 1
  have hsx : s.hom (MonoidAlgebra.single x 1) = f x := by
    change (Finsupp.linearCombination R f ∘ₗ (MonoidAlgebra.coeffLinearEquiv R).toLinearMap)
      (MonoidAlgebra.single x 1) = f x
    simp
  rw [hsx]
  dsimp only [f]
  rw [Rep.hom_comm_apply π (γ x), hv_eq]
  change Representation.ofMulAction R G X (γ x)
      (MonoidAlgebra.single (Quotient.mk'' x : Ω).out 1) = MonoidAlgebra.single x 1
  rw [Representation.ofMulAction_single, hγ x]

private theorem isZero_groupCohomology_one_of_shortExact_of_surjective_invariants
    {R K : Type} [CommRing R] [Group K] {S : ShortComplex (Rep.{0} R K)} (hS : S.ShortExact)
    (hsurj : Function.Surjective ((Rep.invariantsFunctor R K).map S.g).hom)
    (hX₂ : IsZero (_root_.groupCohomology S.X₂ 1)) :
    IsZero (_root_.groupCohomology S.X₁ 1) := by
  have hepi_inv : Epi ((Rep.invariantsFunctor R K).map S.g) :=
    (ModuleCat.epi_iff_surjective _).mpr hsurj
  have hcomm := _root_.groupCohomology.map_id_comp_H0Iso_hom S.g
  have hepi_H0 : Epi (_root_.groupCohomology.map (MonoidHom.id K) S.g 0) := by
    have heq : _root_.groupCohomology.map (MonoidHom.id K) S.g 0 =
        (_root_.groupCohomology.H0Iso S.X₂).hom ≫
          (Rep.invariantsFunctor R K).map S.g ≫
          (_root_.groupCohomology.H0Iso S.X₃).inv := by
      rw [← Category.assoc, ← hcomm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [heq]
    infer_instance
  have hepi_sc : Epi (_root_.groupCohomology.mapShortComplex₃ hS (i := 0) (j := 1) rfl).f :=
    hepi_H0
  have hδ_zero : (_root_.groupCohomology.mapShortComplex₃ hS (i := 0) (j := 1) rfl).g = 0 :=
    (cancel_epi (_root_.groupCohomology.mapShortComplex₃ hS (i := 0) (j := 1) rfl).f).mp <| by
      rw [(_root_.groupCohomology.mapShortComplex₃ hS (i := 0) (j := 1) rfl).zero,
        Limits.comp_zero]
  have hmono_f : Mono (_root_.groupCohomology.mapShortComplex₁ hS (i := 0) (j := 1) rfl).g :=
    (_root_.groupCohomology.mapShortComplex₁_exact hS (i := 0) (j := 1) rfl).mono_g hδ_zero
  have hf_zero : (_root_.groupCohomology.mapShortComplex₁ hS (i := 0) (j := 1) rfl).g = 0 :=
    hX₂.eq_of_tgt _ _
  have hsub : Subsingleton
      ((_root_.groupCohomology.mapShortComplex₁ hS (i := 0) (j := 1) rfl).X₂) :=
    ⟨fun x y ↦ (ModuleCat.mono_iff_injective
      (_root_.groupCohomology.mapShortComplex₁ hS (i := 0) (j := 1) rfl).g).mp hmono_f <| by
        rw [hf_zero]; rfl⟩
  exact @ModuleCat.isZero_of_subsingleton R _ (_root_.groupCohomology S.X₁ 1) hsub

/-- **Endo–Miyata's universal coflasque cover**: for any finite group `G` and finitely generated
integral representation `M : Rep ℤ G`, there exist a finite `G`-set `X`, an integral `G`-lattice `C`
(`Module.Free ℤ C` and `Module.Finite ℤ C`), and a short exact sequence `0 → C → ℤ[X] → M → 0`
in `Rep ℤ G` such that `H¹(K, C) = 0` for every subgroup `K ≤ G`. -/
theorem exists_coflasque_cover [Finite G] (M : Rep.{0} ℤ G) [Module.Finite ℤ M] :
    ∃ (X : Type) (_ : Fintype X) (_ : MulAction G X) (C : Rep.{0} ℤ G) (_ : Module.Free ℤ C)
      (_ : Module.Finite ℤ C) (i : C ⟶ Rep.ofMulAction ℤ G X)
      (π : Rep.ofMulAction ℤ G X ⟶ M) (hzero : i ≫ π = 0),
      (ShortComplex.mk i π hzero).ShortExact ∧
        ∀ K : Subgroup G, IsZero (_root_.groupCohomology (Rep.res K.subtype C) 1) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hNoeth : IsNoetherian ℤ M := inferInstance
  have hfg (H : Subgroup G) : ∃ (r : ℕ) (gen : Fin r → M),
      (∀ l, gen l ∈ (Rep.res H.subtype M).ρ.invariants) ∧
        (Rep.res H.subtype M).ρ.invariants ≤ Submodule.span ℤ (Set.range gen) := by
    obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (Rep.res H.subtype M).ρ.invariants :
      Submodule.FG (Rep.res H.subtype M).ρ.invariants)
    let e := s.equivFin
    refine ⟨s.card, fun l ↦ (e.symm l).1, fun l ↦ s.mem_coe.mp (e.symm l).2 |> fun h ↦ by
        rw [← hs]; exact Submodule.subset_span h, ?_⟩
    rw [← hs, Submodule.span_le]
    intro m hm
    exact Submodule.subset_span ⟨e ⟨m, hm⟩, by simp⟩
  choose r gen hgen_inv hgen_span using hfg
  let X := EndoMiyataIndex G r
  let _ : Fintype X := Fintype.ofEquiv _ endoMiyataEquivSigma.symm
  let evalCoset (H : Subgroup G) (u : M) (hu : u ∈ (Rep.res H.subtype M).ρ.invariants)
      (q : G ⧸ H) : M :=
    Quotient.liftOn' q (fun g ↦ M.ρ g u) fun a b hab ↦ by
      have hmem : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
      have hfix : M.ρ (a⁻¹ * b) u = u := hu ⟨a⁻¹ * b, hmem⟩
      calc M.ρ a u = M.ρ a (M.ρ (a⁻¹ * b) u) := by rw [hfix]
        _ = M.ρ b u := by rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
  let evalPt : X → M := fun p ↦
    evalCoset p.subgrp (gen p.subgrp p.idx) (hgen_inv p.subgrp p.idx) p.coset
  have heval_smul (g : G) (p : X) : evalPt (g • p) = M.ρ g (evalPt p) := by
    rcases p with ⟨H, l, q⟩
    induction q using QuotientGroup.induction_on with
    | H a =>
      change M.ρ (g * a) (gen H l) = M.ρ g (M.ρ a (gen H l))
      rw [map_mul, mul_apply_eq_comp]
  let π : Rep.ofMulAction ℤ G X ⟶ M :=
    Rep.ofHom
      { toLinearMap := Finsupp.linearCombination ℤ evalPt ∘ₗ
          (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap
        isIntertwining' g := by
          apply MonoidAlgebra.lhom_ext'
          intro p
          apply LinearMap.ext_ring
          simp [Representation.ofMulAction_single, heval_smul] }
  have hπ_single (p : X) : π.hom (MonoidAlgebra.single p 1) = evalPt p := by
    change ((Finsupp.linearCombination ℤ evalPt).comp
      (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap) (MonoidAlgebra.single p 1) = evalPt p
    have h1 : (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap (MonoidAlgebra.single p 1) =
        Finsupp.single p (1 : ℤ) := rfl
    rw [LinearMap.comp_apply, h1, Finsupp.linearCombination_single]
    exact @one_smul ℤ M _ M.hV2.toMulAction (evalPt p)
  have hsurj_inv (K : Subgroup G) :
      Function.Surjective (((Rep.invariantsFunctor ℤ K).map (Rep.resMap K.subtype π)).hom) := by
    intro w
    have hw_mem : w.1 ∈ Submodule.span ℤ (Set.range (gen K)) := hgen_span K w.2
    obtain ⟨v, hv⟩ : ∃ v : (Rep.res K.subtype (Rep.ofMulAction ℤ G X)).ρ.invariants,
        π.hom v.1 = w.1 := by
      refine Submodule.span_induction (p := fun y _ ↦
        ∃ v : (Rep.res K.subtype (Rep.ofMulAction ℤ G X)).ρ.invariants, π.hom v.1 = y)
        ?_ ?_ ?_ ?_ hw_mem
      · rintro _ ⟨l, rfl⟩
        let p₀ : X := ⟨K, l, QuotientGroup.mk 1⟩
        have hp₀_inv : MonoidAlgebra.single p₀ (1 : ℤ) ∈
            (Rep.res K.subtype (Rep.ofMulAction ℤ G X)).ρ.invariants := by
          intro k
          change Representation.ofMulAction ℤ G X (k : G) (MonoidAlgebra.single p₀ 1) =
            MonoidAlgebra.single p₀ 1
          rw [Representation.ofMulAction_single]
          have hkp : (k : G) • p₀ = p₀ := by
            change EndoMiyataIndex.mk K l ((k : G) • QuotientGroup.mk 1) =
              EndoMiyataIndex.mk K l (QuotientGroup.mk 1)
            congr 1
            rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
            exact QuotientGroup.eq.mpr (by simp)
          rw [hkp]
        refine ⟨⟨MonoidAlgebra.single p₀ 1, hp₀_inv⟩, ?_⟩
        rw [hπ_single]
        change M.ρ (1 : G) (gen K l) = gen K l
        rw [map_one, one_apply_eq_self]
      · exact ⟨0, map_zero _⟩
      · rintro a b _ _ ⟨va, hva⟩ ⟨vb, hvb⟩
        exact ⟨va + vb, by rw [Submodule.coe_add, map_add, hva, hvb]⟩
      · rintro n a _ ⟨va, hva⟩
        refine ⟨n • va, ?_⟩
        rw [Submodule.coe_smul]
        have hmap := π.hom.toLinearMap.map_smul n va.1
        change π.hom.toLinearMap (n • va.1) = _ at hmap
        rw [← hva]
        exact hmap
    exact ⟨v, Subtype.ext hv⟩
  have hπ_surj : Function.Surjective π.hom := by
    intro m
    have hm : m ∈ (Rep.res (⊥ : Subgroup G).subtype M).ρ.invariants := by
      rintro ⟨g, hg⟩
      change M.ρ g m = m
      rw [Subgroup.mem_bot.mp hg, map_one, one_apply_eq_self]
    obtain ⟨v, hv⟩ := hsurj_inv ⊥ ⟨m, hm⟩
    exact ⟨v.1, congrArg Subtype.val hv⟩
  let kerSub : Submodule ℤ (Rep.ofMulAction ℤ G X) := LinearMap.ker π.hom.toLinearMap
  have hker_inv (g : G) (x : Rep.ofMulAction ℤ G X) (hx : x ∈ kerSub) :
      (Rep.ofMulAction ℤ G X).ρ g x ∈ kerSub := by
    change π.hom ((Rep.ofMulAction ℤ G X).ρ g x) = 0
    rw [Rep.hom_comm_apply π g x]
    have hx0 : π.hom x = 0 := hx
    rw [hx0, map_zero]
  let C : Rep.{0} ℤ G := Rep.of (Representation.subrepresentation (Rep.ofMulAction ℤ G X).ρ
    kerSub hker_inv)
  have hP_free : Module.Free ℤ (Rep.ofMulAction ℤ G X) :=
    Module.Free.of_basis (MonoidAlgebra.basis X ℤ)
  have hP_fin : Module.Finite ℤ (Rep.ofMulAction ℤ G X) :=
    Module.Finite.of_basis (MonoidAlgebra.basis X ℤ)
  obtain ⟨_, ⟨bC⟩⟩ := kerSub.nonempty_basis_of_pid
    (Module.Free.chooseBasis ℤ (Rep.ofMulAction ℤ G X))
  let instFreeC : Module.Free ℤ C := Module.Free.of_basis bC
  let instFinC : Module.Finite ℤ C := Module.Finite.of_basis bC
  let i : C ⟶ Rep.ofMulAction ℤ G X :=
    Rep.ofHom ⟨kerSub.subtype, fun _ ↦ rfl⟩
  have hzero : i ≫ π = 0 := by
    ext x
    exact x.2
  have hS : (ShortComplex.mk i π hzero).ShortExact :=
    { exact := (Rep.exact_iff_function_exact _).mpr fun x ↦
        ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.2⟩
      mono_f := (Rep.mono_iff_injective i).mpr Subtype.val_injective
      epi_g := (Rep.epi_iff_surjective π).mpr hπ_surj }
  refine ⟨X, inferInstance, inferInstance, C, instFreeC, instFinC, i, π, hzero, hS, fun K ↦ ?_⟩
  exact isZero_groupCohomology_one_of_shortExact_of_surjective_invariants
    ((Rep.shortExact_res K.subtype).2 hS) (hsurj_inv K)
    (TauCeti.TateCohomology.isZero_groupCohomology_one_res_ofMulAction X K)

end PermutationExtensionsAndCover

section Examples

/-- Concrete example on `G = Multiplicative (ZMod 2)`:
1. The rank-one trivial lattice `Rep.trivial ℤ G ℤ` has vanishing `Ĥ⁻¹(H, -)` for every subgroup
   `H ≤ G`, whereas the nontrivial rank-one sign lattice `Rep.orderTwoSignLattice` does not.
2. Endo–Miyata's universal coflasque cover yields a short exact sequence `0 → C → ℤ[X] → M → 0`
   for `M = Rep.orderTwoSignLattice` with `X` nonempty and finite and `H¹(K, C) = 0` for every
   subgroup `K ≤ G`. -/
theorem exists_nontrivial_sylowDescent_and_coflasque_cover_zmod2 :
    let G := Multiplicative (ZMod 2)
    Nontrivial Rep.orderTwoSignLattice ∧
      (∀ (H : Subgroup G) [Fintype H],
        IsZero (tateCohomology (Rep.res H.subtype (Rep.trivial ℤ G ℤ)) (-1))) ∧
      ¬ (∀ (H : Subgroup G) [Fintype H],
        IsZero (tateCohomology (Rep.res H.subtype Rep.orderTwoSignLattice) (-1))) ∧
      ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (_ : MulAction G X) (C : Rep.{0} ℤ G)
        (_ : Module.Free ℤ C) (_ : Module.Finite ℤ C) (i : C ⟶ Rep.ofMulAction ℤ G X)
        (π : Rep.ofMulAction ℤ G X ⟶ Rep.orderTwoSignLattice) (hzero : i ≫ π = 0),
        (ShortComplex.mk i π hzero).ShortExact ∧
          ∀ K : Subgroup G, IsZero (_root_.groupCohomology (Rep.res K.subtype C) 1) := by
  intro G
  let M := Rep.orderTwoSignLattice
  have htriv : ∀ (H : Subgroup G) [Fintype H],
      IsZero (tateCohomology (Rep.res H.subtype (Rep.trivial ℤ G ℤ)) (-1)) := by
    intro H _
    let isoTriv : Rep.res H.subtype (Rep.trivial ℤ G ℤ) ≅ Rep.trivial ℤ H ℤ :=
      Rep.mkIso (Representation.Equiv.refl _)
    exact ((tateCohomologyFunctor (-1)).mapIso isoTriv).isZero_iff.mpr
      (ModuleCat.isZero_of_subsingleton _)
  have hnot : ¬ (∀ (H : Subgroup G) [Fintype H],
      IsZero (tateCohomology (Rep.res H.subtype M) (-1))) := by
    intro hall
    let _ : Fintype (⊤ : Subgroup G) := Subgroup.fintypeOfFinite (⊤ : Subgroup G)
    exact Rep.not_isZero_tateCohomology_negOne_orderTwoSign <|
      ((TauCeti.TateCohomology.resIso Subgroup.topEquiv (-1)).app M).isZero_iff.mp (hall ⊤)
  obtain ⟨X, hFinX, hActX, C, hFreeC, hFinC, i, π, hzero, hS, hC⟩ :=
    exists_coflasque_cover M
  have hNonemptyX : Nonempty X := by
    by_contra hEmpty
    rw [not_nonempty_iff] at hEmpty
    have hsurj : Function.Surjective π.hom := (Rep.epi_iff_surjective π).mp hS.epi_g
    obtain ⟨x, hx⟩ := hsurj (1 : ℤ)
    have hx0 : x = 0 := by
      ext y
      exact hEmpty.elim y
    rw [hx0, map_zero] at hx
    exact zero_ne_one hx
  exact ⟨inferInstance, htriv, hnot, X, hFinX, hNonemptyX, hActX, C, hFreeC, hFinC, i, π, hzero,
    hS, hC⟩

end Examples

end TauCeti.groupCohomology
