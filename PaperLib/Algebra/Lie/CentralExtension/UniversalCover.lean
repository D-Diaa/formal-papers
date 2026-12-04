module

public import PaperLib.Algebra.Lie.CentralExtension.GarlandCover
public import TauCeti.Algebra.Lie.Sl2.Basic

import PaperLib.Algebra.Lie.Abelianization
import TauCeti.Algebra.Lie.Perfect
import TauCeti.LinearAlgebra.ExteriorPower.Square

/-!
# Garland's Universal Central Extension Theorem and Concrete Witnesses

This module proves Garland's universal central extension theorem
(`LieAlgebra.GarlandCover.isUniversalCentralExtension`) for perfect `R`-projective Lie algebras,
derives the exact perfectness characterization over fields
(`LieAlgebra.exists_isUniversalCentralExtension_iff_derivedSeries_eq_top`), and establishes
concrete `[Nontrivial R]` positive and negative homology/cover witnesses on `R × R` and
`LieAlgebra.SpecialLinear.sl (Fin 2) R`.

## Main declarations

* `LieAlgebra.GarlandCover.derivedSeries_one_eq_top`: perfectness of `GarlandCover R L` for perfect
  `L`.
* `LieAlgebra.GarlandCover.isUniversalCentralExtension`: Garland's universal central extension
  theorem for perfect `R`-projective Lie algebras across all universes.
* `LieAlgebra.exists_isUniversalCentralExtension_iff_derivedSeries_eq_top`: over a field `K`, a Lie
  algebra admits a universal central extension iff it is perfect.
* `LieAlgebra.jacobiRelator_eq_zero_of_isLieAbelian`,
  `LieAlgebra.jacobiSubmodule_eq_bot_of_isLieAbelian`,
  `LieAlgebra.exteriorBracket_eq_zero_of_isLieAbelian`, `LieAlgebra.secondHomologyProdEquiv`,
  `LieAlgebra.nontrivial_secondHomology_prod`, `LieAlgebra.isCentralExtension_fst_prod_self`,
  `LieAlgebra.not_isStemExtension_fst_prod_self`,
  `LieAlgebra.not_isUniversalCentralExtension_fst_prod_self`: abelian vanishing lemmas,
  nontriviality of `SecondHomology R (R × R)`, and `[Nontrivial R]` witness showing that
  `LieHom.fst : R × R →ₗ⁅R⁆ R` is a central extension that is neither stem nor universal.
* `LieAlgebra.SpecialLinear.jacobiSubmodule_sl_fin_two_eq_bot`,
  `LieAlgebra.SpecialLinear.garlandCoverSlFinTwoEquiv`,
  `LieAlgebra.SpecialLinear.subsingleton_secondHomology_sl_fin_two`,
  `LieAlgebra.SpecialLinear.isUniversalCentralExtension_id_sl_fin_two`,
  `LieAlgebra.SpecialLinear.not_isCentralExtension_fst_sl_fin_two_prod`: vanishing of
  `SecondHomology R (sl (Fin 2) R)`, self-universality of `sl (Fin 2) R` when `IsUnit (2 : R)`,
  and `[Nontrivial R]` witness showing that `LieHom.fst` on `sl (Fin 2) R × sl (Fin 2) R` is
  surjective but not a central extension.
-/

public section

universe w u uR uL

namespace LieAlgebra

private theorem alt_two_swap {R V N : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup N] [Module R N] (ω : V [⋀^Fin 2]→ₗ[R] N) (x y : V) : ω ![y, x] = -ω ![x, y] := by
  have h : ![y, x] = ![x, y] ∘ Equiv.swap 0 1 := by ext i; fin_cases i <;> rfl
  rw [h, AlternatingMap.map_swap _ _ (by decide)]

private theorem alt_two_zero_left {R V N : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup N] [Module R N] (ω : V [⋀^Fin 2]→ₗ[R] N) (y : V) : ω ![0, y] = 0 :=
  ω.map_coord_zero 0 rfl

section GarlandUCE

namespace GarlandCover

variable {R : Type uR} [CommRing R] {L : Type uL} [LieRing L] [LieAlgebra R L]

/-- When `L` is perfect, its Garland cover `GarlandCover R L` is also perfect. -/
theorem derivedSeries_one_eq_top (hL : derivedSeries R L 1 = ⊤) :
    derivedSeries R (GarlandCover R L) 1 = ⊤ := by
  have hproj_surj := proj_surjective_of_derivedSeries_eq_top R L hL
  rw [← LieSubmodule.toSubmodule_inj, LieSubmodule.top_toSubmodule, eq_top_iff]
  intro u _
  obtain ⟨w, rfl⟩ := mkQ_surjective R L u
  have hw : w ∈ (⊤ : Submodule R (⋀[R]^2 L)) := Submodule.mem_top
  rw [← exteriorPower.ιMulti_span] at hw
  induction hw using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨v, rfl⟩ := hx
    obtain ⟨u₀, hu₀⟩ := hproj_surj (v 0)
    obtain ⟨u₁, hu₁⟩ := hproj_surj (v 1)
    have hv_eq : v = ![projLinear R L u₀, projLinear R L u₁] := by
      ext i; fin_cases i
      · exact hu₀.symm.trans (proj_apply R L u₀)
      · exact hu₁.symm.trans (proj_apply R L u₁)
    rw [mkQ_ιMulti, hv_eq, ← bracket_def, LieSubmodule.mem_toSubmodule, derivedSeries_def,
      derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u₀) (LieSubmodule.mem_top u₁)
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem (hx Submodule.mem_top) (hy Submodule.mem_top)
  | smul r _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ r (hx Submodule.mem_top)

/-- Garland's universal central extension theorem: if `L` is a perfect `R`-Lie algebra that is
projective as an `R`-module, then `GarlandCover.proj R L` is a universal central extension of `L`
with respect to every universe `w`. -/
theorem isUniversalCentralExtension (hL : derivedSeries R L 1 = ⊤) [Module.Projective R L] :
    (proj R L).IsUniversalCentralExtension.{w} where
  toIsCentralExtension := isCentralExtension_proj R L hL
  existsUnique_lift {F _ _ q} hq := by
    obtain ⟨s, hs⟩ := Module.projective_lifting_property q.toLinearMap LinearMap.id hq.surjective
    have hqs : ∀ x : L, q (s x) = x := fun x ↦ LinearMap.congr_fun hs x
    let sAlt : L [⋀^Fin 2]→ₗ[R] F :=
      { toFun := fun v ↦ ⁅s (v 0), s (v 1)⁆
        map_update_add' := fun v i a b ↦ by fin_cases i <;> simp [add_lie, lie_add]
        map_update_smul' := fun v i r a ↦ by fin_cases i <;> simp [smul_lie, lie_smul]
        map_eq_zero_of_eq' := fun v i j hv hij ↦ by
          fin_cases i <;> fin_cases j <;>
            first | exact absurd rfl hij | (dsimp at hv; rw [hv, lie_self]) }
    let ψHat : ⋀[R]^2 L →ₗ[R] F := exteriorPower.alternatingMapLinearEquiv sAlt
    have hψHat_jac : jacobiSubmodule R L ≤ LinearMap.ker ψHat := by
      rw [jacobiSubmodule_le_iff]
      intro x y z
      refine LinearMap.mem_ker.mpr ?_
      simp only [ψHat, sAlt, jacobiRelator_def, map_add,
        exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, AlternatingMap.coe_mk,
        MultilinearMap.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hxy : ⁅s ⁅x, y⁆, s z⁆ = ⁅⁅s x, s y⁆, s z⁆ :=
        hq.lie_eq_of_apply_eq ((hqs ⁅x, y⁆).trans (by rw [q.map_lie, hqs, hqs])) rfl
      have hyz : ⁅s ⁅y, z⁆, s x⁆ = ⁅⁅s y, s z⁆, s x⁆ :=
        hq.lie_eq_of_apply_eq ((hqs ⁅y, z⁆).trans (by rw [q.map_lie, hqs, hqs])) rfl
      have hzx : ⁅s ⁅z, x⁆, s y⁆ = ⁅⁅s z, s x⁆, s y⁆ :=
        hq.lie_eq_of_apply_eq ((hqs ⁅z, x⁆).trans (by rw [q.map_lie, hqs, hqs])) rfl
      have h1 : ⁅⁅s y, s z⁆, s x⁆ = -⁅s x, ⁅s y, s z⁆⁆ := (lie_skew ⁅s y, s z⁆ (s x)).symm
      have h2 : ⁅⁅s z, s x⁆, s y⁆ = ⁅s y, ⁅s x, s z⁆⁆ := by
        rw [← lie_skew (s z) (s x), neg_lie, ← lie_skew ⁅s x, s z⁆ (s y), neg_neg]
      rw [hxy, hyz, hzx, lie_lie, h1, h2]
      abel
    let ψLin : GarlandCover R L →ₗ[R] F := liftQ R L ψHat hψHat_jac
    have hψLin_pair : ∀ x y : L, ψLin (pair R L ![x, y]) = ⁅s x, s y⁆ := fun x y ↦ by
      rw [← mkQ_ιMulti, liftQ_mkQ]; simp [ψHat, sAlt]
    have hqψ : q.toLinearMap.comp ψLin = projLinear R L :=
      linearMap_ext fun x y ↦ by simp [LinearMap.comp_apply, hψLin_pair, hqs]
    let ψ : GarlandCover R L →ₗ⁅R⁆ F :=
      { toLinearMap := ψLin
        map_lie' := fun {u w} ↦ by
          change ψLin ⁅u, w⁆ = ⁅ψLin u, ψLin w⁆
          rw [bracket_def, hψLin_pair]
          exact hq.lie_eq_of_apply_eq ((hqs _).trans (LinearMap.congr_fun hqψ u).symm)
            ((hqs _).trans (LinearMap.congr_fun hqψ w).symm) }
    have hcomp : q.comp ψ = proj R L :=
      LieHom.ext fun u ↦ (LinearMap.congr_fun hqψ u).trans (proj_apply R L u).symm
    exact ⟨ψ, hcomp, fun φ' hφ' ↦ LieHom.eq_of_comp_eq_of_ker_le_center φ' ψ q
      (derivedSeries_one_eq_top hL) hq.ker_le_center (hφ'.trans hcomp.symm)⟩

end GarlandCover

/-- Over a field `K : Type uR`, a `K`-Lie algebra `L : Type u` admits a universal central
extension in universe `max uR u` if and only if `L` is perfect (`derivedSeries K L 1 = ⊤`). -/
theorem exists_isUniversalCentralExtension_iff_derivedSeries_eq_top
    {K : Type uR} [Field K] {L : Type u} [LieRing L] [LieAlgebra K L] :
    (∃ (U : Type (max uR u)) (_ : LieRing U) (_ : LieAlgebra K U) (u : U →ₗ⁅K⁆ L),
      u.IsUniversalCentralExtension.{max u (max uR u)}) ↔ derivedSeries K L 1 = ⊤ :=
  ⟨fun ⟨_, _, _, _, hu⟩ ↦ hu.derivedSeries_target_eq_top,
    fun hL ↦ ⟨GarlandCover K L, inferInstance, inferInstance, GarlandCover.proj K L,
      GarlandCover.isUniversalCentralExtension hL⟩⟩

end GarlandUCE

section AbelianProdWitness

variable (R : Type uR) [CommRing R]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- On any abelian `R`-Lie algebra, every Jacobi relator vanishes identically. -/
@[simp, grind =]
theorem jacobiRelator_eq_zero_of_isLieAbelian {A : Type*} [LieRing A] [LieAlgebra R A]
    [IsLieAbelian A] (x y z : A) : jacobiRelator R x y z = 0 := by
  simp [jacobiRelator_def, trivial_lie_zero, alt_two_zero_left]

/-- On any abelian `R`-Lie algebra, `jacobiSubmodule R A = ⊥`. -/
@[simp, grind =]
theorem jacobiSubmodule_eq_bot_of_isLieAbelian (A : Type*) [LieRing A] [LieAlgebra R A]
    [IsLieAbelian A] : jacobiSubmodule R A = ⊥ :=
  (jacobiSubmodule_eq_bot_iff R A).mpr (jacobiRelator_eq_zero_of_isLieAbelian R)

/-- On any abelian `R`-Lie algebra, `exteriorBracket R A = 0`. -/
@[simp, grind =]
theorem exteriorBracket_eq_zero_of_isLieAbelian (A : Type*) [LieRing A] [LieAlgebra R A]
    [IsLieAbelian A] : exteriorBracket R A = 0 :=
  exteriorPower.linearMap_ext <| AlternatingMap.ext fun v ↦ by simp [trivial_lie_zero]

private noncomputable def prodFinTwoBasis : Module.Basis (Fin 2) R (R × R) :=
  Module.Basis.ofEquivFun
    { toFun := fun p ↦ ![p.1, p.2], invFun := fun f ↦ (f 0, f 1)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun f ↦ by ext i; fin_cases i <;> rfl }

private def detAlternating : (R × R) [⋀^Fin 2]→ₗ[R] R where
  toFun v := (v 0).1 * (v 1).2 - (v 0).2 * (v 1).1
  map_update_add' v i a b := by fin_cases i <;> (simp; ring)
  map_update_smul' v i r a := by fin_cases i <;> (simp; ring)
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (dsimp at hv; rw [hv]; ring)

private noncomputable def exteriorSquareProdEquiv : ⋀[R]^2 (R × R) ≃ₗ[R] R :=
  LinearEquiv.ofLinearMap (exteriorPower.alternatingMapLinearEquiv (detAlternating R))
    (LinearMap.toSpanSingleton R _ (exteriorPower.ιMulti R 2 ![(1, 0), (0, 1)]))
    (LinearMap.ext_ring <| by simp [detAlternating])
    (exteriorPower.linearMap_ext <| (prodFinTwoBasis R).ext_alternating fun v hv ↦ by
      have hv01 : v 0 ≠ v 1 := hv.ne (by decide : (0 : Fin 2) ≠ 1)
      have hv_eq : (fun k ↦ prodFinTwoBasis R (v k)) =
          ![prodFinTwoBasis R (v 0), prodFinTwoBasis R (v 1)] := by ext k <;> fin_cases k <;> rfl
      have hb0 : prodFinTwoBasis R 0 = (1, 0) := by
        simp [prodFinTwoBasis, Module.Basis.coe_ofEquivFun]
      have hb1 : prodFinTwoBasis R 1 = (0, 1) := by
        simp [prodFinTwoBasis, Module.Basis.coe_ofEquivFun]
      have hcases : ∀ m : Fin 2, m = 0 ∨ m = 1 := by decide
      rw [hv_eq]
      rcases hcases (v 0) with h0 | h0 <;> rcases hcases (v 1) with h1 | h1
      all_goals rw [h0, h1]
      all_goals try exact absurd (h0.trans h1.symm) hv01
      · simp [hb0, hb1, detAlternating]
      · simp only [hb0, hb1, LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
          LinearMap.id_apply, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, detAlternating,
          AlternatingMap.coe_mk, MultilinearMap.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, zero_mul, mul_one, zero_sub, LinearMap.toSpanSingleton_apply,
          neg_one_smul]
        exact (alt_two_swap (exteriorPower.ιMulti R 2) ((1 : R), (0 : R)) (0, 1)).symm)

/-- The second Lie algebra homology `SecondHomology R (R × R)` of the `2`-dimensional abelian
`R`-Lie algebra `R × R` is canonically `R`-linearly isomorphic to `R`. -/
noncomputable def secondHomologyProdEquiv : SecondHomology R (R × R) ≃ₗ[R] R := by
  have hproj0 : GarlandCover.proj R (R × R) = 0 :=
    LieHom.ext fun u ↦ LinearMap.congr_fun
      (GarlandCover.linearMap_ext fun x y ↦ by simp [trivial_lie_zero]) u
  have hker_top : SecondHomology R (R × R) = ⊤ :=
    eq_top_iff.mpr fun u _ ↦ by simp [LieHom.mem_ker, hproj0]
  have hmkQ_bij : Function.Bijective (GarlandCover.mkQ R (R × R)) :=
    ⟨LinearMap.ker_eq_bot.mp (by
      rw [GarlandCover.ker_mkQ, jacobiSubmodule_eq_bot_of_isLieAbelian R (R × R)]),
      GarlandCover.mkQ_surjective R (R × R)⟩
  have htop_bij : Function.Bijective (LieSubmodule.incl (SecondHomology R (R × R))).toLinearMap :=
    ⟨Subtype.val_injective, fun u ↦ ⟨⟨u, hker_top ▸ LieSubmodule.mem_top u⟩, rfl⟩⟩
  exact (LinearEquiv.ofBijective _ htop_bij).trans
    ((LinearEquiv.ofBijective (GarlandCover.mkQ R (R × R)) hmkQ_bij).symm.trans
      (exteriorSquareProdEquiv R))

/-- Over any nontrivial commutative ring `R`, `SecondHomology R (R × R)` is nontrivial. -/
instance nontrivial_secondHomology_prod [Nontrivial R] :
    Nontrivial (SecondHomology R (R × R)) :=
  (secondHomologyProdEquiv R).toEquiv.nontrivial

/-- The first projection `LieHom.fst R R R : R × R →ₗ⁅R⁆ R` on the abelian `R`-Lie algebra `R × R`
is a central extension. -/
theorem isCentralExtension_fst_prod_self : (LieHom.fst R R R).IsCentralExtension where
  surjective x := ⟨(x, 0), rfl⟩
  ker_le_center p _ := (LieModule.mem_maxTrivSubmodule R (R × R) (R × R) p).mpr fun q ↦
    trivial_lie_zero _ _ q p

/-- Over any nontrivial commutative ring `R`, `LieHom.fst R R R : R × R →ₗ⁅R⁆ R` is a central
extension that is not a stem extension, because `(0, 1)` lies in its kernel while
`derivedSeries R (R × R) 1 = ⊥`. -/
theorem not_isStemExtension_fst_prod_self [Nontrivial R] :
    ¬ (LieHom.fst R R R).IsStemExtension := by
  intro hstem
  have hker : ((0 : R), (1 : R)) ∈ (LieHom.fst R R R).ker := by simp [LieHom.mem_ker]
  have hmem : ((0 : R), (1 : R)) ∈ derivedSeries R (R × R) 1 := hstem.ker_le_derived hker
  have hbot : derivedSeries R (R × R) 1 = ⊥ := by
    rw [derivedSeries_def, ← abelian_iff_derived_one_eq_bot,
      lie_abelian_iff_equiv_lie_abelian LieIdeal.topEquiv]
    infer_instance
  rw [hbot, LieSubmodule.mem_bot] at hmem
  exact one_ne_zero (congrArg Prod.snd hmem)

/-- Over any nontrivial commutative ring `R`, `LieHom.fst R R R : R × R →ₗ⁅R⁆ R` is not a universal
central extension in universe `uR`. -/
theorem not_isUniversalCentralExtension_fst_prod_self [Nontrivial R] :
    ¬ (LieHom.fst R R R).IsUniversalCentralExtension.{uR} := fun hu ↦
  not_isStemExtension_fst_prod_self R hu.isStemExtension

end AbelianProdWitness

section Sl2CoverWitness

private noncomputable def wedgeTwo (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    L →ₗ[R] L →ₗ[R] ⋀[R]^2 L :=
  (exteriorPower.ιMulti R 2).toMultilinearMap.toBilinMap

@[simp]
private theorem wedgeTwo_apply {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (x y : L) :
    wedgeTwo R L x y = exteriorPower.ιMulti R 2 ![x, y] :=
  MultilinearMap.toBilinMap_apply _ x y

private theorem exteriorBracket_wedgeTwo {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (x y : L) : exteriorBracket R L (wedgeTwo R L x y) = ⁅x, y⁆ := by simp

private theorem wedgeTwo_self {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (x : L) :
    wedgeTwo R L x x = 0 := (exteriorPower.ιMulti R 2).isAlt_toBilinMap x

private theorem wedgeTwo_swap {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (x y : L) :
    wedgeTwo R L y x = -wedgeTwo R L x y :=
  ((exteriorPower.ιMulti R 2).isAlt_toBilinMap.neg x y).symm

private noncomputable def jacobiTrilinear (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    L →ₗ[R] L →ₗ[R] L →ₗ[R] ⋀[R]^2 L where
  toFun x :=
    LinearMap.mk₂ R
      (fun y z ↦ wedgeTwo R L ⁅x, y⁆ z + wedgeTwo R L ⁅y, z⁆ x + wedgeTwo R L ⁅z, x⁆ y)
      (fun _ _ _ ↦ by simp only [lie_add, add_lie, map_add, LinearMap.add_apply]; abel)
      (fun _ _ _ ↦ by simp only [lie_smul, smul_lie, map_smul, LinearMap.smul_apply, smul_add])
      (fun _ _ _ ↦ by simp only [lie_add, add_lie, map_add, LinearMap.add_apply]; abel)
      (fun _ _ _ ↦ by simp only [lie_smul, smul_lie, map_smul, LinearMap.smul_apply, smul_add])
  map_add' _ _ := LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by
    simp only [LinearMap.add_apply, LinearMap.mk₂_apply, add_lie, lie_add, map_add]
    abel
  map_smul' _ _ := by
    ext y z
    simp only [LinearMap.mk₂_apply, smul_lie, lie_smul, map_smul, LinearMap.smul_apply,
      RingHom.id_apply, smul_add]

@[simp]
private theorem jacobiTrilinear_apply {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (x y z : L) : jacobiTrilinear R L x y z = jacobiRelator R x y z := by
  simp [jacobiTrilinear, jacobiRelator_def]

private theorem jacobiRelator_self_left {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (x z : L) : jacobiRelator R x x z = 0 := by
  simp only [jacobiRelator_def, ← wedgeTwo_apply, lie_self, map_zero, LinearMap.zero_apply,
    zero_add]
  rw [← lie_skew z x, map_neg, LinearMap.neg_apply, add_neg_cancel]

private theorem jacobiRelator_cyclic {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (x y z : L) : jacobiRelator R x y z = jacobiRelator R y z x := by
  simp only [jacobiRelator_def]; abel

private theorem jacobiRelator_swap_left {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (x y z : L) : jacobiRelator R y x z = -jacobiRelator R x y z := by
  have h := jacobiRelator_self_left (R := R) (x + y) z
  rw [← jacobiTrilinear_apply] at h
  simp only [map_add, LinearMap.add_apply, jacobiTrilinear_apply, jacobiRelator_self_left,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem jacobiRelator_eq_zero_of_sl2Basis {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (b : Module.Basis (Fin 3) R L) (hb_ef : ⁅b 0, b 1⁆ = b 2)
    (hb_he : ⁅b 2, b 0⁆ = (2 : R) • b 0) (hb_hf : ⁅b 2, b 1⁆ = -((2 : R) • b 1)) (x y z : L) :
    jacobiRelator R x y z = 0 := by
  have h012 : jacobiRelator R (b 0) (b 1) (b 2) = 0 := by
    have h12 : ⁅b 1, b 2⁆ = (2 : R) • b 1 := by rw [← lie_skew (b 1) (b 2), hb_hf, neg_neg]
    simp only [jacobiRelator_def, ← wedgeTwo_apply, hb_ef, hb_he, h12, wedgeTwo_self, zero_add,
      map_smul, LinearMap.smul_apply]
    rw [wedgeTwo_swap (b 0) (b 1), smul_neg, neg_add_cancel]
  have h102 : jacobiRelator R (b 1) (b 0) (b 2) = 0 := by
    rw [jacobiRelator_swap_left, h012, neg_zero]
  have hb : ∀ i j k : Fin 3, jacobiRelator R (b i) (b j) (b k) = 0 := fun i j k ↦ by
    by_cases hij : i = j
    · subst hij; exact jacobiRelator_self_left _ _
    by_cases hjk : j = k
    · subst hjk; rw [jacobiRelator_cyclic]; exact jacobiRelator_self_left _ _
    by_cases hik : i = k
    · subst hik; rw [jacobiRelator_cyclic, jacobiRelator_cyclic]; exact jacobiRelator_self_left _ _
    have hcases : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2 := by decide
    rcases hcases i with rfl | rfl | rfl <;> rcases hcases j with rfl | rfl | rfl <;>
    rcases hcases k with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hij | exact absurd rfl hjk | exact absurd rfl hik | exact h012 | exact h102
      | (rw [jacobiRelator_cyclic]; first | exact h012 | exact h102)
      | (rw [jacobiRelator_cyclic, jacobiRelator_cyclic]; first | exact h012 | exact h102)
  have hzero : jacobiTrilinear R L = 0 :=
    b.ext fun i ↦ b.ext fun j ↦ b.ext fun k ↦ by simpa using hb i j k
  simpa using congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe
    (congrFun (congrArg DFunLike.coe hzero) x)) y)) z

private noncomputable def exteriorBracketEquivOfSl2Basis {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (b : Module.Basis (Fin 3) R L) (hb_ef : ⁅b 0, b 1⁆ = b 2)
    (hb_he : ⁅b 2, b 0⁆ = (2 : R) • b 0) (hb_hf : ⁅b 2, b 1⁆ = -((2 : R) • b 1))
    (h2 : IsUnit (2 : R)) : ⋀[R]^2 L ≃ₗ[R] L := by
  let u := h2.unit
  have hu : (u : R) = 2 := IsUnit.unit_spec h2
  let v0 : ⋀[R]^2 L := (↑u⁻¹ : R) • wedgeTwo R L (b 2) (b 0)
  let v1 : ⋀[R]^2 L := -(↑u⁻¹ : R) • wedgeTwo R L (b 2) (b 1)
  let v2 : ⋀[R]^2 L := wedgeTwo R L (b 0) (b 1)
  let inv : L →ₗ[R] ⋀[R]^2 L := b.constr R ![v0, v1, v2]
  have hinv0 : inv (b 0) = v0 := by simp [inv]
  have hinv1 : inv (b 1) = v1 := by simp [inv]
  have hinv2 : inv (b 2) = v2 := by simp [inv]
  have hb20 : ⁅b 2, b 0⁆ = (u : R) • b 0 := hu.symm ▸ hb_he
  have hb21 : ⁅b 2, b 1⁆ = -((u : R) • b 1) := hu.symm ▸ hb_hf
  have hb02 : ⁅b 0, b 2⁆ = -((u : R) • b 0) := by rw [← lie_skew (b 0) (b 2), hb20]
  have hb10 : ⁅b 1, b 0⁆ = -b 2 := by rw [← lie_skew (b 1) (b 0), hb_ef]
  have hb12 : ⁅b 1, b 2⁆ = (u : R) • b 1 := by rw [← lie_skew (b 1) (b 2), hb21, neg_neg]
  have hcases : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2 := by decide
  refine LinearEquiv.ofLinearMap (exteriorBracket R L) inv (b.ext fun i ↦ ?_) ?_
  · rcases hcases i with rfl | rfl | rfl <;>
      simp [LinearMap.comp_apply, hinv0, hinv1, hinv2, v0, v1, v2, hb20, hb21, hb_ef, smul_smul]
  · refine exteriorPower.linearMap_ext <| b.ext_alternating fun p hp ↦ ?_
    have hp01 : p 0 ≠ p 1 := hp.ne (by decide)
    have hp_eq : (fun k ↦ b (p k)) = ![b (p 0), b (p 1)] := by ext k; fin_cases k <;> rfl
    rw [hp_eq]
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.id_apply,
      ← wedgeTwo_apply, exteriorBracket_wedgeTwo]
    rcases hcases (p 0) with h0 | h0 | h0 <;> rcases hcases (p 1) with h1 | h1 | h1
    all_goals rw [h0, h1]
    all_goals try exact absurd (h0.trans h1.symm) hp01
    · rw [hb_ef, hinv2]
    · rw [hb02, map_neg, map_smul, hinv0]; simp [v0, smul_smul, wedgeTwo_swap (b 2) (b 0)]
    · rw [hb10, map_neg, hinv2]; simp [v2, wedgeTwo_swap (b 0) (b 1)]
    · rw [hb12, map_smul, hinv1]; simp [v1, smul_smul, wedgeTwo_swap (b 2) (b 1)]
    · rw [hb20, map_smul, hinv0]; simp [v0, smul_smul]
    · rw [hb21, map_neg, map_smul, hinv1]; simp [v1, smul_smul]

namespace SpecialLinear

variable {R : Type uR} [CommRing R]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Over any commutative ring `R`, `jacobiSubmodule R (sl (Fin 2) R) = ⊥`. -/
@[simp, grind =]
theorem jacobiSubmodule_sl_fin_two_eq_bot : jacobiSubmodule R (sl (Fin 2) R) = ⊥ :=
  (jacobiSubmodule_eq_bot_iff R (sl (Fin 2) R)).mpr <|
    jacobiRelator_eq_zero_of_sl2Basis (TauCeti.slFinTwoBasis R)
      (TauCeti.lie_slFinTwoBasis_zero_one R) (TauCeti.lie_slFinTwoBasis_two_zero R)
      (TauCeti.lie_slFinTwoBasis_two_one R)

/-- When `2` is a unit in `R`, `GarlandCover.proj R (sl (Fin 2) R)` is bijective, inducing a
canonical `R`-Lie algebra isomorphism `GarlandCover R (sl (Fin 2) R) ≃ₗ⁅R⁆ sl (Fin 2) R`. -/
noncomputable def garlandCoverSlFinTwoEquiv (h2 : IsUnit (2 : R)) :
    GarlandCover R (sl (Fin 2) R) ≃ₗ⁅R⁆ sl (Fin 2) R := by
  have hmkQ_bij : Function.Bijective (GarlandCover.mkQ R (sl (Fin 2) R)) :=
    ⟨LinearMap.ker_eq_bot.mp (by rw [GarlandCover.ker_mkQ, jacobiSubmodule_sl_fin_two_eq_bot]),
      GarlandCover.mkQ_surjective R (sl (Fin 2) R)⟩
  let eBracket := exteriorBracketEquivOfSl2Basis (TauCeti.slFinTwoBasis R)
    (TauCeti.lie_slFinTwoBasis_zero_one R) (TauCeti.lie_slFinTwoBasis_two_zero R)
    (TauCeti.lie_slFinTwoBasis_two_one R) h2
  refine LieEquiv.ofBijective (GarlandCover.proj R (sl (Fin 2) R)) ⟨fun u₁ u₂ hu ↦ ?_,
    GarlandCover.proj_surjective_of_derivedSeries_eq_top R (sl (Fin 2) R)
      (derivedSeries_sl_fin_two_eq_top h2)⟩
  obtain ⟨w₁, rfl⟩ := hmkQ_bij.2 u₁
  obtain ⟨w₂, rfl⟩ := hmkQ_bij.2 u₂
  rw [GarlandCover.proj_apply, GarlandCover.proj_apply, GarlandCover.projLinear_mkQ,
    GarlandCover.projLinear_mkQ] at hu
  exact congrArg _ (eBracket.injective hu)

/-- When `2` is a unit in `R`, `SecondHomology R (sl (Fin 2) R)` is subsingleton. -/
theorem subsingleton_secondHomology_sl_fin_two (h2 : IsUnit (2 : R)) :
    Subsingleton (SecondHomology R (sl (Fin 2) R)) := by
  have hbot : (GarlandCover.proj R (sl (Fin 2) R)).ker = ⊥ :=
    (LieHom.ker_eq_bot _).mpr (garlandCoverSlFinTwoEquiv h2).injective
  change Subsingleton ↥(GarlandCover.proj R (sl (Fin 2) R)).ker
  rw [hbot]
  infer_instance

/-- When `2` is a unit in `R`, `LieHom.id : sl (Fin 2) R →ₗ⁅R⁆ sl (Fin 2) R` is a universal
central extension in every universe `w`. -/
theorem isUniversalCentralExtension_id_sl_fin_two (h2 : IsUnit (2 : R)) :
    (LieHom.id : sl (Fin 2) R →ₗ⁅R⁆ sl (Fin 2) R).IsUniversalCentralExtension.{w} := by
  have : Module.Projective R (sl (Fin 2) R) :=
    Module.Projective.of_basis (TauCeti.slFinTwoBasis R)
  have hu : (GarlandCover.proj R (sl (Fin 2) R)).IsUniversalCentralExtension.{w} :=
    GarlandCover.isUniversalCentralExtension (derivedSeries_sl_fin_two_eq_top h2)
  let e := garlandCoverSlFinTwoEquiv h2
  have he_proj : ∀ u, e u = GarlandCover.proj R (sl (Fin 2) R) u := fun _ ↦ rfl
  refine ⟨⟨Function.surjective_id, fun x hx ↦ ?_⟩, fun {F _ _ q} hq ↦ ?_⟩
  · have hx0 : x = 0 := hx; rw [hx0]; exact zero_mem _
  · obtain ⟨ψ, hψ, hψ_uniq⟩ := hu.existsUnique_lift hq
    refine ⟨ψ.comp e.symm.toLieHom, LieHom.ext fun x ↦ ?_, fun φ hφ ↦ ?_⟩
    · exact (DFunLike.congr_fun hψ (e.symm x)).trans ((he_proj _).symm.trans (e.apply_symm_apply x))
    · have heq := hψ_uniq (φ.comp e.toLieHom)
        (LieHom.ext fun u ↦ (DFunLike.congr_fun hφ (e u)).trans (he_proj u))
      exact LieHom.ext fun x ↦ by simpa using DFunLike.congr_fun heq (e.symm x)

/-- Over any nontrivial commutative ring `R`, the surjective projection
`LieHom.fst R (sl (Fin 2) R) (sl (Fin 2) R)` is not a central extension, because the second factor
contains non-central elements (`⁅e, f⁆ = h ≠ 0`). -/
theorem not_isCentralExtension_fst_sl_fin_two_prod [Nontrivial R] :
    ¬ (LieHom.fst R (sl (Fin 2) R) (sl (Fin 2) R)).IsCentralExtension := by
  intro hcent
  let e : sl (Fin 2) R := TauCeti.slFinTwoBasis R 0
  let f : sl (Fin 2) R := TauCeti.slFinTwoBasis R 1
  have hf_ker : ((0 : sl (Fin 2) R), f) ∈ (LieHom.fst R (sl (Fin 2) R) (sl (Fin 2) R)).ker := by
    simp [LieHom.mem_ker]
  have hzero : ⁅((0 : sl (Fin 2) R), e), ((0 : sl (Fin 2) R), f)⁆ = 0 :=
    (LieModule.mem_maxTrivSubmodule R _ _ _).mp (hcent.ker_le_center hf_ker) (0, e)
  have hef : ⁅e, f⁆ = 0 := congrArg Prod.snd hzero
  rw [TauCeti.lie_slFinTwoBasis_zero_one R] at hef
  have h00 : ((TauCeti.slFinTwoBasis R 2 : sl (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 0 = 0 := by
    rw [hef]; rfl
  simp [TauCeti.slFinTwoBasis_two] at h00

end SpecialLinear

end Sl2CoverWitness

end LieAlgebra
