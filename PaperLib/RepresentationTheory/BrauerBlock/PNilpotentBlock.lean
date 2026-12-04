module

public import PaperLib.GroupTheory.Finite.UpperPSeries
public import PaperLib.RepresentationTheory.BrauerBlock.PNilpotentClifford

import PaperLib.RepresentationTheory.BrauerBlock.SchurSplit
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import TauCeti.Algebra.MonoidAlgebra.Basis
import TauCeti.RepresentationTheory.CharacterTable.Degree
import TauCeti.RepresentationTheory.CharacterTable.IdempotentDecomposition
import TauCeti.RepresentationTheory.CharacterTable.IsotypicProjection
import TauCeti.RingTheory.Semisimple.PrimitiveIdempotent

/-!
# Blocks and Projective Cover Dimensions of Finite $p$-Nilpotent Groups

Let $F$ be an algebraically closed field of prime characteristic $p$, and let $N$ be a finite group
with a normal $p'$-subgroup $K_0 \trianglelefteq N$ such that $N / K_0$ is a $p$-group (in
particular, any finite $p$-nilpotent group via $K_0 = O_{p'}(N)$). Building on the Clifford and
orbit-idempotent classification in `PNilpotentClifford`, this module proves that the defect groups
of `orbitBlockIdempotent U` are the Sylow $p$-subgroups of $I_N(U)$, establishes the block and
projective cover decompositions and dimension formulas $\dim_F(b F[N]) = |D| \cdot (\dim_F W)^2$
and $\dim_F(P_W) = |D| \cdot \dim_F(W)$, specializes all results to `Group.IsPNilpotent`, and
provides a separation witness on $\mathrm{Sym}(3)$ over $\overline{\mathbb{F}}_2$.

## Main declarations

* `MonoidAlgebra.isDefectGroup_orbitBlockIdempotent_sylow`: Sylow $p$-subgroups of $I_N(U)$ are
  defect groups of `orbitBlockIdempotent U`.
* `MonoidAlgebra.nonempty_linearEquiv_span_singleton_pi_projectiveCover`,
  `MonoidAlgebra.finrank_span_singleton_eq_card_defectGroup_mul_sq`,
  `MonoidAlgebra.finrank_projectiveCover_eq_card_defectGroup_mul_finrank`: block decomposition into
  projective covers and $F$-dimension formulas for blocks and projective covers.
* `MonoidAlgebra.instNeZeroNatCardPiCoreCompl`,
  `MonoidAlgebra.exists_eq_orbitBlockIdempotent_of_isPNilpotent`,
  `MonoidAlgebra.nonempty_linearEquiv_of_isPNilpotent`,
  `MonoidAlgebra.finrank_span_singleton_eq_of_isPNilpotent`,
  `MonoidAlgebra.finrank_projectiveCover_eq_of_isPNilpotent`,
  `MonoidAlgebra.nonempty_linearEquiv_span_singleton_pi_of_isPNilpotent`: specializations to
  `Group.IsPNilpotent` via $K_0 = O_{p'}(N)$.
* `MonoidAlgebra.principal_and_defect_zero_blocks_perm_fin_three`: `[Nontrivial]` separation witness
  on $\mathrm{Sym}(3)$ over $\overline{\mathbb{F}}_2$.
-/

public section

open CategoryTheory
open Representation (asModule asModuleEquiv asAlgebraHom IsIrreducible)
open scoped MonoidAlgebra MonoidAlgebra.Conj Pointwise

universe u v w w'

namespace MonoidAlgebra

/-! ### 1. Sylow Defect Groups, Block & Projective Cover Dimensions, and $p$-Nilpotent Groups -/

section DefectAndDimensions

private theorem isProjectiveCover_pi {R P W : Type*} [Ring R] [AddCommGroup P] [Module R P]
    [AddCommGroup W] [Module R W] {f : P →ₗ[R] W} (hf : TauCeti.IsProjectiveCover f) (n : ℕ) :
    TauCeti.IsProjectiveCover (LinearMap.piMap fun _ : Fin n ↦ f) := by
  have := hf.projective
  have : Module.Projective R (Fin n → P) := Module.Projective.of_equiv
    (DFinsupp.linearEquivFunOnFintype (R := R) (ι := Fin n) (M := fun _ ↦ P))
  refine ⟨inferInstance, fun y ↦ ⟨fun i ↦ (hf.surjective (y i)).choose,
    funext fun i ↦ (hf.surjective (y i)).choose_spec⟩, ?_⟩
  have hsup : TauCeti.IsSuperfluous
      (Finset.univ.sup fun i : Fin n ↦ (LinearMap.ker f).map (LinearMap.single R (fun _ ↦ P) i)) :=
    Finset.sup_induction TauCeti.isSuperfluous_bot (fun _ ha _ hb ↦ ha.sup hb) fun i _ ↦
      hf.isSuperfluous_ker.map _
  refine hsup.mono fun g hg ↦ ?_
  rw [← Finset.univ_sum_single g]
  exact Submodule.sum_mem _ fun i _ ↦ (Finset.le_sup
    (f := fun j : Fin n ↦ (LinearMap.ker f).map (LinearMap.single R (fun _ ↦ P) j))
    (Finset.mem_univ i)) ⟨g i, congrFun (LinearMap.mem_ker.mp hg) i, rfl⟩

private theorem nonempty_linearEquiv_span_pi_and_finrank {F : Type u} {G : Type v}
    [Field F] [IsAlgClosed F] [Group G] [Finite G] {b : F[G]}
    (hb : b ∈ TauCeti.centralIdempotents F[G])
    (W : Type w) [AddCommGroup W] [Module F W] [Module F[G] W] [IsScalarTower F F[G] W]
    [IsSimpleModule F[G] W] (hW : BelongsToBlock b W)
    (huni : ∀ (S : Type (max u v)) [AddCommGroup S] [Module F S] [Module F[G] S]
      [IsScalarTower F F[G] S] [IsSimpleModule F[G] S],
      BelongsToBlock b S → Nonempty (S ≃ₗ[F[G]] W))
    {P : Type w'} [AddCommGroup P] [Module F P] [Module F[G] P] [IsScalarTower F F[G] P]
    {f : P →ₗ[F[G]] W} (hf : TauCeti.IsProjectiveCover f) :
    Nonempty ((Ideal.span ({b} : Set F[G]) : Type (max u v)) ≃ₗ[F[G]]
      (Fin (Module.finrank F W) → P)) ∧
      Module.finrank F (Ideal.span ({b} : Set F[G])) =
        Module.finrank F W * Module.finrank F P := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Module.Finite F F[G] := .of_basis (basis G F)
  have : IsArtinianRing F[G] := IsArtinianRing.of_finite F F[G]
  have : FiniteDimensional F W :=
    Algebra.IsSchurSplit.finiteDimensional_of_isSimpleModule (k := F) (A := F[G]) W
  let B := Ideal.span ({b} : Set F[G])
  have hb_idem := TauCeti.isIdempotentElem_of_mem_centralIdempotents hb
  have hB_mul (x : B) : x.1 * b = x.1 :=
    (TauCeti.mem_span_singleton_iff_mul_eq_self hb_idem).mp x.2
  have : Module.Projective F[G] B := Module.Projective.of_split B.subtype
    { toFun x := ⟨x * b, Submodule.smul_mem _ x (Ideal.mem_span_singleton_self b)⟩
      map_add' x y := Subtype.ext (add_mul x y b), map_smul' a x := Subtype.ext (mul_assoc a x b) }
    (LinearMap.ext fun x ↦ Subtype.ext (hB_mul x))
  let N_rad := Ring.jacobson F[G] • (⊤ : Submodule F[G] B)
  let H := B ⧸ N_rad
  have hπ : TauCeti.IsProjectiveCover N_rad.mkQ :=
    TauCeti.isProjectiveCover_mkQ_smul_top_of_isNilpotent IsSemiprimaryRing.isNilpotent
  have : IsSemisimpleModule F[G] H := TauCeti.isSemisimpleModule_quotient_jacobson_smul_top F[G] B
  have : FiniteDimensional F H := Module.Finite.of_surjective (N_rad.mkQ.restrictScalars F)
    N_rad.mkQ_surjective
  have : Module.Finite F[G] H := Module.Finite.of_restrictScalars_finite F F[G] H
  have hH_blk : BelongsToBlock b H := belongsToBlock_iff.mpr fun q ↦
    Submodule.Quotient.induction_on N_rad q fun x ↦ by
      rw [← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext
      change b * x.1 = x.1; rw [TauCeti.mul_comm_of_mem_centralIdempotents hb x.1, hB_mul x]
  have hH_iso : IsIsotypicOfType F[G] H W := fun S _ ↦
    huni S (belongsToBlock_iff.mpr fun s ↦ Subtype.ext (belongsToBlock_iff.mp hH_blk s.1))
  obtain ⟨m, ⟨eHW⟩⟩ := hH_iso.linearEquiv_fun
  have hhom_B : Module.finrank F (B →ₗ[F[G]] W) = Module.finrank F W :=
    ({ toFun := fun φ ↦ φ ⟨b, Ideal.mem_span_singleton_self b⟩, map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl
       invFun := fun w ↦ { toFun x := x.1 • w, map_add' x y := add_smul x.1 y.1 w
                           map_smul' a x := mul_smul a x.1 w }
       left_inv := fun φ ↦ LinearMap.ext fun x ↦ by
         change x.1 • φ ⟨b, _⟩ = φ x; rw [← φ.map_smul]; congr 1; exact Subtype.ext (hB_mul x)
       right_inv := fun w ↦ belongsToBlock_iff.mp hW w } : (B →ₗ[F[G]] W) ≃ₗ[F] W).finrank_eq
  have hend1 : Module.finrank F (W →ₗ[F[G]] W) = 1 := by
    rw [(TauCeti.endAlgEquivSelfOfIsSimpleModule (k := F) (A := F[G])
      (S := W)).toLinearEquiv.finrank_eq, Module.finrank_self]
  let eqvPi : ((Fin m → W) →ₗ[F[G]] W) ≃ₗ[F] (Fin m → (W →ₗ[F[G]] W)) :=
    { toFun φ i := φ ∘ₗ LinearMap.single F[G] (fun _ ↦ W) i
      map_add' _ _ := rfl, map_smul' _ _ := rfl
      invFun ψ := ∑ i : Fin m, (ψ i) ∘ₗ LinearMap.proj i
      left_inv φ := LinearMap.ext fun x ↦ by
        rw [LinearMap.sum_apply]; simp only [LinearMap.comp_apply]
        rw [← map_sum]; congr 1; exact Finset.univ_sum_single x
      right_inv ψ := funext fun i ↦ LinearMap.ext fun w ↦ by
        rw [LinearMap.comp_apply, LinearMap.sum_apply, Finset.sum_eq_single i
          (fun j _ hj ↦ by rw [LinearMap.comp_apply, LinearMap.single_apply,
            LinearMap.proj_apply, Pi.single_eq_of_ne hj, map_zero])
          (fun h ↦ (h (Finset.mem_univ i)).elim)]
        simp }
  have hm_eq : m = Module.finrank F W := by
    have hpi : Module.finrank F ((Fin m → W) →ₗ[F[G]] W) = m := by
      rw [eqvPi.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, hend1,
        smul_eq_mul, mul_one]
    rw [← hpi, ← (LinearEquiv.congrLeft W F eHW).finrank_eq,
      (hπ.homEquivOfIsSemisimpleModule F (T := W)).finrank_eq, hhom_B]
  subst hm_eq
  have hf_H : TauCeti.IsProjectiveCover
      (eHW.symm.toLinearMap ∘ₗ LinearMap.piMap fun _ : Fin (Module.finrank F W) ↦ f) :=
    (isProjectiveCover_pi hf _).comp eHW.symm.surjective
      (by rw [LinearEquiv.ker]; exact TauCeti.isSuperfluous_bot)
  obtain ⟨eBP, -⟩ := hπ.exists_linearEquiv hf_H
  have : Module.Finite F[G] B := Module.Finite.of_restrictScalars_finite F F[G] B
  have : FiniteDimensional F (Fin (Module.finrank F W) → P) :=
    Module.Finite.equiv (eBP.restrictScalars F)
  have : FiniteDimensional F P := by
    have := IsSimpleModule.nontrivial F[G] W
    have hpos : 0 < Module.finrank F W := Module.finrank_pos
    exact Module.Finite.of_surjective (LinearMap.proj (⟨0, hpos⟩ : Fin (Module.finrank F W)))
      fun p ↦ ⟨fun _ ↦ p, rfl⟩
  refine ⟨⟨eBP⟩, ?_⟩
  rw [(eBP.restrictScalars F).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_fin, smul_eq_mul]

private theorem finrank_span_primitiveCentralIdempotent {F : Type u} {K₀ : Type v}
    [Field F] [IsAlgClosed F] [Group K₀] [Finite K₀] [NeZero (Nat.card K₀ : F)]
    (U : FDRep F K₀) [Simple U] :
    (let _ : Fintype K₀ := Fintype.ofFinite K₀
     let _ : Invertible (Nat.card K₀ : F) := invertibleOfNonzero (NeZero.ne _)
     have : IsIrreducible U.ρ := FDRep.isIrreducible_of_simple U
     Module.finrank F
       (Ideal.span ({TauCeti.Representation.primitiveCentralIdempotent U.ρ} : Set F[K₀]))) =
      (Module.finrank F U) ^ 2 := by
  classical
  dsimp only
  let _ : Fintype K₀ := Fintype.ofFinite K₀
  let _ : Invertible (Nat.card K₀ : F) := invertibleOfNonzero (NeZero.ne _)
  let _ : Module.Finite F F[K₀] := .of_basis (basis K₀ F)
  have hU_irr : IsIrreducible U.ρ := FDRep.isIrreducible_of_simple U
  let e₀ := TauCeti.Representation.primitiveCentralIdempotent U.ρ
  have he₀_cent : e₀ ∈ TauCeti.centralIdempotents F[K₀] := TauCeti.mem_centralIdempotents.mpr
    ⟨(TauCeti.Representation.isIdempotentElem_primitiveCentralIdempotent U.ρ).eq,
     Subring.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp
       (TauCeti.Representation.primitiveCentralIdempotent_mem_center U.ρ))⟩
  let W := asModule U.ρ
  have : IsSimpleModule F[K₀] W :=
    (Representation.irreducible_iff_isSimpleModule_asModule U.ρ).mp hU_irr
  have hW_blk : BelongsToBlock e₀ W := (belongsToBlock_asModule_iff U.ρ e₀).mpr (by
    rw [TauCeti.Representation.asAlgebraHom_primitiveCentralIdempotent,
      ite_eq_left ⟨Representation.Equiv.refl U.ρ⟩]; rfl)
  obtain ⟨e_prim, he_prim, ⟨eWI⟩⟩ :=
    (TauCeti.isSimpleModule_iff_exists_isPrimitiveIdempotent W).mp ‹_›
  have : Module.Projective F[K₀] (Ideal.span ({e_prim} : Set F[K₀])) :=
    Module.Projective.of_split (Ideal.span _).subtype
      { toFun x := ⟨x * e_prim, Submodule.smul_mem _ x (Ideal.mem_span_singleton_self e_prim)⟩
        map_add' x y := Subtype.ext (add_mul x y e_prim)
        map_smul' a x := Subtype.ext (mul_assoc a x e_prim) }
      (LinearMap.ext fun x ↦ Subtype.ext
        ((TauCeti.mem_span_singleton_iff_mul_eq_self he_prim.isIdempotentElem).mp x.2))
  have : Module.Projective F[K₀] W := Module.Projective.of_equiv eWI.symm
  have huni : ∀ (S : Type (max u v)) [AddCommGroup S] [Module F S] [Module F[K₀] S]
      [IsScalarTower F F[K₀] S] [IsSimpleModule F[K₀] S], BelongsToBlock e₀ S →
      Nonempty (S ≃ₗ[F[K₀]] W) := fun S _ _ _ _ _ hSb ↦ by
    obtain ⟨S₀, _, ⟨eS⟩⟩ := FDRep.exists_simple_asModule_linearEquiv F K₀ S
    have hS₀_irr := FDRep.isIrreducible_of_simple S₀
    have hact : asAlgebraHom S₀.ρ e₀ = 1 := (belongsToBlock_asModule_iff S₀.ρ e₀).mp
      (belongsToBlock_iff.mpr fun x ↦
        eS.injective (by rw [eS.map_smul, belongsToBlock_iff.mp hSb (eS x)]))
    rw [TauCeti.Representation.asAlgebraHom_primitiveCentralIdempotent] at hact
    by_cases hne : Nonempty (Representation.Equiv U.ρ S₀.ρ)
    · exact ⟨eS.symm.trans (TauCeti.Representation.asModuleLinearEquivOfEquiv hne.some.symm)⟩
    · rw [ite_eq_right hne] at hact
      have := hS₀_irr.nontrivial; obtain ⟨x₀, hx₀⟩ := exists_ne (0 : S₀)
      exact (hx₀ (DFunLike.congr_fun hact x₀).symm).elim
  have hdim := (nonempty_linearEquiv_span_pi_and_finrank he₀_cent W hW_blk huni
    (TauCeti.isProjectiveCover_id (R := F[K₀]) (M := W))).2
  rwa [(asModuleEquiv U.ρ).finrank_eq, ← sq] at hdim

private theorem finrank_span_add_one_sub {F A : Type*} [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] {u : A} (hu : IsIdempotentElem u) :
    Module.finrank F (Ideal.span ({u} : Set A)) +
      Module.finrank F (Ideal.span ({1 - u} : Set A)) = Module.finrank F A := by
  let eqv : (Ideal.span ({u} : Set A) × Ideal.span ({1 - u} : Set A)) ≃ₗ[F] A :=
    { toFun xy := xy.1.1 + xy.2.1, map_add' _ _ := by simp [add_add_add_comm]
      map_smul' _ _ := by simp [smul_add]
      invFun a := (⟨a * u, Submodule.smul_mem _ a (Ideal.mem_span_singleton_self u)⟩,
        ⟨a * (1 - u), Submodule.smul_mem _ a (Ideal.mem_span_singleton_self (1 - u))⟩)
      left_inv := fun ⟨x, y⟩ ↦ by
        dsimp only
        have hx := (TauCeti.mem_span_singleton_iff_mul_eq_self hu).mp x.2
        have hy := (TauCeti.mem_span_singleton_iff_mul_eq_self hu.one_sub).mp y.2
        have hxu0 : y.1 * u = 0 := by
          rw [← hy, mul_assoc, sub_mul, one_mul, hu.eq, sub_self, mul_zero]
        have hyu0 : x.1 * (1 - u) = 0 := by
          rw [← hx, mul_assoc, mul_sub, mul_one, hu.eq, sub_self, mul_zero]
        exact Prod.ext
          (Subtype.ext (by change (x.1 + y.1) * u = x.1; rw [add_mul, hx, hxu0, add_zero]))
          (Subtype.ext
            (by change (x.1 + y.1) * (1 - u) = y.1; rw [add_mul, hyu0, hy, zero_add]))
      right_inv a := by dsimp only; rw [← mul_add, add_sub_cancel, mul_one] }
  rw [← Module.finrank_prod, eqv.finrank_eq]

private theorem finrank_span_mapDomain_idempotent {F N : Type*} [Field F] [Group N] [Finite N]
    (K₀ : Subgroup N) {e : F[K₀]} (he : IsIdempotentElem e) :
    Module.finrank F (Ideal.span ({mapDomainAlgHom F F K₀.subtype e} : Set F[N])) =
      K₀.index * Module.finrank F (Ideal.span ({e} : Set F[K₀])) := by
  let _ := Fintype.ofFinite N; let _ := Fintype.ofFinite K₀; let _ := Fintype.ofFinite (N ⧸ K₀)
  let _ : Module.Finite F F[N] := .of_basis (basis N F)
  let _ : Module.Finite F F[K₀] := .of_basis (basis K₀ F)
  have hle_of_idem {u : F[K₀]} (hu : IsIdempotentElem u) :
      Module.finrank F (Ideal.span ({mapDomainAlgHom F F K₀.subtype u} : Set F[N])) ≤
        K₀.index * Module.finrank F (Ideal.span ({u} : Set F[K₀])) := by
    classical
    let uN := mapDomainAlgHom F F K₀.subtype u
    have huN : IsIdempotentElem uN := hu.map _
    let Φ : (N ⧸ K₀ → Ideal.span ({u} : Set F[K₀])) →ₗ[F] Ideal.span ({uN} : Set F[N]) :=
      { toFun φ := ⟨∑ r : N ⧸ K₀, single (Quotient.out r : N) 1 *
            mapDomainAlgHom F F K₀.subtype (φ r).1,
          (TauCeti.mem_span_singleton_iff_mul_eq_self huN).mpr <| by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [mul_assoc, ← map_mul, (TauCeti.mem_span_singleton_iff_mul_eq_self hu).mp (φ r).2]⟩
        map_add' φ ψ := Subtype.ext <| by
          simp [Pi.add_apply, Submodule.coe_add, map_add, mul_add, Finset.sum_add_distrib]
        map_smul' c φ := Subtype.ext <| by
          simp [Pi.smul_apply, map_smul, Finset.smul_sum] }
    have hmul_range : ∀ x : F[N], ∃ φ, (Φ φ).1 = x * uN := fun x ↦ by
      induction x using MonoidAlgebra.induction_linear with
      | zero => exact ⟨0, by rw [map_zero, ZeroMemClass.coe_zero, zero_mul]⟩
      | add a b ha hb =>
        obtain ⟨φa, hφa⟩ := ha; obtain ⟨φb, hφb⟩ := hb
        exact ⟨φa + φb, by rw [map_add, Submodule.coe_add, hφa, hφb, add_mul]⟩
      | single g c =>
        let r₀ : N ⧸ K₀ := QuotientGroup.mk g
        let k₀ : K₀ := ⟨(Quotient.out r₀)⁻¹ * g, QuotientGroup.eq.mp (QuotientGroup.out_eq' r₀)⟩
        let y₀ : Ideal.span ({u} : Set F[K₀]) :=
          ⟨single k₀ c * u, Submodule.smul_mem _ _ (Ideal.mem_span_singleton_self u)⟩
        let φ₀ : N ⧸ K₀ → Ideal.span ({u} : Set F[K₀]) := Pi.single r₀ y₀
        refine ⟨φ₀, ?_⟩
        change (∑ r : N ⧸ K₀, single (Quotient.out r : N) 1 *
          mapDomainAlgHom F F K₀.subtype (φ₀ r).1) = single g c * uN
        dsimp only [φ₀]
        rw [Finset.sum_eq_single r₀ (fun r _ hr ↦ by simp [Pi.single_eq_of_ne hr])
          (fun h ↦ (h (Finset.mem_univ _)).elim), Pi.single_eq_same, map_mul,
          show mapDomainAlgHom F F K₀.subtype (single k₀ c) = single (k₀ : N) c by simp]
        change single (Quotient.out r₀ : N) 1 * (single (k₀ : N) c * uN) = single g c * uN
        rw [← mul_assoc, single_mul_single, one_mul,
          show (Quotient.out r₀ : N) * (k₀ : N) = g from mul_inv_cancel_left _ _]
    have hsurj : Function.Surjective Φ := fun ⟨x, hx⟩ ↦ by
      obtain ⟨φ, hφ⟩ := hmul_range x
      exact ⟨φ, Subtype.ext (hφ.trans ((TauCeti.mem_span_singleton_iff_mul_eq_self huN).mp hx))⟩
    have hfin := LinearMap.finrank_le_finrank_of_surjective hsurj
    rwa [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card] at hfin
  let eN : F[N] := mapDomainAlgHom F F K₀.subtype e
  have heN : IsIdempotentElem eN := he.map _
  have h1 : Module.finrank F (Ideal.span ({eN} : Set F[N])) ≤
      K₀.index * Module.finrank F (Ideal.span ({e} : Set F[K₀])) := hle_of_idem he
  have h2 : Module.finrank F (Ideal.span ({1 - eN} : Set F[N])) ≤
      K₀.index * Module.finrank F (Ideal.span ({1 - e} : Set F[K₀])) := by
    have h := hle_of_idem he.one_sub; rwa [map_sub, map_one] at h
  have hsN := finrank_span_add_one_sub (F := F) heN
  have hsK := finrank_span_add_one_sub (F := F) he
  have hdimN : Module.finrank F F[N] = Nat.card N :=
    (Module.finrank_eq_card_basis (basis N F)).trans Nat.card_eq_fintype_card.symm
  have hdimK : Module.finrank F F[K₀] = Nat.card K₀ :=
    (Module.finrank_eq_card_basis (basis K₀ F)).trans Nat.card_eq_fintype_card.symm
  have hcardNK : Nat.card N = K₀.index * Nat.card K₀ := by rw [mul_comm, K₀.card_mul_index]
  have hsK' : K₀.index * Module.finrank F (Ideal.span ({e} : Set F[K₀])) +
      K₀.index * Module.finrank F (Ideal.span ({1 - e} : Set F[K₀])) = Nat.card N := by
    rw [← mul_add, hsK, hdimK, hcardNK]
  rw [hdimN] at hsN
  change Module.finrank F (Ideal.span ({eN} : Set F[N])) = _; omega

variable {F : Type u} {N : Type v} [Field F] [IsAlgClosed F] (p : ℕ) [Fact p.Prime] [CharP F p]
  [Group N] [Finite N] {K₀ : Subgroup N} [K₀.Normal]

/-- Every Sylow $p$-subgroup $D \in \mathrm{Syl}_p(I_N(U))$ (mapped into $N$) is a defect group of
`orbitBlockIdempotent U`. -/
theorem isDefectGroup_orbitBlockIdempotent_sylow [NeZero (Nat.card K₀ : F)]
    (hpQ : IsPGroup p (N ⧸ K₀)) (U : FDRep F K₀) [Simple U]
    (D : Sylow p (TauCeti.inertia U)) :
    IsDefectGroup (orbitBlockIdempotent U) (D.toSubgroup.map (TauCeti.inertia U).subtype) := by
  classical
  let _ : Fintype N := Fintype.ofFinite N
  let _ : Fintype K₀ := Fintype.ofFinite K₀
  let _ : Invertible (Nat.card K₀ : F) := invertibleOfNonzero (NeZero.ne _)
  have hU_irr : IsIrreducible U.ρ := FDRep.isIrreducible_of_simple U
  let T := TauCeti.inertia U
  let DN := D.toSubgroup.map T.subtype
  have hDNT : DN ≤ T := Subgroup.map_subtype_le D.toSubgroup
  have hsubD : DN.subgroupOf T = D.toSubgroup := by
    ext t; simp [DN, Subgroup.mem_subgroupOf, Subgroup.mem_map]
  have hu : IsUnit (DN.relIndex T : F) := Ne.isUnit <| mt (CharP.cast_eq_zero_iff F p _).mp <| by
    rw [Subgroup.relIndex, hsubD]; exact D.not_dvd_index
  obtain ⟨u, hu_eq⟩ := hu
  let eU := liftCentralIdempotent U
  have heU_T : eU ∈ MulAction.fixedPointsSubmodule F F[N] T :=
    MulAction.mem_fixedPointsSubmodule_iff.mpr fun t ↦
      (conj_smul_liftCentralIdempotent_eq_iff U t.1).mpr t.2
  let _ : Fintype (T ⧸ DN.subgroupOf T) := Fintype.ofFinite _
  let _ : Fintype ((⊤ : Subgroup N) ⧸ T.subgroupOf ⊤) := Fintype.ofFinite _
  let _ : Fintype ((⊤ : Subgroup N) ⧸ DN.subgroupOf ⊤) := Fintype.ofFinite _
  let _ : Fintype (N ⧸ T) := Fintype.ofFinite _
  have htr_DN : MulAction.subgroupRelativeTraceMap F F[N] T DN
      ⟨(↑u⁻¹ : F) • eU, MulAction.fixedPointsSubmodule_antitone hDNT
        (Submodule.smul_mem _ _ heU_T)⟩ = ⟨eU, heU_T⟩ := Subtype.ext <| by
    rw [MulAction.subgroupRelativeTraceMap_of_mem_fixedPoints hDNT ⟨(↑u⁻¹ : F) • eU,
      Submodule.smul_mem _ _ heU_T⟩, smul_smul, ← hu_eq, Units.mul_inv, one_smul]
  have hbDN : orbitBlockIdempotent U ∈ centralRelTrace F N DN := mem_centralRelTrace_iff.mpr
    ⟨⟨(↑u⁻¹ : F) • eU,
      MulAction.fixedPointsSubmodule_antitone hDNT (Submodule.smul_mem _ _ heU_T)⟩,
      by rw [← MulAction.subgroupRelativeTraceMap_trans hDNT (le_top : T ≤ ⊤), htr_DN,
           MulAction.subgroupRelativeTraceMap_top_coe_eq_sum_quotient T,
           orbitBlockIdempotent_eq_sum_liftCentralIdempotent]⟩
  have hb := isBlockIdempotent_orbitBlockIdempotent p hpQ U
  obtain ⟨D₀, hD₀⟩ := hb.exists_isDefectGroup
  obtain ⟨g, hg⟩ := (hb.mem_centralRelTrace_iff_isSubconjugate hD₀ DN).mp hbDN
  have hm_mackey := MulAction.submoduleRelativeTrace_le_iSup_conj_inf D₀ T
    (fun _ _ _ ↦ Submodule.mem_top)
    ((centralRelTrace_eq_submoduleRelativeTrace (k := F) D₀) ▸ hD₀.1)
  let φ : F[N] →ₗ[F] F :=
    { toFun z := (eU * z).coeff 1, map_add' x y := by rw [mul_add, coeff_add, Finsupp.add_apply]
      map_smul' c x := by rw [RingHom.id_apply, mul_smul_comm, coeff_smul, Finsupp.smul_apply] }
  have hφ_T (t : T) (z : F[N]) : φ ((t : N) • z) = φ z := by
    change (eU * ((t : N) • z)).coeff 1 = (eU * z).coeff 1
    have ht_eU : (t : N) • eU = eU := heU_T t
    rw [← ht_eU, ← smul_mul', coeff_conj_smul, mul_one, inv_mul_cancel, ht_eU]
  have hφ_ne : φ (orbitBlockIdempotent U) ≠ 0 := by
    change (eU * orbitBlockIdempotent U).coeff 1 ≠ 0
    rw [liftCentralIdempotent_mul_orbitBlockIdempotent, liftCentralIdempotent_def]
    dsimp only
    have h1 : (mapDomainAlgHom F F K₀.subtype
        (TauCeti.Representation.primitiveCentralIdempotent U.ρ)).coeff 1 =
        (TauCeti.Representation.primitiveCentralIdempotent U.ρ).coeff 1 :=
      Finsupp.mapDomain_apply_of_injective K₀.subtype_injective _ (1 : K₀)
    rw [h1, TauCeti.Representation.primitiveCentralIdempotent_coeff, inv_one]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero (NeZero.ne _))
      (_root_.Representation.isUnit_char_one U.ρ).ne_zero)
      (_root_.Representation.isUnit_char_one U.ρ).ne_zero
  have hex_s : ∃ s : N, ¬ p ∣ ((MulAut.conj s • D₀) ⊓ T).relIndex T := by
    by_contra! hall
    refine hφ_ne (Submodule.iSup_induction
      (p := fun s ↦ MulAction.submoduleRelativeTrace (⊤ : Submodule F F[N])
        ((MulAut.conj s • D₀) ⊓ T) T)
      (motive := fun z ↦ φ z = 0) hm_mackey (fun s z hz ↦ ?_) (map_zero φ)
      (fun _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero]))
    let L := (MulAut.conj s • D₀) ⊓ T
    let _ : Fintype (T ⧸ L.subgroupOf T) := Fintype.ofFinite _
    obtain ⟨w, -, rfl⟩ := MulAction.mem_submoduleRelativeTrace_iff.mp hz
    rw [MulAction.subgroupRelativeTraceMap_coe_apply, map_sum]
    simp_rw [hφ_T, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul F]
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, ← Subgroup.relIndex,
      (CharP.cast_eq_zero_iff F p _).mpr (hall s), zero_smul]
  obtain ⟨s, hs⟩ := hex_s
  let Ls := ((MulAut.conj s • D₀) ⊓ T).subgroupOf T
  have hcop_D : Nat.Coprime (Nat.card D) Ls.index := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp D.isPGroup
    rw [hk]; exact ((Fact.out : p.Prime).coprime_pow_of_not_dvd hs).symm
  have hdvd_Ls : Nat.card D ∣ Nat.card Ls := hcop_D.dvd_of_dvd_mul_right <| by
    rw [Ls.card_mul_index]; exact D.toSubgroup.card_subgroup_dvd_card
  have hle_Ls : Nat.card Ls ≤ Nat.card ↥(MulAut.conj s • D₀ : Subgroup N) :=
    Nat.card_le_card_of_injective
      (fun x : Ls ↦ (⟨x.1.1, x.2.1⟩ : ↥(MulAut.conj s • D₀ : Subgroup N)))
      fun _ _ h ↦ Subtype.ext (Subtype.ext
        (congrArg (Subtype.val : ↥(MulAut.conj s • D₀ : Subgroup N) → N) h))
  have hcard_conj (x : N) : Nat.card ↥(MulAut.conj x • D₀ : Subgroup N) = Nat.card D₀ :=
    Subgroup.card_map_of_injective (f := (MulAut.conj x).toMonoidHom) (MulAut.conj x).injective
  have hcard_ge : Nat.card DN ≤ Nat.card ↥(MulAut.conj g • D₀ : Subgroup N) := by
    rw [Subgroup.card_map_of_injective T.subtype_injective, hcard_conj g, ← hcard_conj s]
    exact (Nat.le_of_dvd Nat.card_pos hdvd_Ls).trans hle_Ls
  exact (hb.isDefectGroup_iff_isConjugate hD₀).mpr
    (Subgroup.isConjugate_iff.mpr ⟨g, Subgroup.eq_of_le_of_card_ge hg hcard_ge⟩)

/-- **Block decomposition into projective covers**: for any block idempotent $b \in F[N]$, simple
$F[N]$-module $W$ in `BelongsToBlock b`, and projective cover $f : P \to_{F[N]} W$,
$b F[N] \cong_{F[N]} P^{\oplus \dim_F W}$. -/
theorem nonempty_linearEquiv_span_singleton_pi_projectiveCover (hcop : ¬ p ∣ Nat.card K₀)
    (hpQ : IsPGroup p (N ⧸ K₀)) {b : F[N]} (hb : Ring.IsBlockIdempotent b)
    (W : Type w) [AddCommGroup W] [Module F W] [Module F[N] W] [IsScalarTower F F[N] W]
    [IsSimpleModule F[N] W] (hW : BelongsToBlock b W)
    {P : Type w'} [AddCommGroup P] [Module F P] [Module F[N] P] [IsScalarTower F F[N] P]
    {f : P →ₗ[F[N]] W} (hf : TauCeti.IsProjectiveCover f) :
    Nonempty ((Ideal.span ({b} : Set F[N]) : Type (max u v)) ≃ₗ[F[N]]
      (Fin (Module.finrank F W) → P)) :=
  (nonempty_linearEquiv_span_pi_and_finrank hb.mem_centralIdempotents W hW
    (fun S _ _ _ _ _ hS ↦
      nonempty_linearEquiv_of_belongsToBlock_of_isSimpleModule p hcop hpQ hb S W hS hW) hf).1

/-- **Block algebra dimension formula** $\dim_F(b F[N]) = |D| \cdot (\dim_F W)^2$ for any block
idempotent $b \in F[N]$ with defect group $D$ and simple module $W$. -/
theorem finrank_span_singleton_eq_card_defectGroup_mul_sq (hcop : ¬ p ∣ Nat.card K₀)
    (hpQ : IsPGroup p (N ⧸ K₀)) {b : F[N]} (hb : Ring.IsBlockIdempotent b)
    {D : Subgroup N} (hD : IsDefectGroup b D)
    (W : Type w) [AddCommGroup W] [Module F W] [Module F[N] W] [IsScalarTower F F[N] W]
    [IsSimpleModule F[N] W] (hW : BelongsToBlock b W) :
    Module.finrank F (Ideal.span ({b} : Set F[N])) = Nat.card D * Module.finrank F W ^ 2 := by
  classical
  have : NeZero (Nat.card K₀ : F) := ⟨mt (CharP.cast_eq_zero_iff F p (Nat.card K₀)).mp hcop⟩
  let _ : Fintype N := Fintype.ofFinite N
  let _ : Fintype K₀ := Fintype.ofFinite K₀
  let _ : Invertible (Nat.card K₀ : F) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨U, _, rfl⟩ := exists_eq_orbitBlockIdempotent_of_isBlockIdempotent p hpQ hb
  let T := TauCeti.inertia U
  let _ : Fintype (N ⧸ T) := Fintype.ofFinite _
  have hpI := FDRep.isPGroup_inertia_quotient hpQ U
  obtain ⟨Ũ, _, ⟨eRes⟩⟩ := U.exists_inertia_extension_of_isPGroup p hpI
  obtain ⟨eW⟩ := nonempty_linearEquiv_indFDRep_of_belongsToBlock_orbitBlockIdempotent p hpQ U Ũ
    (FDRep.liesOver_of_iso_res eRes) W hW
  have hdim_Ũ : Module.finrank F Ũ = Module.finrank F U := (FDRep.isoToLinearEquiv eRes).finrank_eq
  have hdim_W : Module.finrank F W = T.index * Module.finrank F U := by
    rw [← (eW.restrictScalars F).finrank_eq, (asModuleEquiv _).finrank_eq,
      TauCeti.finrank_indFDRep, hdim_Ũ]
  obtain ⟨S⟩ : Nonempty (Sylow p T) := inferInstance
  have hD_card : Nat.card D = K₀.relIndex T := by
    rw [hD.natCard_eq hb (isDefectGroup_orbitBlockIdempotent_sylow p hpQ U S),
      Subgroup.card_map_of_injective T.subtype_injective]
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hpI
    have hcard_KT : Nat.card (K₀.subgroupOf T) = Nat.card K₀ :=
      Nat.card_congr ⟨fun x ↦ ⟨x.1.1, x.2⟩, fun y ↦ ⟨⟨y.1, TauCeti.le_inertia U y.2⟩, y.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hcard_T : Nat.card T = Nat.card K₀ * p ^ k := by
      rw [← (K₀.subgroupOf T).card_mul_index, hcard_KT, Subgroup.index_eq_card, hk]
    rw [S.card_eq_multiplicity, hcard_T,
      Nat.factorization_mul Nat.card_pos.ne' (pow_pos (Fact.out : p.Prime).pos k).ne',
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hcop, zero_add,
      Nat.factorization_pow, Finsupp.smul_apply, (Fact.out : p.Prime).factorization_self,
      smul_eq_mul, mul_one, Subgroup.relIndex, Subgroup.index_eq_card, hk]
  have hS_cg (q : N ⧸ T) : Simple (TauCeti.conjNormalFDRep (Quotient.out q) U) :=
    FDRep.simple_conjNormalFDRep _ U
  have hcg (q : N ⧸ T) : IsIrreducible (TauCeti.conjNormalFDRep (Quotient.out q) U).ρ :=
    have := hS_cg q; FDRep.isIrreducible_of_simple _
  let eqFam (q : N ⧸ T) : F[K₀] :=
    TauCeti.Representation.primitiveCentralIdempotent (TauCeti.conjNormalFDRep (Quotient.out q) U).ρ
  let bK : F[K₀] := ∑ q : N ⧸ T, eqFam q
  have hbU_eq : orbitBlockIdempotent U = mapDomainAlgHom F F K₀.subtype bK := by
    rw [orbitBlockIdempotent_eq_sum_liftCentralIdempotent, map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have := hS_cg q
    rw [conj_smul_liftCentralIdempotent U (Quotient.out q), liftCentralIdempotent_def]
  have horth_K : OrthogonalIdempotents eqFam :=
    { idem q := TauCeti.Representation.isIdempotentElem_primitiveCentralIdempotent _
      ortho q₁ q₂ hne := by
        dsimp only [eqFam]
        rw [TauCeti.Representation.primitiveCentralIdempotent_mul_primitiveCentralIdempotent,
          ite_eq_right (mt (FDRep.nonempty_equiv_conjNormalFDRep_iff U _ _).mp
            (by rwa [QuotientGroup.out_eq', QuotientGroup.out_eq']))] }
  have hbK_idem : IsIdempotentElem bK := horth_K.isIdempotentElem_sum
  have heq_mul_bK (q : N ⧸ T) : eqFam q * bK = eqFam q := by
    dsimp only [bK]
    rw [Finset.mul_sum, Finset.sum_eq_single q (fun r _ hr ↦ horth_K.ortho hr.symm)
      (fun h ↦ (h (Finset.mem_univ q)).elim), (horth_K.idem q).eq]
  let eqvK : (∀ q : N ⧸ T, Ideal.span ({eqFam q} : Set F[K₀])) ≃ₗ[F]
      Ideal.span ({bK} : Set F[K₀]) :=
    { toFun φ := ⟨∑ q, (φ q).1, (TauCeti.mem_span_singleton_iff_mul_eq_self hbK_idem).mpr <| by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [← (TauCeti.mem_span_singleton_iff_mul_eq_self (horth_K.idem q)).mp (φ q).2,
          mul_assoc, heq_mul_bK q]⟩
      map_add' _ _ := Subtype.ext (by simp [Finset.sum_add_distrib])
      map_smul' _ _ := Subtype.ext (by simp [Finset.smul_sum])
      invFun x q := ⟨x.1 * eqFam q,
        Submodule.smul_mem _ x.1 (Ideal.mem_span_singleton_self (eqFam q))⟩
      left_inv φ := funext fun q ↦ Subtype.ext <| by
        dsimp only; rw [Finset.sum_mul, Finset.sum_eq_single q]
        · exact (TauCeti.mem_span_singleton_iff_mul_eq_self (horth_K.idem q)).mp (φ q).2
        · intro r _ hr
          rw [← (TauCeti.mem_span_singleton_iff_mul_eq_self (horth_K.idem r)).mp (φ r).2,
            mul_assoc, horth_K.ortho hr, mul_zero]
        · exact fun h ↦ (h (Finset.mem_univ q)).elim
      right_inv x := Subtype.ext <| by
        dsimp only
        rw [← Finset.mul_sum]; exact (TauCeti.mem_span_singleton_iff_mul_eq_self hbK_idem).mp x.2 }
  have hdim_bK : Module.finrank F (Ideal.span ({bK} : Set F[K₀])) =
      T.index * Module.finrank F U ^ 2 := by
    rw [← eqvK.finrank_eq, Module.finrank_pi_fintype]
    have hq_dim (q : N ⧸ T) :
        Module.finrank F (Ideal.span ({eqFam q} : Set F[K₀])) = Module.finrank F U ^ 2 := by
      have := hS_cg q
      exact (finrank_span_primitiveCentralIdempotent
        (TauCeti.conjNormalFDRep (Quotient.out q) U)).trans
          (by rw [TauCeti.finrank_conjNormalFDRep])
    simp_rw [hq_dim, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
  rw [hbU_eq, finrank_span_mapDomain_idempotent K₀ hbK_idem, hdim_bK,
    ← Subgroup.relIndex_mul_index (TauCeti.le_inertia U)]; dsimp only [T]
  rw [hD_card, hdim_W]; ring

/-- **Projective cover dimension formula** $\dim_F(P_W) = |D| \cdot \dim_F(W)$ for any block
idempotent $b \in F[N]$ with defect group $D$, simple module $W$, and projective cover $P \to W$. -/
theorem finrank_projectiveCover_eq_card_defectGroup_mul_finrank (hcop : ¬ p ∣ Nat.card K₀)
    (hpQ : IsPGroup p (N ⧸ K₀)) {b : F[N]} (hb : Ring.IsBlockIdempotent b)
    {D : Subgroup N} (hD : IsDefectGroup b D)
    (W : Type w) [AddCommGroup W] [Module F W] [Module F[N] W] [IsScalarTower F F[N] W]
    [IsSimpleModule F[N] W] (hW : BelongsToBlock b W)
    {P : Type w'} [AddCommGroup P] [Module F P] [Module F[N] P] [IsScalarTower F F[N] P]
    {f : P →ₗ[F[N]] W} (hf : TauCeti.IsProjectiveCover f) :
    Module.finrank F P = Nat.card D * Module.finrank F W := by
  let _ : Fintype N := Fintype.ofFinite N
  let _ : Module.Finite F F[N] := .of_basis (basis N F)
  have : FiniteDimensional F W :=
    Algebra.IsSchurSplit.finiteDimensional_of_isSimpleModule (k := F) (A := F[N]) W
  have := IsSimpleModule.nontrivial F[N] W
  have hW_pos : 0 < Module.finrank F W := Module.finrank_pos
  have h1 := (nonempty_linearEquiv_span_pi_and_finrank hb.mem_centralIdempotents W hW
    (fun S _ _ _ _ _ hS ↦
      nonempty_linearEquiv_of_belongsToBlock_of_isSimpleModule p hcop hpQ hb S W hS hW) hf).2
  have h2 := finrank_span_singleton_eq_card_defectGroup_mul_sq p hcop hpQ hb hD W hW
  exact Nat.eq_of_mul_eq_mul_left hW_pos (by linarith [h1.symm.trans h2])

private theorem not_dvd_card_piCore_compl :
    ¬ p ∣ Nat.card (Subgroup.piCore ({p}ᶜ : Set ℕ) N) := fun hdvd ↦
  (isPiGroup_iff_prime_dvd_card.mp (Subgroup.isPiGroup_piCore ({p}ᶜ : Set ℕ) N)) p
    (Fact.out : p.Prime) hdvd rfl

/-- In prime characteristic $p$, $|O_{p'}(N)|$ is nonzero in $F$. -/
instance instNeZeroNatCardPiCoreCompl :
    NeZero (Nat.card (Subgroup.piCore ({p}ᶜ : Set ℕ) N) : F) :=
  ⟨mt (CharP.cast_eq_zero_iff F p _).mp (not_dvd_card_piCore_compl p)⟩

/-- Specialization of `exists_eq_orbitBlockIdempotent_of_isBlockIdempotent` to `Group.IsPNilpotent`
with $K_0 = O_{p'}(N)$. -/
theorem exists_eq_orbitBlockIdempotent_of_isPNilpotent (hN : Group.IsPNilpotent p N)
    {b : F[N]} (hb : Ring.IsBlockIdempotent b) :
    ∃ (U : FDRep F (Subgroup.piCore ({p}ᶜ : Set ℕ) N)) (_ : Simple U),
      b = orbitBlockIdempotent U :=
  exists_eq_orbitBlockIdempotent_of_isBlockIdempotent p
    (Group.isPNilpotent_iff_isPGroup_quotient_piCore.mp hN) hb

/-- Specialization of `nonempty_linearEquiv_of_belongsToBlock_of_isSimpleModule` to finite
$p$-nilpotent groups ($l(b) = 1$). -/
theorem nonempty_linearEquiv_of_isPNilpotent (hN : Group.IsPNilpotent p N)
    {b : F[N]} (hb : Ring.IsBlockIdempotent b)
    (M₁ : Type w) (M₂ : Type w') [AddCommGroup M₁] [Module F M₁] [Module F[N] M₁]
    [IsScalarTower F F[N] M₁] [IsSimpleModule F[N] M₁] [AddCommGroup M₂] [Module F M₂]
    [Module F[N] M₂] [IsScalarTower F F[N] M₂] [IsSimpleModule F[N] M₂]
    (hM₁ : BelongsToBlock b M₁) (hM₂ : BelongsToBlock b M₂) :
    Nonempty (M₁ ≃ₗ[F[N]] M₂) :=
  nonempty_linearEquiv_of_belongsToBlock_of_isSimpleModule p (not_dvd_card_piCore_compl p)
    (Group.isPNilpotent_iff_isPGroup_quotient_piCore.mp hN) hb M₁ M₂ hM₁ hM₂

/-- **Block algebra dimension formula for finite $p$-nilpotent groups**:
$\dim_F(b F[N]) = |D| \cdot (\dim_F W)^2$. -/
theorem finrank_span_singleton_eq_of_isPNilpotent (hN : Group.IsPNilpotent p N)
    {b : F[N]} (hb : Ring.IsBlockIdempotent b) {D : Subgroup N} (hD : IsDefectGroup b D)
    (W : Type w) [AddCommGroup W] [Module F W] [Module F[N] W] [IsScalarTower F F[N] W]
    [IsSimpleModule F[N] W] (hW : BelongsToBlock b W) :
    Module.finrank F (Ideal.span ({b} : Set F[N])) = Nat.card D * Module.finrank F W ^ 2 :=
  finrank_span_singleton_eq_card_defectGroup_mul_sq p (not_dvd_card_piCore_compl p)
    (Group.isPNilpotent_iff_isPGroup_quotient_piCore.mp hN) hb hD W hW

/-- **Projective cover dimension formula for finite $p$-nilpotent groups**:
$\dim_F(P_W) = |D| \cdot \dim_F(W)$. -/
theorem finrank_projectiveCover_eq_of_isPNilpotent (hN : Group.IsPNilpotent p N)
    {b : F[N]} (hb : Ring.IsBlockIdempotent b) {D : Subgroup N} (hD : IsDefectGroup b D)
    (W : Type w) [AddCommGroup W] [Module F W] [Module F[N] W] [IsScalarTower F F[N] W]
    [IsSimpleModule F[N] W] (hW : BelongsToBlock b W)
    {P : Type w'} [AddCommGroup P] [Module F P] [Module F[N] P] [IsScalarTower F F[N] P]
    {f : P →ₗ[F[N]] W} (hf : TauCeti.IsProjectiveCover f) :
    Module.finrank F P = Nat.card D * Module.finrank F W :=
  finrank_projectiveCover_eq_card_defectGroup_mul_finrank p (not_dvd_card_piCore_compl p)
    (Group.isPNilpotent_iff_isPGroup_quotient_piCore.mp hN) hb hD W hW hf

/-- Specialization of `nonempty_linearEquiv_span_singleton_pi_projectiveCover` to finite
$p$-nilpotent groups: $b F[N] \cong_{F[N]} P_W^{\oplus \dim_F W}$. -/
theorem nonempty_linearEquiv_span_singleton_pi_of_isPNilpotent (hN : Group.IsPNilpotent p N)
    {b : F[N]} (hb : Ring.IsBlockIdempotent b)
    (W : Type w) [AddCommGroup W] [Module F W] [Module F[N] W] [IsScalarTower F F[N] W]
    [IsSimpleModule F[N] W] (hW : BelongsToBlock b W)
    {P : Type w'} [AddCommGroup P] [Module F P] [Module F[N] P] [IsScalarTower F F[N] P]
    {f : P →ₗ[F[N]] W} (hf : TauCeti.IsProjectiveCover f) :
    Nonempty ((Ideal.span ({b} : Set F[N]) : Type (max u v)) ≃ₗ[F[N]]
      (Fin (Module.finrank F W) → P)) :=
  nonempty_linearEquiv_span_singleton_pi_projectiveCover p (not_dvd_card_piCore_compl p)
    (Group.isPNilpotent_iff_isPGroup_quotient_piCore.mp hN) hb W hW hf

end DefectAndDimensions

/-! ### 2. Separation Witness on $\mathrm{Sym}(3)$ over $\overline{\mathbb{F}}_2$ -/

section PermFinThreeWitness

private theorem card_eq_one_or_two_of_isPGroup_perm_fin_three
    {D : Subgroup (Equiv.Perm (Fin 3))} (hD : IsPGroup 2 D) :
    Nat.card D = 1 ∨ Nat.card D = 2 := by
  have hcardG : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_perm, Nat.card_fin]; decide
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hD
  have hdvd6 : 2 ^ k ∣ 6 := hk ▸ hcardG ▸ D.card_subgroup_dvd_card
  rcases k with _ | _ | _ | k
  · exact Or.inl hk
  · exact Or.inr hk
  · exact absurd hdvd6 (by decide)
  · exact absurd (dvd_trans ⟨2 ^ k, by ring⟩ hdvd6 : 8 ∣ 6) (by decide)

private theorem four_le_finrank_span_of_ne_principalBlockIdempotent_perm_fin_three
    {F : Type*} [Field F] [IsAlgClosed F] [CharP F 2]
    (hG : Group.IsPNilpotent 2 (Equiv.Perm (Fin 3)))
    {b : F[Equiv.Perm (Fin 3)]} (hb : Ring.IsBlockIdempotent b)
    (hne : b ≠ principalBlockIdempotent F (Equiv.Perm (Fin 3))) :
    4 ≤ Module.finrank F (Ideal.span ({b} : Set F[Equiv.Perm (Fin 3)])) := by
  let G := Equiv.Perm (Fin 3)
  let _ : Module.Finite F F[G] := .of_basis (basis G F)
  have : IsNoetherianRing F[G] := IsNoetherianRing.of_finite F F[G]
  obtain ⟨𝔪, _, hbS⟩ := exists_isSimpleModule_belongsToBlock hb
  obtain ⟨D, hD⟩ := hb.exists_isDefectGroup
  have : FiniteDimensional F (F[G] ⧸ 𝔪) :=
    Module.Finite.of_surjective (𝔪.mkQ.restrictScalars F) 𝔪.mkQ_surjective
  have := IsSimpleModule.nontrivial F[G] (F[G] ⧸ 𝔪)
  have hdim_ge2 : 2 ≤ Module.finrank F (F[G] ⧸ 𝔪) := by
    have hpos : 1 ≤ Module.finrank F (F[G] ⧸ 𝔪) := Module.finrank_pos
    by_contra! hlt
    have hdim1 : Module.finrank F (F[G] ⧸ 𝔪) = 1 := by omega
    obtain ⟨m₀, hm₀⟩ := exists_ne (0 : F[G] ⧸ 𝔪)
    have hspan : Submodule.span F {m₀} = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hm₀).trans hdim1.symm)
    have hinv {g : G} (hg : g ^ 2 = 1) : (of F G g) • m₀ = m₀ := by
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
        (hspan ▸ Submodule.mem_top : (of F G g) • m₀ ∈ _)
      have hsq : (a ^ 2) • m₀ = m₀ := by
        rw [sq, mul_smul, ha, smul_comm, ha, ← mul_smul, ← map_mul, ← sq, hg, map_one, one_smul]
      have ha1 : a = 1 := sub_eq_zero.mp <| sq_eq_zero_iff.mp <| by
        have h0 : (a ^ 2 - 1) • m₀ = 0 := by rw [sub_smul, hsq, one_smul, sub_self]
        have hsub : (a - 1) ^ 2 = a ^ 2 - 1 := by rw [sub_pow_char, one_pow]
        rw [hsub]; exact (smul_eq_zero.mp h0).resolve_right hm₀
      rw [← ha, ha1, one_smul]
    let s : G := Equiv.swap 0 1; let t : G := Equiv.swap 1 2
    have hs : (of F G s) • m₀ = m₀ := hinv (by decide)
    have ht : (of F G t) • m₀ = m₀ := hinv (by decide)
    have hgen : ∀ g : G, g = 1 ∨ g = s ∨ g = t ∨ g = s * t ∨ g = t * s ∨ g = s * t * s := by decide
    have htriv (g : G) : (of F G g) • m₀ = m₀ := by
      rcases hgen g with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [map_one, one_smul]
      · exact hs
      · exact ht
      · rw [map_mul, mul_smul, ht, hs]
      · rw [map_mul, mul_smul, hs, ht]
      · rw [map_mul, map_mul, mul_smul, mul_smul, hs, ht, hs]
    have hact (x : F[G]) : x • m₀ = MonoidAlgebra.augmentation F G x • m₀ := by
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add u v hu hv => rw [add_smul, map_add, add_smul, hu, hv]
      | single g c =>
        have hsc : single g c = single (1 : G) c * single g (1 : F) := by
          rw [single_mul_single, one_mul, mul_one]
        rw [MonoidAlgebra.augmentation_single, hsc, mul_smul,
          show single (1 : G) c = algebraMap F F[G] c from rfl, algebraMap_smul,
          show single g (1 : F) = of F G g from rfl, htriv]
    have hb1 := (belongsToBlock_iff.mp hbS m₀).symm.trans (hact b)
    have haug_b : MonoidAlgebra.augmentation F G b = 1 := sub_eq_zero.mp <|
      (smul_eq_zero.mp (by rw [sub_smul, one_smul, ← hb1, sub_self])).resolve_right hm₀
    exact hne (eq_principalBlockIdempotent_iff.mpr ⟨hb, haug_b⟩)
  rw [finrank_span_singleton_eq_of_isPNilpotent 2 hG hb hD (F[G] ⧸ 𝔪) hbS]
  exact le_trans (by decide : 4 ≤ 1 * 2 ^ 2)
    (Nat.mul_le_mul Nat.card_pos (Nat.pow_le_pow_left hdim_ge2 2))

/-- **`[Nontrivial]` separation witness on $\mathrm{Sym}(3)$ over $\overline{\mathbb{F}}_2$**
($p = 2$): $\mathrm{Sym}(3)$ is $2$-nilpotent, its principal block $b_0$ has Sylow defect groups of
order $2$ and block dimension $2 = 2 \cdot 1^2$, while $1 - b_0$ is a defect-zero block idempotent
($D_1 = \bot$) of block dimension $4 = 1 \cdot 2^2$. -/
theorem principal_and_defect_zero_blocks_perm_fin_three :
    let F := AlgebraicClosure (ZMod 2)
    let G := Equiv.Perm (Fin 3)
    let b₀ := principalBlockIdempotent F G
    Nontrivial G ∧ Group.IsPNilpotent 2 G ∧
      Ring.IsBlockIdempotent b₀ ∧
      (∀ S : Sylow 2 G, IsDefectGroup b₀ S.toSubgroup ∧ Nat.card S = 2) ∧
      Module.finrank F (Ideal.span ({b₀} : Set F[G])) = 2 ∧
      Ring.IsBlockIdempotent (1 - b₀) ∧
      IsDefectGroup (1 - b₀) (⊥ : Subgroup G) ∧
      Module.finrank F (Ideal.span ({1 - b₀} : Set F[G])) = 4 := by
  classical
  let F := AlgebraicClosure (ZMod 2)
  let G := Equiv.Perm (Fin 3)
  have : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  let _ : Module.Finite F F[G] := .of_basis (basis G F)
  have : IsNoetherianRing F[G] := IsNoetherianRing.of_finite F F[G]
  obtain ⟨hG_nt, hG, -⟩ := Group.isPNilpotent_two_and_sylow_isMulCommutative_perm_fin_three
  have hcardG : Nat.card G = 6 := by rw [Nat.card_perm, Nat.card_fin]; decide
  let b₀ := principalBlockIdempotent F G
  have hb₀ : Ring.IsBlockIdempotent b₀ := isBlockIdempotent_principalBlockIdempotent F G
  let W₀ := asModule (Representation.trivial F G F)
  have : IsSimpleModule F[G] W₀ :=
    (Representation.irreducible_iff_isSimpleModule_asModule _).mp
      (inferInstanceAs (IsIrreducible (Representation.trivial F G F)))
  have hW₀_dim : Module.finrank F W₀ = 1 :=
    (asModuleEquiv _).finrank_eq.trans (Module.finrank_self F)
  obtain ⟨D₀, hD₀⟩ := hb₀.exists_isDefectGroup
  have hdim_b₀ : Module.finrank F (Ideal.span ({b₀} : Set F[G])) = Nat.card D₀ := by
    simpa [hW₀_dim] using finrank_span_singleton_eq_of_isPNilpotent 2 hG hb₀ hD₀ W₀
      (belongsToBlock_principalBlockIdempotent_trivial F G)
  have hD₀_le : Nat.card D₀ = 1 ∨ Nat.card D₀ = 2 :=
    card_eq_one_or_two_of_isPGroup_perm_fin_three (hD₀.isPGroup 2 hb₀)
  obtain ⟨ι, fam, hfam_orth, hfam_blk⟩ :=
    Ring.exists_completeOrthogonalIdempotents_isBlockIdempotent F[G]
  obtain ⟨i₀, -, hi₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
    (f := fun i : Fin ι ↦ fam i * b₀)
    (by rw [← Finset.sum_mul, hfam_orth.complete, one_mul]; exact hb₀.ne_zero)
  have hfam_i₀ : fam i₀ = b₀ := by
    have h1 := (hb₀.mul_eq_zero_or_eq (hfam_blk i₀).mem_centralIdempotents).resolve_left hi₀_ne
    have h2 := ((hfam_blk i₀).mul_eq_zero_or_eq hb₀.mem_centralIdempotents).resolve_left fun h0 ↦
      hi₀_ne ((TauCeti.mul_comm_of_mem_centralIdempotents
        (hfam_blk i₀).mem_centralIdempotents b₀).trans h0)
    exact h2.symm.trans
      ((TauCeti.mul_comm_of_mem_centralIdempotents hb₀.mem_centralIdempotents (fam i₀)).trans h1)
  let s₀ : Finset (Fin ι) := Finset.univ.erase i₀
  have hs₀_mem : i₀ ∈ (Finset.univ : Finset (Fin ι)) := Finset.mem_univ i₀
  have h1_sub_eq : 1 - b₀ = ∑ i ∈ s₀, fam i := by
    dsimp only [s₀]
    rw [← hfam_i₀, ← hfam_orth.complete, ← Finset.sum_erase_add _ _ hs₀_mem, add_sub_cancel_right]
  have hsum_all : ∑ i ∈ s₀, Module.finrank F (Ideal.span ({fam i} : Set F[G])) +
      Nat.card D₀ = 6 := by
    let eqvAll : (∀ i : Fin ι, Ideal.span ({fam i} : Set F[G])) ≃ₗ[F] F[G] :=
      { toFun φ := ∑ i, (φ i).1, map_add' _ _ := by simp [Finset.sum_add_distrib]
        map_smul' _ _ := by simp [Finset.smul_sum]
        invFun x i := ⟨x * fam i, Submodule.smul_mem _ x (Ideal.mem_span_singleton_self (fam i))⟩
        left_inv φ := funext fun i ↦ Subtype.ext <| by
          dsimp only; rw [Finset.sum_mul, Finset.sum_eq_single i]
          · exact (TauCeti.mem_span_singleton_iff_mul_eq_self (hfam_orth.idem i)).mp (φ i).2
          · intro j _ hj
            rw [← (TauCeti.mem_span_singleton_iff_mul_eq_self (hfam_orth.idem j)).mp (φ j).2,
              mul_assoc, hfam_orth.ortho hj, mul_zero]
          · exact fun h ↦ (h (Finset.mem_univ i)).elim
        right_inv x := by dsimp only; rw [← Finset.mul_sum, hfam_orth.complete, mul_one] }
    have h6 : ∑ i : Fin ι, Module.finrank F (Ideal.span ({fam i} : Set F[G])) = 6 := by
      rw [← Module.finrank_pi_fintype, eqvAll.finrank_eq,
        Module.finrank_eq_card_basis (basis G F), ← Nat.card_eq_fintype_card, hcardG]
    dsimp only [s₀]
    rwa [← Finset.sum_erase_add _ _ hs₀_mem, hfam_i₀, hdim_b₀] at h6
  have herase_ge : ∀ i ∈ s₀,
      4 ≤ Module.finrank F (Ideal.span ({fam i} : Set F[G])) := fun i hi ↦
    four_le_finrank_span_of_ne_principalBlockIdempotent_perm_fin_three hG (hfam_blk i) fun heq ↦
      hb₀.ne_zero <| by
        have h0 : fam i * fam i₀ = 0 := hfam_orth.ortho (Finset.ne_of_mem_erase hi)
        rwa [heq, hfam_i₀, hb₀.isIdempotentElem.eq] at h0
  have hcard_erase : s₀.card = 1 := by
    have hlow : s₀.card * 4 ≤ ∑ i ∈ s₀, Module.finrank F (Ideal.span ({fam i} : Set F[G])) := by
      simpa only [smul_eq_mul] using Finset.card_nsmul_le_sum s₀ _ 4 herase_ge
    rcases eq_or_ne s₀.card 0 with h0 | hpos
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty, zero_add] at hsum_all
      rcases hD₀_le with hd | hd <;> omega
    · rcases hD₀_le with hd | hd <;> omega
  obtain ⟨i₁, hi₁_eq⟩ := Finset.card_eq_one.mp hcard_erase
  have h1_sub_i₁ : 1 - b₀ = fam i₁ := by rw [h1_sub_eq, hi₁_eq, Finset.sum_singleton]
  have hb₁ : Ring.IsBlockIdempotent (1 - b₀) := h1_sub_i₁ ▸ hfam_blk i₁
  rw [hi₁_eq, Finset.sum_singleton, ← h1_sub_i₁] at hsum_all
  obtain ⟨𝔪₁, _, hbS₁⟩ := exists_isSimpleModule_belongsToBlock hb₁
  obtain ⟨D₁, hD₁⟩ := hb₁.exists_isDefectGroup
  have hdim_b₁ := finrank_span_singleton_eq_of_isPNilpotent 2 hG hb₁ hD₁ (F[G] ⧸ 𝔪₁) hbS₁
  have hb₁_ge4 : 4 ≤ Module.finrank F (Ideal.span ({1 - b₀} : Set F[G])) :=
    h1_sub_i₁ ▸ herase_ge i₁ (hi₁_eq ▸ Finset.mem_singleton_self i₁)
  let w₁ := Module.finrank F (F[G] ⧸ 𝔪₁)
  change Module.finrank F (Ideal.span ({1 - b₀} : Set F[G])) = Nat.card D₁ * w₁ ^ 2 at hdim_b₁
  have hD₁_pos : 1 ≤ Nat.card D₁ := Nat.card_pos
  have hw₁_ge2 : 2 ≤ w₁ := by
    by_contra! hlt
    have hsq1 : w₁ ^ 2 ≤ 1 := by interval_cases w₁ <;> decide
    have hD₁_or : Nat.card D₁ = 1 ∨ Nat.card D₁ = 2 :=
      card_eq_one_or_two_of_isPGroup_perm_fin_three (hD₁.isPGroup 2 hb₁)
    have hD₁_le2 : Nat.card D₁ ≤ 2 := by rcases hD₁_or with h | h <;> omega
    have := Nat.mul_le_mul hD₁_le2 hsq1; omega
  have hw₁_le2 : w₁ ≤ 2 := by
    by_contra! hgt
    have h9 : 9 ≤ w₁ ^ 2 := Nat.pow_le_pow_left hgt 2
    have := Nat.mul_le_mul hD₁_pos h9
    rcases hD₀_le with hd | hd <;> omega
  have hw₁_2 : w₁ = 2 := by omega
  rw [hw₁_2] at hdim_b₁
  have hD₀_2 : Nat.card D₀ = 2 := by rcases hD₀_le with hd | hd <;> omega
  have hD₁_1 : Nat.card D₁ = 1 := by omega
  have hb₁_4 : Module.finrank F (Ideal.span ({1 - b₀} : Set F[G])) = 4 := by omega
  have hD₁_bot : D₁ = ⊥ := Subgroup.eq_bot_of_card_le _ (le_of_eq hD₁_1)
  have hScard (S : Sylow 2 G) : Nat.card S = 2 :=
    (card_eq_one_or_two_of_isPGroup_perm_fin_three S.isPGroup).resolve_left fun h1 ↦
      S.not_dvd_index (by
        have hm := S.toSubgroup.card_mul_index
        change Nat.card S * S.toSubgroup.index = Nat.card G at hm
        rw [h1, one_mul, hcardG] at hm; rw [hm]; decide)
  have hSylow : ∀ S : Sylow 2 G, IsDefectGroup b₀ S.toSubgroup ∧ Nat.card S = 2 := fun S ↦ by
    obtain ⟨P₀, hleP₀⟩ := (hD₀.isPGroup 2 hb₀).exists_le_sylow
    have hD₀_eq_P₀ : D₀ = P₀.toSubgroup :=
      Subgroup.eq_of_le_of_card_ge hleP₀ (le_of_eq ((hScard P₀).trans hD₀_2.symm))
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P₀ S
    have hconj : Subgroup.IsConjugate D₀ S.toSubgroup := by
      rw [hD₀_eq_P₀, Subgroup.isConjugate_iff]; exact ⟨g, congrArg Sylow.toSubgroup hg⟩
    exact ⟨(hb₀.isDefectGroup_iff_isConjugate hD₀).mpr hconj, hScard S⟩
  exact ⟨hG_nt, hG, hb₀, hSylow, hdim_b₀.trans hD₀_2, hb₁, hD₁_bot ▸ hD₁, hb₁_4⟩

end PermFinThreeWitness

end MonoidAlgebra

end
