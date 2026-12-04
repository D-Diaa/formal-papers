module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveModel
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ParabolicWeightCore
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ParabolicWeightRestriction
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.PseudorepEigenplaneGluing

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.TriangleGroup
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.ModularSymbols.Manin
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Torsion-Freeness of Weight-Two Modular Symbols, Dual Base Change, and Galois Realization

For every congruence subgroup `Γ₁(L)` of level `L ≥ 4`, this module proves the torsion-freeness
and finite freeness of weight-two integral modular symbols `𝕄₀(Γ₁(L); ℤ)` and cuspidal modular
symbols `CuspidalModularSymbols ℤ (Gamma1 L)`, identifies the latter with the kernel of
`ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L)` while transferring the Hecke and diamond
operators and their `ZMod n`-duals, proves the finite-free dual base-change equivalence
`A ⊗[ZMod n] (M →+ ZMod n) ≃ₗ[A] (M →ₗ[ℤ] A)`, and assembles full `𝔭`-adic modular Galois
representations for higher-weight newforms from weight-two torsion Galois-Hecke-Igusa data under
standard Lean axioms.

## Main definitions

* `ModularSymbolFreeness.cuspidalModularSymbolsEquivKer`: canonical `ℤ`-linear equivalence
  identifying `ParabolicWeightCore.CuspidalModularSymbols ℤ (Gamma1 L)` with
  `LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L))`.
* `ModularSymbolFreeness.kerHeckeT`, `ModularSymbolFreeness.kerDiamond`: transferred weight-two
  Hecke and diamond endomorphisms on
  `LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L))`.
* `ModularSymbolFreeness.cuspidalHeckeTDual`, `ModularSymbolFreeness.cuspidalDiamondDual`: dual
  `ZMod n`-linear Hecke and diamond operators on
  `LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L)) →+ ZMod n`.
* `ModularSymbolFreeness.algebraZModOfNatCastEqZero`: canonical `ZMod n`-algebra structure on a
  commutative ring `A` satisfying `(n : A) = 0`, induced by `ZMod.castHom`.
* `ModularSymbolFreeness.homZModTensorEquivHom`: canonical `A`-linear isomorphism
  `A ⊗[ZMod n] (M →+ ZMod n) ≃ₗ[A] (M →ₗ[ℤ] A)` for a finite free `ℤ`-module `M`.
* `ModularSymbolFreeness.HasWeightTwoTorsionRealization`: weight-two `p^s`-torsion
  Galois-Hecke-Igusa realization predicate at level `L`.

## Main results

* `ModularSymbolFreeness.isTorsionFree_modularSymbols_gamma1`,
  `ModularSymbolFreeness.moduleFree_modularSymbols_gamma1`: for `L ≥ 4`,
  `ModularSymbols ℤ (Gamma1 L) 0` is finitely generated, torsion-free, and free over `ℤ`, via the
  exact Manin presentation on `PSL(2, ℤ) ⧸ Γ̄₁(L)` (from `Δ(3, 2, ∞) ≃* PSL(2, ℤ)`) and the
  bipartite coboundary map of the `(S, U)`-orbit incidence graph.
* `ModularSymbolFreeness.isTorsionFree_cuspidalModularSymbols_gamma1`,
  `ModularSymbolFreeness.moduleFree_cuspidalModularSymbols_gamma1`: finite freeness of
  `ParabolicWeightCore.CuspidalModularSymbols ℤ (Gamma1 L)` and of
  `LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L))` for `L ≥ 4`.
* `ModularSymbolFreeness.homZModTensorEquivHom_baseChange_dual`: exact naturality intertwining
  `LinearMap.baseChange A (dualAddHomZMod n T)` with precomposition `ψ ↦ ψ ∘ₗ T`.
* `ModularSymbolFreeness.hasModPowQuadraticRealization_of_galoisPicZero_data`,
  `ModularSymbolFreeness.exists_galoisRep_adicCompletion_of_galoisPicZero_data`: derivation of
  `PseudorepEigenplaneGluing.HasModPowQuadraticRealization` and the full `𝔭`-adic modular Galois
  representation of a weight `k ≥ 2` newform from weight-two torsion Galois-Hecke-Igusa data.

## References

* Y. I. Manin, *Parabolic points and zeta functions of modular curves*, Izv. Akad. Nauk SSSR Ser.
  Mat. **36** (1972), 19–66, §1.
* W. Stein, *Modular Forms, a Computational Approach*, Graduate Studies in Mathematics **79**,
  AMS (2007), Chapter 8.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton Univ.
  Press (1971), Chapters 7–8.
* P. Deligne, *Formes modulaires et représentations ℓ-adiques*, Séminaire Bourbaki, Exp. 355,
  Lecture Notes in Math. **179**, Springer (1971), 139–172.
* A. Ash and G. Stevens, *Cohomology of arithmetic groups and congruences between systems of
  Hecke eigenvalues*, J. Reine Angew. Math. **365** (1986), 192–220.
-/

public section

open CongruenceSubgroup IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Matrix Matrix.SpecialLinearGroup MonoidAlgebra MulOpposite MvPolynomial
open OnePoint hiding map_smul
open PaperLib.GaloisRepresentation.ModularNewform
open Representation TauCeti TauCeti.ModularSymbols TensorProduct
open scoped MatrixGroups MonoidAlgebra NumberField ParabolicWeightCore

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularSymbolFreeness

/-! ### 1. Manin Presentation and Torsion-Freeness of Weight-Two Modular Symbols for `L ≥ 4` -/

section ModularSymbolTorsionFree

private abbrev pslSubgroup (Γ : Subgroup SL(2, ℤ)) : Subgroup PSL(2, ℤ) :=
  Γ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))

private abbrev CosetSet (Γ : Subgroup SL(2, ℤ)) : Type :=
  PSL(2, ℤ) ⧸ pslSubgroup Γ

private lemma finite_cosetSet (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    Finite (CosetSet Γ) := by
  let _ : Finite (SL(2, ℤ) ⧸ Γ) := Subgroup.finite_quotient_of_finiteIndex
  refine Finite.of_surjective
    (fun q : SL(2, ℤ) ⧸ Γ ↦ Quotient.liftOn' q
      (fun g : SL(2, ℤ) ↦ (QuotientGroup.mk (g : PSL(2, ℤ)) : CosetSet Γ)) fun g₁ g₂ h ↦
        QuotientGroup.eq.mpr <| by
          rw [QuotientGroup.leftRel_apply] at h
          simpa [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using
            (Subgroup.mem_map_of_mem _ h : ((g₁⁻¹ * g₂ : SL(2, ℤ)) : PSL(2, ℤ)) ∈ pslSubgroup Γ))
    fun q ↦ ?_
  induction q using QuotientGroup.induction_on with
  | H x =>
    induction x using QuotientGroup.induction_on with | H g => exact ⟨QuotientGroup.mk g, rfl⟩

/-- Any element `M ∈ SL(2, ℤ)` with `L ∤ 2 ± tr(M)` acts without fixed points on
`PSL(2, ℤ) ⧸ Γ̄₁(L)`. -/
private lemma smul_ne_self_of_trace {L : ℕ} {M : SL(2, ℤ)}
    (hpos : ¬ (L : ℤ) ∣ 2 - (M : Matrix (Fin 2) (Fin 2) ℤ).trace)
    (hneg : ¬ (L : ℤ) ∣ 2 + (M : Matrix (Fin 2) (Fin 2) ℤ).trace)
    (x : CosetSet (Gamma1 L)) : (M : PSL(2, ℤ)) • x ≠ x := by
  intro hfix
  induction x using QuotientGroup.induction_on with
  | H q =>
    induction q using QuotientGroup.induction_on with
    | H g =>
      have hmem : ((g⁻¹ * M * g : SL(2, ℤ)) : PSL(2, ℤ)) ∈ pslSubgroup (Gamma1 L) := by
        have hq : QuotientGroup.mk ((M : PSL(2, ℤ)) * (g : PSL(2, ℤ))) =
            (QuotientGroup.mk (g : PSL(2, ℤ)) : CosetSet (Gamma1 L)) := hfix
        rw [QuotientGroup.eq] at hq
        rw [show ((g⁻¹ * M * g : SL(2, ℤ)) : PSL(2, ℤ)) =
          (g : PSL(2, ℤ))⁻¹ * ((M : PSL(2, ℤ)) * (g : PSL(2, ℤ))) by simp [mul_assoc]]
        simpa [mul_assoc] using (pslSubgroup (Gamma1 L)).inv_mem hq
      obtain ⟨γ, hγ, hγeq⟩ := Subgroup.mem_map.mp hmem
      have hcen := QuotientGroup.eq.mp hγeq.symm
      have hconj_tr : ((g⁻¹ * M * g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace =
          (M : Matrix (Fin 2) (Fin 2) ℤ).trace := by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
          ← Matrix.SpecialLinearGroup.coe_mul, ← mul_assoc, mul_inv_cancel, one_mul]
      have hdvd := CongruenceSubgroup.dvd_two_sub_trace_of_mem_Gamma1 hγ
      rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hcen with h1 | hneg1
      · rw [(eq_of_inv_mul_eq_one h1).symm, hconj_tr] at hdvd; exact hpos hdvd
      · have hγ' : γ = -(g⁻¹ * M * g) := by
          simpa [mul_assoc] using congrArg ((g⁻¹ * M * g) * ·) hneg1
        rw [show (γ : Matrix (Fin 2) (Fin 2) ℤ).trace = -(M : Matrix (Fin 2) (Fin 2) ℤ).trace by
          rw [hγ', Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, hconj_tr],
          sub_neg_eq_add] at hdvd; exact hneg hdvd

private lemma smul_S_ne_self_of_four_le {L : ℕ} (hL : 4 ≤ L) (x : CosetSet (Gamma1 L)) :
    (_root_.ModularGroup.S : PSL(2, ℤ)) • x ≠ x := by
  have hS : (_root_.ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ).trace = 0 := by
    rw [_root_.ModularGroup.coe_S, Matrix.trace_fin_two_of]; norm_num
  have h2 : ¬ (L : ℤ) ∣ 2 := fun h ↦ by
    have : L ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp h); omega
  exact smul_ne_self_of_trace (by simpa [hS] using h2) (by simpa [hS] using h2) x

private lemma smul_U_ne_self_of_four_le {L : ℕ} (hL : 4 ≤ L) (x : CosetSet (Gamma1 L)) :
    (TauCeti.ModularGroup.U : PSL(2, ℤ)) • x ≠ x := by
  have hU : (TauCeti.ModularGroup.U : Matrix (Fin 2) (Fin 2) ℤ).trace = -1 := by
    rw [TauCeti.ModularGroup.coe_U, Matrix.trace_fin_two_of]; norm_num
  refine smul_ne_self_of_trace (fun h ↦ ?_) (fun h ↦ ?_) x
  · have : L ≤ 3 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp (by simpa [hU] using h))
    omega
  · have : L ≤ 1 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp (by simpa [hU] using h))
    omega

private lemma smul_U_sq_ne_self_of_four_le {L : ℕ} (hL : 4 ≤ L) (x : CosetSet (Gamma1 L)) :
    ((TauCeti.ModularGroup.U : PSL(2, ℤ)) ^ 2) • x ≠ x := fun hfix ↦
  smul_U_ne_self_of_four_le hL x <| by
    have h := congrArg ((TauCeti.ModularGroup.U : PSL(2, ℤ)) • ·) hfix
    rw [smul_smul, ← pow_succ', TauCeti.ModularGroup.coe_U_pow_three, one_smul] at h; exact h.symm

private lemma smul_U_ne_smul_U_sq_of_four_le {L : ℕ} (hL : 4 ≤ L) (x : CosetSet (Gamma1 L)) :
    (TauCeti.ModularGroup.U : PSL(2, ℤ)) • x ≠ ((TauCeti.ModularGroup.U : PSL(2, ℤ)) ^ 2) • x :=
  fun heq ↦ smul_U_ne_self_of_four_le hL x <| by
    have h := congrArg (((TauCeti.ModularGroup.U : PSL(2, ℤ))⁻¹) • ·) heq
    rw [smul_smul, inv_mul_cancel, one_smul, smul_smul, pow_two, ← mul_assoc, inv_mul_cancel,
      one_mul] at h; exact h.symm

private def bipartiteCoboundary {E V₁ V₂ : Type*} (src : E → V₁) (tgt : E → V₂) :
    (V₁ ⊕ V₂ → ℤ) →ₗ[ℤ] (E → ℤ) where
  toFun f e := f (.inl (src e)) - f (.inr (tgt e))
  map_add' _ _ := by ext e; simp; ring
  map_smul' r f := by ext e; simp [mul_sub]

/-- Elementary bipartite-graph coboundary lemma: the cokernel
`(E → ℤ) ⧸ range (bipartiteCoboundary src tgt)` is always a torsion-free `ℤ`-module. -/
private theorem isTorsionFree_quotient_bipartiteCoboundary
    {E V₁ V₂ : Type*} (src : E → V₁) (tgt : E → V₂) :
    Module.IsTorsionFree ℤ ((E → ℤ) ⧸ LinearMap.range (bipartiteCoboundary src tgt)) := by
  classical
  let d := bipartiteCoboundary src tgt
  refine ⟨fun n hn x y hxy ↦ ?_⟩
  dsimp only at hxy
  suffices h0 : ∀ q : (E → ℤ) ⧸ LinearMap.range d, n • q = 0 → q = 0 by
    exact sub_eq_zero.mp (h0 (x - y) (by rw [smul_sub, hxy, sub_self]))
  intro q hq
  induction q using Submodule.Quotient.induction_on with
  | H c =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨f, hf⟩ := hq
    rw [Submodule.Quotient.mk_eq_zero]
    let Adj : (V₁ ⊕ V₂) → (V₁ ⊕ V₂) → Prop := fun u v ↦ ∃ e, u = .inl (src e) ∧ v = .inr (tgt e)
    let s : Setoid (V₁ ⊕ V₂) := ⟨Relation.EqvGen Adj, Relation.EqvGen.is_equivalence Adj⟩
    have hdvd : ∀ u v : V₁ ⊕ V₂, Relation.EqvGen Adj u v → n ∣ f u - f v := fun u v huv ↦ by
      induction huv with
      | rel _ _ h =>
        obtain ⟨e, rfl, rfl⟩ := h
        exact ⟨c e, by simpa [d, bipartiteCoboundary] using congrFun hf e⟩
      | refl _ => simp
      | symm u v _ ih => rw [show f v - f u = -(f u - f v) by ring]; exact dvd_neg.mpr ih
      | trans u v w _ _ ih₁ ih₂ =>
        rw [show f u - f w = (f u - f v) + (f v - f w) by ring]; exact dvd_add ih₁ ih₂
    let base : (V₁ ⊕ V₂) → (V₁ ⊕ V₂) := fun v ↦ Quotient.out (Quotient.mk s v)
    have hbase_rel (v) : Relation.EqvGen Adj v (base v) :=
      Quotient.exact (Quotient.out_eq (Quotient.mk s v)).symm
    let g : V₁ ⊕ V₂ → ℤ := fun v ↦ (f v - f (base v)) / n
    refine ⟨g, funext fun e ↦ mul_left_cancel₀ hn.ne_zero ?_⟩
    have hcomp : base (.inl (src e)) = base (.inr (tgt e)) :=
      congrArg Quotient.out (Quotient.sound (Relation.EqvGen.rel _ _ ⟨e, rfl, rfl⟩))
    have hg1 := Int.mul_ediv_cancel' (hdvd _ _ (hbase_rel (.inl (src e))))
    have hg2 := Int.mul_ediv_cancel' (hdvd _ _ (hbase_rel (.inr (tgt e))))
    have hfe : f (.inl (src e)) - f (.inr (tgt e)) = n * c e := by
      simpa [d, bipartiteCoboundary] using congrFun hf e
    change n * (g (.inl (src e)) - g (.inr (tgt e))) = n * c e
    rw [mul_sub, show n * g (.inl (src e)) = f (.inl (src e)) - f (base (.inl (src e))) from hg1,
      show n * g (.inr (tgt e)) = f (.inr (tgt e)) - f (base (.inr (tgt e))) from hg2, hcomp]
    linarith

private lemma exists_zpow_T_of_mapGL_smul_infty {h : SL(2, ℤ)}
    (hh : mapGL ℚ h • (∞ : OnePoint ℚ) = ∞) :
    ∃ n : ℤ, (h : PSL(2, ℤ)) = (_root_.ModularGroup.T : PSL(2, ℤ)) ^ n := by
  have hc0 : h 1 0 = 0 := by
    by_contra hne
    have hq : ((mapGL ℚ h : Matrix (Fin 2) (Fin 2) ℚ) 1 0) ≠ 0 := by simp [hne]
    simp only [OnePoint.smul_infty_eq_ite, hq, ↓reduceIte] at hh; exact OnePoint.coe_ne_infty _ hh
  have hdet : h 0 0 * h 1 1 = 1 := by
    have hd := h.det_coe; rw [Matrix.det_fin_two, hc0, mul_zero, sub_zero] at hd; exact hd
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with h1 | hm1
  · have hd1 : h 1 1 = 1 := by nlinarith
    refine ⟨h 0 1, congrArg (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [_root_.ModularGroup.coe_T_zpow, h1, hd1, hc0]
  · have hdm1 : h 1 1 = -1 := by nlinarith
    let m : ℤ := -h 0 1
    refine ⟨m, ?_⟩
    rw [← QuotientGroup.mk_zpow, QuotientGroup.eq,
      Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
    have heq : h = -(_root_.ModularGroup.T ^ m) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [_root_.ModularGroup.coe_T_zpow, hm1, hdm1, hc0, m]
    exact Or.inr (by rw [heq, inv_neg, neg_mul, inv_mul_cancel])

/-- Universal property of weight-two modular symbols via `PSL(2, ℤ) ≅ Δ(3, 2, ∞)`: any map
`φ : PSL(2, ℤ) ⧸ Γ̄ → M` satisfying the two-term `S`-relation and three-term `U`-relation integrates
to a `ℤ`-linear map `ModularSymbols ℤ Γ 0 →ₗ[ℤ] M` sending `maninSymbol Γ g 1` to `φ [g⁻¹]`. -/
private theorem exists_linearMap_of_maninRelations (Γ : Subgroup SL(2, ℤ))
    {M : Type*} [AddCommGroup M] (φ : CosetSet Γ → M)
    (hS : ∀ x, φ ((_root_.ModularGroup.S : PSL(2, ℤ)) • x) + φ x = 0)
    (hU : ∀ x, φ x + φ ((TauCeti.ModularGroup.U : PSL(2, ℤ)) • x) +
      φ (((TauCeti.ModularGroup.U : PSL(2, ℤ)) ^ 2) • x) = 0) :
    ∃ Ψ : ModularSymbols ℤ Γ 0 →ₗ[ℤ] M,
      ∀ g : SL(2, ℤ), Ψ (ModularSymbols.maninSymbol Γ g 1) =
        φ (QuotientGroup.mk ((g⁻¹ : SL(2, ℤ)) : PSL(2, ℤ))) := by
  let S_p : PSL(2, ℤ) := _root_.ModularGroup.S
  let U_p : PSL(2, ℤ) := TauCeti.ModularGroup.U
  let T_p : PSL(2, ℤ) := _root_.ModularGroup.T
  let x₁ : CosetSet Γ := QuotientGroup.mk 1
  have hS_inv : S_p⁻¹ = S_p := TauCeti.ModularGroup.coe_S_inv
  have hS_sq : S_p ^ 2 = 1 := TauCeti.ModularGroup.coe_S_sq
  have hU_cube : U_p ^ 3 = 1 := TauCeti.ModularGroup.coe_U_pow_three
  have hU_inv : U_p⁻¹ = U_p ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hU_cube])
  have hU_inv_sq : U_p⁻¹ * U_p⁻¹ = U_p := by
    rw [hU_inv, ← pow_add, show 2 + 2 = 3 + 1 from rfl, pow_add, hU_cube, one_mul, pow_one]
  have hUST : U_p⁻¹ * S_p * T_p⁻¹ = 1 := by
    have := congrArg Inv.inv TauCeti.ModularGroup.coe_T_mul_coe_S_mul_coe_U
    simpa [U_p, S_p, T_p, mul_assoc, hS_inv] using this
  let σU : Equiv.Perm (CosetSet Γ → M) :=
    ⟨fun f x ↦ f (U_p⁻¹ • x) + φ x, fun f x ↦ f (U_p • x) - φ (U_p • x),
      fun _ ↦ funext fun _ ↦ by simp [smul_smul], fun _ ↦ funext fun _ ↦ by simp [smul_smul]⟩
  let σS : Equiv.Perm (CosetSet Γ → M) :=
    ⟨fun f x ↦ f (S_p • x) + φ x, fun f x ↦ f (S_p • x) + φ x,
      fun _ ↦ funext fun x ↦ by
        dsimp only; rw [smul_smul, ← pow_two, hS_sq, one_smul, add_assoc, hS x, add_zero],
      fun _ ↦ funext fun x ↦ by
        dsimp only; rw [smul_smul, ← pow_two, hS_sq, one_smul, add_assoc, hS x, add_zero]⟩
  let σT : Equiv.Perm (CosetSet Γ → M) :=
    ⟨fun f x ↦ f (T_p⁻¹ • x), fun f x ↦ f (T_p • x),
      fun _ ↦ funext fun _ ↦ by simp [smul_smul], fun _ ↦ funext fun _ ↦ by simp [smul_smul]⟩
  have hσU3 : σU ^ 3 = 1 := by
    ext f x
    change σU (σU (σU f)) x = f x
    dsimp only [σU, Equiv.coe_fn_mk]
    rw [smul_smul, smul_smul, hU_inv_sq, mul_inv_cancel, one_smul, smul_smul, hU_inv_sq, hU_inv]
    have hsum : f x + φ (U_p • x) + φ ((U_p ^ 2) • x) + φ x - f x =
        φ x + φ (U_p • x) + φ ((U_p ^ 2) • x) := by abel
    exact sub_eq_zero.mp (hsum.trans (hU x))
  have hσS2 : σS ^ 2 = 1 := by
    ext f x; change σS (σS f) x = f x
    dsimp only [σS, Equiv.coe_fn_mk]
    rw [smul_smul, ← pow_two, hS_sq, one_smul, add_assoc, hS x, add_zero]
  have hσTSU : σT * σS * σU = 1 := by
    ext f x; change σT (σS (σU f)) x = f x
    dsimp only [σT, σS, σU, Equiv.coe_fn_mk]
    rw [smul_smul, smul_smul, hUST, one_smul, add_assoc, hS (T_p⁻¹ • x), add_zero]
  let ρ : PSL(2, ℤ) →* Equiv.Perm (CosetSet Γ → M) :=
    (TauCeti.TriangleGroup.lift σU σS σT hσU3 hσS2 (pow_zero _) hσTSU).comp
      TauCeti.ModularGroup.modularEquiv.symm.toMonoidHom
  have hρS : ρ S_p = σS := by
    simp [ρ, S_p, ← TauCeti.ModularGroup.modularEquiv_y, TauCeti.TriangleGroup.lift_y]
  have hρT : ρ T_p = σT := by
    simp [ρ, T_p, ← TauCeti.ModularGroup.modularEquiv_z, TauCeti.TriangleGroup.lift_z]
  let c : PSL(2, ℤ) → CosetSet Γ → M := fun g ↦ ρ g 0
  have haff : ∀ g : PSL(2, ℤ), ∀ (f : CosetSet Γ → M) (x : CosetSet Γ),
      ρ g f x = f (g⁻¹ • x) + c g x := by
    let H : Subgroup PSL(2, ℤ) :=
      { carrier := {g | ∀ (f : CosetSet Γ → M) (x : CosetSet Γ), ρ g f x = f (g⁻¹ • x) + c g x}
        one_mem' := fun f x ↦ by simp [c]
        mul_mem' := fun {g₁ g₂} hg₁ hg₂ f x ↦ by
          dsimp only [c]
          rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hg₁ (ρ g₂ f) x,
            hg₂ f (g₁⁻¹ • x), hg₁ (ρ g₂ 0) x, smul_smul, _root_.mul_inv_rev, add_assoc]
        inv_mem' := fun {g} hg f x ↦ by
          have h1 := hg (ρ g⁻¹ f) (g • x)
          have h2 := hg (ρ g⁻¹ 0) (g • x)
          rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply,
            inv_smul_smul] at h1 h2
          simp only [Pi.zero_apply] at h2
          rw [inv_inv]
          have hid : ρ g⁻¹ f x - (f (g • x) + c g⁻¹ x) =
              (ρ g⁻¹ f x + c g (g • x) - f (g • x)) - (c g⁻¹ x + c g (g • x)) := by abel
          exact sub_eq_zero.mp (by rw [hid, ← h1, sub_self, ← h2, sub_zero]) }
    have htop : H = ⊤ := by
      rw [eq_top_iff, ← TauCeti.ModularGroup.closure_coe_S_coe_T, Subgroup.closure_le]
      rintro g (rfl | rfl)
      · intro f x; change (ρ S_p) f x = f (S_p⁻¹ • x) + (ρ S_p) 0 x
        rw [hρS, hS_inv]; simp [σS]
      · intro f x; change (ρ T_p) f x = f (T_p⁻¹ • x) + (ρ T_p) 0 x
        rw [hρT]; simp [σT]
    intro g; exact (htop ▸ Subgroup.mem_top g : g ∈ H)
  have hcoc : ∀ g₁ g₂ : PSL(2, ℤ), ∀ x : CosetSet Γ,
      c (g₁ * g₂) x = c g₂ (g₁⁻¹ • x) + c g₁ x := fun g₁ g₂ x ↦ by
    dsimp only [c]; rw [map_mul, Equiv.Perm.mul_apply]; exact haff g₁ (ρ g₂ 0) x
  have hcT_zpow : ∀ n : ℤ, c (T_p ^ n) = 0 := fun n ↦ by
    have hT0 : σT 0 = 0 := funext fun _ ↦ rfl
    have hTinv0 : σT⁻¹ 0 = 0 := funext fun _ ↦ rfl
    have hpow : ∀ m : ℤ, (σT ^ m) 0 = 0 := fun m ↦ by
      induction m using Int.induction_on with
      | zero => simp
      | succ k ih => rw [_root_.zpow_add_one, Equiv.Perm.mul_apply, hT0, ih]
      | pred k ih => rw [_root_.zpow_sub_one, Equiv.Perm.mul_apply, hTinv0, ih]
    change ρ (T_p ^ n) 0 = 0; rw [map_zpow, hρT]; exact hpow n
  let F : OnePoint ℚ → M := fun α ↦ c ((OnePoint.exists_mem_SL2 ℤ α).choose : PSL(2, ℤ)) x₁
  have hF_eval (g : SL(2, ℤ)) : F (mapGL ℚ g • ∞) = c (g : PSL(2, ℤ)) x₁ := by
    let g₀ : SL(2, ℤ) := (OnePoint.exists_mem_SL2 ℤ (mapGL ℚ g • (∞ : OnePoint ℚ))).choose
    have hg₀ : mapGL ℚ g₀ • (∞ : OnePoint ℚ) = mapGL ℚ g • (∞ : OnePoint ℚ) :=
      (OnePoint.exists_mem_SL2 ℤ (mapGL ℚ g • (∞ : OnePoint ℚ))).choose_spec
    have hfix : mapGL ℚ (g⁻¹ * g₀) • (∞ : OnePoint ℚ) = ∞ := by
      rw [map_mul, map_inv, mul_smul, hg₀, inv_smul_smul]
    obtain ⟨n, hn⟩ := exists_zpow_T_of_mapGL_smul_infty hfix
    have hpsl : (g₀ : PSL(2, ℤ)) = (g : PSL(2, ℤ)) * T_p ^ n :=
      eq_mul_of_inv_mul_eq (by rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]; exact hn)
    change c (g₀ : PSL(2, ℤ)) x₁ = c (g : PSL(2, ℤ)) x₁
    rw [hpsl, hcoc, hcT_zpow, Pi.zero_apply, zero_add]
  have hF_gamma (γ : SL(2, ℤ)) (hγ : γ ∈ Γ) (α : OnePoint ℚ) :
      F (mapGL ℚ γ • α) = F α + c (γ : PSL(2, ℤ)) x₁ := by
    obtain ⟨g, rfl⟩ := OnePoint.exists_mem_SL2 ℤ α
    rw [← mul_smul, ← map_mul, hF_eval (γ * g), hF_eval g, QuotientGroup.mk_mul, hcoc]
    rw [show ((γ : PSL(2, ℤ))⁻¹) • x₁ = x₁ by
      change QuotientGroup.mk ((γ : PSL(2, ℤ))⁻¹ * 1) = QuotientGroup.mk 1
      rw [mul_one, QuotientGroup.eq, inv_inv, mul_one]; exact Subgroup.mem_map_of_mem _ hγ]
  let fDiv : MonoidAlgebra ℤ (OnePoint ℚ) →ₗ[ℤ] M :=
    (MonoidAlgebra.basis (OnePoint ℚ) ℤ).constr ℤ fun α ↦ -F α
  have hfDiv_single (α : OnePoint ℚ) (r : ℤ) :
      fDiv (MonoidAlgebra.single α r) = r • (-F α) := by
    rw [show MonoidAlgebra.single α r = r • MonoidAlgebra.basis (OnePoint ℚ) ℤ α by
      simp [MonoidAlgebra.basis_apply], map_smul]; dsimp only [fDiv]; rw [Module.Basis.constr_basis]
  have hfDiv_divisorRep (γ : SL(2, ℤ)) (hγ : γ ∈ Γ) (E : MonoidAlgebra ℤ (OnePoint ℚ)) :
      fDiv (ModularSymbols.divisorRep ℤ γ E) =
        fDiv E - ModularSymbols.degree ℤ E • c (γ : PSL(2, ℤ)) x₁ := by
    induction E using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, map_add, map_add, add_zsmul]; abel
    | single α r =>
      rw [ModularSymbols.divisorRep_single, hfDiv_single, hfDiv_single,
        ModularSymbols.degree_single, hF_gamma γ hγ α, neg_add, smul_add, smul_neg, smul_neg]; abel
  let rawΨ := TensorProduct.lift <| LinearMap.mk₂ ℤ
    (fun (D : ModularSymbols.degreeZero ℤ) (P : homogeneousSubmodule (Fin 2) ℤ 0) ↦
      MvPolynomial.constantCoeff P.1 • fDiv D.1)
    (fun _ _ _ ↦ by simp [smul_add]) (fun r _ _ ↦ by simp [smul_comm r])
    (fun _ _ _ ↦ by simp [add_smul])
    (fun r D P ↦ by
      change MvPolynomial.constantCoeff (r • P.1) • fDiv D.1 = _
      rw [map_zsmul, zsmul_eq_mul, Int.cast_id, mul_smul])
  let Ψ : ModularSymbols ℤ Γ 0 →ₗ[ℤ] M :=
    Representation.Coinvariants.lift _ rawΨ fun γ ↦ TensorProduct.ext' fun D P ↦ by
      simp only [rawΨ, LinearMap.comp_apply, MonoidHom.coe_comp, Function.comp_apply,
        Subgroup.coe_subtype, ModularSymbols.symbolRep_tmul,
        ParabolicWeightCore.binaryFormSLRep_zero_apply, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply, ModularSymbols.coe_degreeZeroRep_apply,
        hfDiv_divisorRep γ.1 γ.2 D.1, ModularSymbols.mem_degreeZero_iff.mp D.2, zero_smul,
        sub_zero]
  have hΨ_mk : ∀ z, Ψ (Representation.Coinvariants.mk _ z) = rawΨ z :=
    Representation.Coinvariants.lift_mk _ _ _
  refine ⟨Ψ, fun g ↦ ?_⟩
  have h1 : MvPolynomial.constantCoeff ((1 : homogeneousSubmodule (Fin 2) ℤ 0).1) = 1 := by
    change MvPolynomial.constantCoeff (1 : MvPolynomial (Fin 2) ℤ) = 1; simp
  rw [ModularSymbols.maninSymbol_apply, ModularSymbols.symbol_apply, hΨ_mk]
  dsimp only [rawΨ]
  rw [TensorProduct.lift.tmul, LinearMap.mk₂_apply, h1, one_smul, map_sub, hfDiv_single,
    hfDiv_single, one_zsmul, one_zsmul]
  have h0 : mapGL ℚ g • ((0 : ℚ) : OnePoint ℚ) = mapGL ℚ (g * _root_.ModularGroup.S) • ∞ := by
    rw [map_mul, mul_smul, TauCeti.mapGL_S_smul_infty]
  rw [h0, hF_eval g, hF_eval (g * _root_.ModularGroup.S), QuotientGroup.mk_mul, hcoc]
  have hcS : ∀ x : CosetSet Γ, c S_p x = φ x := fun x ↦ by
    change (ρ S_p) 0 x = φ x; rw [hρS]; simp [σS]
  have hcos : ((g : PSL(2, ℤ))⁻¹) • x₁ = QuotientGroup.mk ((g⁻¹ : SL(2, ℤ)) : PSL(2, ℤ)) := by
    change QuotientGroup.mk ((g : PSL(2, ℤ))⁻¹ * 1) = _
    rw [mul_one, ← QuotientGroup.mk_inv]
  change -c (g : PSL(2, ℤ)) x₁ - -(c S_p ((g : PSL(2, ℤ))⁻¹ • x₁) + c (g : PSL(2, ℤ)) x₁) = _
  rw [hcS, hcos]; abel

/-- For `L ≥ 4`, the weight-two modular symbol module `ModularSymbols ℤ (Gamma1 L) 0` is
torsion-free over `ℤ`. -/
theorem isTorsionFree_modularSymbols_gamma1 {L : ℕ} (hL : 4 ≤ L) :
    Module.IsTorsionFree ℤ (ModularSymbols ℤ (Gamma1 L) 0) := by
  classical
  have _ : NeZero L := ⟨by omega⟩
  have _ : (Gamma1 L).FiniteIndex := Subgroup.finiteIndex_of_le (Gamma_le_Gamma1 L)
  have _ : Finite (CosetSet (Gamma1 L)) := finite_cosetSet (Gamma1 L)
  let _ : Fintype (CosetSet (Gamma1 L)) := Fintype.ofFinite (CosetSet (Gamma1 L))
  let S_p : PSL(2, ℤ) := _root_.ModularGroup.S
  let U_p : PSL(2, ℤ) := TauCeti.ModularGroup.U
  have hS_sq : S_p ^ 2 = 1 := TauCeti.ModularGroup.coe_S_sq
  have hU_cube : U_p ^ 3 = 1 := TauCeti.ModularGroup.coe_U_pow_three
  have hS_smul_sq : ∀ x : CosetSet (Gamma1 L), S_p • (S_p • x) = x := fun x ↦ by
    rw [smul_smul, ← pow_two, hS_sq, one_smul]
  have hU_smul_cube : ∀ x : CosetSet (Gamma1 L), U_p • ((U_p ^ 2) • x) = x := fun x ↦ by
    rw [smul_smul, ← pow_succ', hU_cube, one_smul]
  let relS : Setoid (CosetSet (Gamma1 L)) :=
    { r := fun x y ↦ y = x ∨ y = S_p • x
      iseqv := ⟨fun _ ↦ Or.inl rfl,
        fun {x _} h ↦ h.elim (fun h ↦ Or.inl h.symm) fun h ↦ Or.inr (h ▸ (hS_smul_sq x).symm),
        fun {x _ _} h₁ h₂ ↦ by
          rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
          exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inl (hS_smul_sq x)]⟩ }
  let relU : Setoid (CosetSet (Gamma1 L)) :=
    { r := fun x y ↦ y = x ∨ y = U_p • x ∨ y = (U_p ^ 2) • x
      iseqv := ⟨fun _ ↦ Or.inl rfl,
        fun {x _} h ↦ by
          rcases h with rfl | rfl | rfl
          exacts [Or.inl rfl, Or.inr (Or.inr (by rw [smul_smul, ← pow_succ, hU_cube, one_smul])),
            Or.inr (Or.inl (hU_smul_cube x).symm)],
        fun {x _ _} h₁ h₂ ↦ by
          rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl
          exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inr (Or.inl rfl),
            Or.inr (Or.inr (by rw [smul_smul, pow_two])),
            Or.inl (by rw [smul_smul, ← pow_succ, hU_cube, one_smul]), Or.inr (Or.inr rfl),
            Or.inl (hU_smul_cube x), Or.inr (Or.inl (by
              rw [smul_smul, ← pow_add, show 2 + 2 = 3 + 1 from rfl, pow_add, hU_cube, one_mul,
                pow_one]))]⟩ }
  let src : CosetSet (Gamma1 L) → Quotient relS := Quotient.mk relS
  let tgt : CosetSet (Gamma1 L) → Quotient relU := Quotient.mk relU
  let d := bipartiteCoboundary src tgt
  let M := (CosetSet (Gamma1 L) → ℤ) ⧸ LinearMap.range d
  have _ : Module.IsTorsionFree ℤ M := isTorsionFree_quotient_bipartiteCoboundary src tgt
  have hS_ind : ∀ x₀ : CosetSet (Gamma1 L),
      d (Pi.single (.inl (src x₀)) 1) = Pi.single x₀ 1 + Pi.single (S_p • x₀) 1 := fun x₀ ↦ by
    ext x
    simp only [d, bipartiteCoboundary, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
      Pi.single_apply, reduceCtorEq, ↓reduceIte, sub_zero]
    have hne : S_p • x₀ ≠ x₀ := smul_S_ne_self_of_four_le hL x₀
    have hiff : src x = src x₀ ↔ x = x₀ ∨ x = S_p • x₀ := by
      rw [Quotient.eq (r := relS)]; change x₀ = x ∨ x₀ = S_p • x ↔ _
      exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl h.symm) fun h ↦ Or.inr (by rw [h, hS_smul_sq]),
        fun h ↦ h.elim (fun h ↦ Or.inl h.symm) fun h ↦ Or.inr (h ▸ (hS_smul_sq x₀).symm)⟩
    by_cases hx1 : x = x₀
    · subst hx1; simp [Ne.symm hne]
    · by_cases hx2 : x = S_p • x₀
      · subst hx2; simp [hiff.mpr (Or.inr rfl), hx1]
      · have hnot : src x ≠ src x₀ := fun h ↦ (hiff.mp h).elim hx1 hx2
        simp [hnot, hx1, hx2]
  have hU_ind : ∀ x₀ : CosetSet (Gamma1 L),
      d (Pi.single (.inr (tgt x₀)) 1) =
        -(Pi.single x₀ 1 + Pi.single (U_p • x₀) 1 + Pi.single ((U_p ^ 2) • x₀) 1) := fun x₀ ↦ by
    ext x
    simp only [d, bipartiteCoboundary, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply,
      Pi.add_apply, Pi.single_apply, reduceCtorEq, ↓reduceIte, zero_sub]
    have hne1 : U_p • x₀ ≠ x₀ := smul_U_ne_self_of_four_le hL x₀
    have hne2 : (U_p ^ 2) • x₀ ≠ x₀ := smul_U_sq_ne_self_of_four_le hL x₀
    have hne12 : U_p • x₀ ≠ (U_p ^ 2) • x₀ := smul_U_ne_smul_U_sq_of_four_le hL x₀
    have hiff : tgt x = tgt x₀ ↔ x = x₀ ∨ x = U_p • x₀ ∨ x = (U_p ^ 2) • x₀ := by
      rw [Quotient.eq (r := relU)]; change x₀ = x ∨ x₀ = U_p • x ∨ x₀ = (U_p ^ 2) • x ↔ _
      constructor
      · rintro (rfl | h | h)
        exacts [Or.inl rfl, Or.inr (Or.inr (by rw [h, smul_smul, ← pow_succ, hU_cube, one_smul])),
          Or.inr (Or.inl (by rw [h, hU_smul_cube]))]
      · rintro (rfl | rfl | rfl)
        exacts [Or.inl rfl, Or.inr (Or.inr (by rw [smul_smul, ← pow_succ, hU_cube, one_smul])),
          Or.inr (Or.inl (hU_smul_cube x₀).symm)]
    by_cases hx0 : x = x₀
    · subst hx0; simp [Ne.symm hne1, Ne.symm hne2]
    · by_cases hx1 : x = U_p • x₀
      · subst hx1; simp [hiff.mpr (Or.inr (Or.inl rfl)), hx0, hne12]
      · by_cases hx2 : x = (U_p ^ 2) • x₀
        · subst hx2; simp [hiff.mpr (Or.inr (Or.inr rfl)), hx0, hx1]
        · have hnot : tgt x ≠ tgt x₀ := fun h ↦ (hiff.mp h).elim hx0 fun h' ↦ h'.elim hx1 hx2
          simp [hnot, hx0, hx1, hx2]
  let φ : CosetSet (Gamma1 L) → M := fun x ↦ Submodule.Quotient.mk (Pi.single x 1)
  have hφS : ∀ x, φ (S_p • x) + φ x = 0 := fun x ↦ by
    dsimp only [φ]
    rw [← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero, add_comm]
    exact ⟨Pi.single (.inl (src x)) 1, hS_ind x⟩
  have hφU : ∀ x, φ x + φ (U_p • x) + φ ((U_p ^ 2) • x) = 0 := fun x ↦ by
    dsimp only [φ]
    rw [← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
    exact ⟨-Pi.single (.inr (tgt x)) 1, by rw [map_neg, hU_ind x, neg_neg]⟩
  obtain ⟨Ψ, hΨ⟩ := exists_linearMap_of_maninRelations (Gamma1 L) φ hφS hφU
  have hsurj : ∀ x : CosetSet (Gamma1 L), ∃ g : SL(2, ℤ),
      QuotientGroup.mk (g : PSL(2, ℤ)) = x := fun x ↦ by
    obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q; exact ⟨g, rfl⟩
  let liftSL : CosetSet (Gamma1 L) → SL(2, ℤ) := fun x ↦ (hsurj x).choose
  have hliftSL_mk : ∀ x : CosetSet (Gamma1 L),
      QuotientGroup.mk ((liftSL x : SL(2, ℤ)) : PSL(2, ℤ)) = x := fun x ↦ (hsurj x).choose_spec
  have hmanin_coset : ∀ g₁ g₂ : SL(2, ℤ),
      QuotientGroup.mk ((g₁⁻¹ : SL(2, ℤ)) : PSL(2, ℤ)) =
        (QuotientGroup.mk ((g₂⁻¹ : SL(2, ℤ)) : PSL(2, ℤ)) : CosetSet (Gamma1 L)) →
      ModularSymbols.maninSymbol (Gamma1 L) g₁ (1 : homogeneousSubmodule (Fin 2) ℤ 0) =
        ModularSymbols.maninSymbol (Gamma1 L) g₂ 1 := fun g₁ g₂ hq ↦ by
    rw [QuotientGroup.eq] at hq
    have hmem : ((g₁ * g₂⁻¹ : SL(2, ℤ)) : PSL(2, ℤ)) ∈ pslSubgroup (Gamma1 L) := by
      simpa [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using hq
    obtain ⟨γ, hγ, hγeq⟩ := Subgroup.mem_map.mp hmem
    have hcen : (g₁ * g₂⁻¹)⁻¹ * γ ∈ Subgroup.center SL(2, ℤ) := QuotientGroup.eq.mp hγeq.symm
    rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hcen with h1 | hneg
    · have hprod : g₁ = γ * g₂ := by
        rw [(eq_of_inv_mul_eq_one h1).symm, mul_assoc, inv_mul_cancel, mul_one]
      rw [hprod, ModularSymbols.maninSymbol_mul_of_mem (Gamma1 L) hγ g₂ 1,
        ParabolicWeightCore.binaryFormRep_zero_apply]
    · have hprod : g₁ = -(γ * g₂) := by
        have h' : γ = -(g₁ * g₂⁻¹) := by simpa [mul_assoc] using congrArg ((g₁ * g₂⁻¹) * ·) hneg
        rw [h', neg_mul, mul_assoc, inv_mul_cancel, mul_one, neg_neg]
      rw [hprod, ModularSymbols.maninSymbol_neg,
        ModularSymbols.maninSymbol_mul_of_mem (Gamma1 L) hγ g₂ 1,
        ParabolicWeightCore.binaryFormRep_zero_apply]
  let μ : CosetSet (Gamma1 L) → ModularSymbols ℤ (Gamma1 L) 0 :=
    fun x ↦ ModularSymbols.maninSymbol (Gamma1 L) (liftSL x)⁻¹ 1
  have hμ_mk (g : SL(2, ℤ)) :
      μ (QuotientGroup.mk ((g⁻¹ : SL(2, ℤ)) : PSL(2, ℤ))) =
        ModularSymbols.maninSymbol (Gamma1 L) g 1 := hmanin_coset _ g (by simp [hliftSL_mk])
  have hμS (x : CosetSet (Gamma1 L)) : μ x + μ (S_p • x) = 0 := by
    let g := (liftSL x)⁻¹
    have hx : x = QuotientGroup.mk ((g⁻¹ : SL(2, ℤ)) : PSL(2, ℤ)) := by
      dsimp only [g]; rw [inv_inv, hliftSL_mk]
    have hSx : S_p • x =
        QuotientGroup.mk (((g * _root_.ModularGroup.S)⁻¹ : SL(2, ℤ)) : PSL(2, ℤ)) := by
      rw [hx]; change QuotientGroup.mk (S_p * ((g⁻¹ : SL(2, ℤ)) : PSL(2, ℤ))) = _
      refine congrArg (QuotientGroup.mk (s := pslSubgroup (Gamma1 L))) ?_
      simp only [S_p, _root_.mul_inv_rev, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        TauCeti.ModularGroup.coe_S_inv]
    rw [hSx, hx, hμ_mk g, hμ_mk (g * _root_.ModularGroup.S), ModularSymbols.maninSymbol_mul_S,
      LinearMap.neg_apply, add_neg_cancel]
  have hμU (x : CosetSet (Gamma1 L)) : μ x + μ (U_p • x) + μ ((U_p ^ 2) • x) = 0 := by
    let g := (liftSL x)⁻¹
    have hx : x = QuotientGroup.mk ((g⁻¹ : SL(2, ℤ)) : PSL(2, ℤ)) := by
      dsimp only [g]; rw [inv_inv, hliftSL_mk]
    have hU_eq : U_p = (((_root_.ModularGroup.T * _root_.ModularGroup.S : SL(2, ℤ))⁻¹ : SL(2, ℤ)) :
        PSL(2, ℤ)) := by
      simp only [U_p, TauCeti.ModularGroup.U_def, _root_.mul_inv_rev, QuotientGroup.mk_mul,
        QuotientGroup.mk_inv, TauCeti.ModularGroup.coe_S_inv]
    have hUx : U_p • x = QuotientGroup.mk
        (((g * (_root_.ModularGroup.T * _root_.ModularGroup.S))⁻¹ : SL(2, ℤ)) : PSL(2, ℤ)) := by
      rw [hx, hU_eq]; change QuotientGroup.mk (_ * ((g⁻¹ : SL(2, ℤ)) : PSL(2, ℤ))) = _
      refine congrArg (QuotientGroup.mk (s := pslSubgroup (Gamma1 L))) ?_
      rw [← QuotientGroup.mk_mul, ← _root_.mul_inv_rev]
    have hU2x : (U_p ^ 2) • x = QuotientGroup.mk
        (((g * (_root_.ModularGroup.T * _root_.ModularGroup.S) ^ 2)⁻¹ : SL(2, ℤ)) : PSL(2, ℤ)) := by
      rw [hx, hU_eq]; change QuotientGroup.mk (_ ^ 2 * ((g⁻¹ : SL(2, ℤ)) : PSL(2, ℤ))) = _
      refine congrArg (QuotientGroup.mk (s := pslSubgroup (Gamma1 L))) ?_
      rw [← QuotientGroup.mk_pow, ← QuotientGroup.mk_mul, inv_pow, ← _root_.mul_inv_rev]
    rw [hU2x, hUx, hx, hμ_mk g, hμ_mk _, hμ_mk _]
    simpa using LinearMap.congr_fun
      (ModularSymbols.maninSymbol_add_mul_T_mul_S_add_mul_T_mul_S_sq (R := ℤ) (w := 0) (Gamma1 L) g)
      1
  let Φ₀ : (CosetSet (Gamma1 L) → ℤ) →ₗ[ℤ] ModularSymbols ℤ (Gamma1 L) 0 :=
    { toFun := fun c ↦ ∑ x : CosetSet (Gamma1 L), c x • μ x
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply] }
  have hΦ₀_single (x : CosetSet (Gamma1 L)) : Φ₀ (Pi.single x 1) = μ x := by
    dsimp only [Φ₀, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single x (fun _ _ hy ↦ by simp [Pi.single_eq_of_ne hy]) (by simp)]; simp
  have hker : LinearMap.range d ≤ LinearMap.ker Φ₀ := by
    rintro _ ⟨f, rfl⟩; rw [LinearMap.mem_ker]
    have _ : Fintype (Quotient relS ⊕ Quotient relU) := Fintype.ofFinite _
    rw [show f = ∑ v : Quotient relS ⊕ Quotient relU, f v • Pi.single v (1 : ℤ) by
      ext w; simp [Finset.sum_apply, Pi.single_apply], map_sum, map_sum]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [map_smul, map_smul]
    suffices h0 : Φ₀ (d (Pi.single v 1)) = 0 by rw [h0, smul_zero]
    rcases v with o | o <;> obtain ⟨x₀, rfl⟩ := Quotient.exists_rep o
    · rw [hS_ind x₀, map_add, hΦ₀_single, hΦ₀_single, hμS x₀]
    · rw [hU_ind x₀, map_neg, map_add, map_add, hΦ₀_single, hΦ₀_single, hΦ₀_single, hμU x₀,
        neg_zero]
  let Φ : M →ₗ[ℤ] ModularSymbols ℤ (Gamma1 L) 0 := Submodule.liftQ (LinearMap.range d) Φ₀ hker
  have hΦΨ : Φ ∘ₗ Ψ = LinearMap.id := by
    refine LinearMap.ext_on (ModularSymbols.span_maninSymbol_eq_top (R := ℤ) (w := 0) (Gamma1 L)) ?_
    rintro _ ⟨⟨g, P⟩, rfl⟩; dsimp only
    rw [ParabolicWeightCore.binaryForm_zero_eq_constantCoeff_smul P, map_smul, map_smul, map_smul]
    congr 1; rw [LinearMap.comp_apply, LinearMap.id_apply, hΨ g]
    change Φ₀ (Pi.single (QuotientGroup.mk ((g⁻¹ : SL(2, ℤ)) : PSL(2, ℤ))) 1) = _
    rw [hΦ₀_single, hμ_mk g]
  have hΨ_inj : Function.Injective Ψ :=
    Function.LeftInverse.injective (g := Φ) (f := Ψ) fun x ↦ LinearMap.congr_fun hΦΨ x
  exact hΨ_inj.moduleIsTorsionFree Ψ fun r x ↦ map_smul Ψ r x

/-- For any positive level `L`, `ModularSymbols ℤ (Gamma1 L) 0` is a finitely generated
`ℤ`-module. -/
theorem moduleFinite_modularSymbols_gamma1 (L : ℕ) [NeZero L] :
    Module.Finite ℤ (ModularSymbols ℤ (Gamma1 L) 0) :=
  have _ : (Gamma1 L).FiniteIndex := Subgroup.finiteIndex_of_le (Gamma_le_Gamma1 L)
  inferInstance

/-- For `L ≥ 4`, `ModularSymbols ℤ (Gamma1 L) 0` is a free `ℤ`-module. -/
theorem moduleFree_modularSymbols_gamma1 {L : ℕ} (hL : 4 ≤ L) :
    Module.Free ℤ (ModularSymbols ℤ (Gamma1 L) 0) :=
  have _ : NeZero L := ⟨by omega⟩
  have _ := moduleFinite_modularSymbols_gamma1 L
  have _ := isTorsionFree_modularSymbols_gamma1 hL
  Module.free_of_finite_type_torsion_free'

/-- For `L ≥ 4`, `ParabolicWeightCore.CuspidalModularSymbols ℤ (Gamma1 L)` is torsion-free over
`ℤ`. -/
theorem isTorsionFree_cuspidalModularSymbols_gamma1 {L : ℕ} (hL : 4 ≤ L) :
    Module.IsTorsionFree ℤ (ParabolicWeightCore.CuspidalModularSymbols ℤ (Gamma1 L)) :=
  have _ := isTorsionFree_modularSymbols_gamma1 hL
  Subtype.val_injective.moduleIsTorsionFree Subtype.val fun _ _ ↦ rfl

/-- For any positive level `L`, `ParabolicWeightCore.CuspidalModularSymbols ℤ (Gamma1 L)` is a
finitely generated `ℤ`-module. -/
theorem moduleFinite_cuspidalModularSymbols_gamma1 (L : ℕ) [NeZero L] :
    Module.Finite ℤ (ParabolicWeightCore.CuspidalModularSymbols ℤ (Gamma1 L)) :=
  have _ := moduleFinite_modularSymbols_gamma1 L
  Module.Finite.of_fg (IsNoetherian.noetherian _)

/-- For `L ≥ 4`, `ParabolicWeightCore.CuspidalModularSymbols ℤ (Gamma1 L)` is a free `ℤ`-module. -/
theorem moduleFree_cuspidalModularSymbols_gamma1 {L : ℕ} (hL : 4 ≤ L) :
    Module.Free ℤ (ParabolicWeightCore.CuspidalModularSymbols ℤ (Gamma1 L)) :=
  have _ : NeZero L := ⟨by omega⟩
  have _ := moduleFinite_cuspidalModularSymbols_gamma1 L
  have _ := isTorsionFree_cuspidalModularSymbols_gamma1 hL
  Module.free_of_finite_type_torsion_free'

end ModularSymbolTorsionFree

/-! ### 2. Identification of Cuspidal Modular Symbols with `ker (cuspOrbitBoundary)` -/

section CuspidalIdentification

private noncomputable def cuspOrbitEquiv (Γ : Subgroup SL(2, ℤ)) :
    Quotient (MulAction.orbitRel Γ (OnePoint ℚ)) ≃ ModularCurveModel.CuspOrbitQ Γ where
  toFun := Quotient.lift (fun α ↦ (Quotient.mk'' α : ModularCurveModel.CuspOrbitQ Γ)) fun α β h ↦ by
    obtain ⟨g, rfl⟩ := h
    apply Quotient.sound'; rw [MulAction.orbitRel_apply]
    exact ⟨⟨mapGL ℚ g.1, Subgroup.mem_map_of_mem _ g.2⟩, rfl⟩
  invFun q := Quotient.liftOn' q (fun α ↦ Quotient.mk (MulAction.orbitRel Γ (OnePoint ℚ)) α)
    fun α β h ↦ by
      obtain ⟨⟨_, ⟨g, hg, rfl⟩⟩, rfl⟩ := MulAction.orbitRel_apply.mp h
      exact Quotient.sound ⟨⟨g, hg⟩, rfl⟩
  left_inv q := by induction q using Quotient.inductionOn with | h α => rfl
  right_inv q := by induction q using Quotient.inductionOn' with | h α => rfl

/-- The two weight-two cuspidal modular symbol submodules
`ParabolicWeightCore.CuspidalModularSymbols` and
`LinearMap.ker (ModularCurveModel.cuspOrbitBoundary R Γ)` are equal as submodules of
`ModularSymbols R Γ 0`. -/
theorem cuspidalModularSymbols_eq_ker_cuspOrbitBoundary (R : Type*) [CommRing R]
    (Γ : Subgroup SL(2, ℤ)) :
    ParabolicWeightCore.CuspidalModularSymbols R Γ =
      LinearMap.ker (ModularCurveModel.cuspOrbitBoundary R Γ) := by
  let e : (Quotient (MulAction.orbitRel Γ (OnePoint ℚ)) →₀ R) ≃ₗ[R]
      MonoidAlgebra R (ModularCurveModel.CuspOrbitQ Γ) :=
    (Finsupp.domLCongr (cuspOrbitEquiv Γ)).trans (MonoidAlgebra.coeffLinearEquiv R).symm
  have hcomp : e.toLinearMap ∘ₗ ParabolicWeightCore.cuspOrbitBoundary R Γ =
      ModularCurveModel.cuspOrbitBoundary R Γ := by
    refine LinearMap.ext_on (ModularSymbols.span_symbol_eq_top (R := R) (w := 0) Γ) ?_
    rintro _ ⟨⟨α, β, P⟩, rfl⟩; dsimp only
    rw [ParabolicWeightCore.binaryForm_zero_eq_constantCoeff_smul P, map_smul, map_smul, map_smul]
    congr 1; rw [LinearMap.comp_apply, ParabolicWeightCore.cuspOrbitBoundary_symbol_one,
      ModularCurveModel.cuspOrbitBoundary_symbol, map_sub]
    dsimp only [e, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply]; simp [cuspOrbitEquiv]
  ext x; rw [ParabolicWeightCore.mem_cuspidalModularSymbols_iff, LinearMap.mem_ker, ← hcomp,
    LinearMap.comp_apply]
  exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ e.injective (h.trans (map_zero e).symm)⟩

/-- Canonical `ℤ`-linear equivalence identifying
`ParabolicWeightCore.CuspidalModularSymbols ℤ (Gamma1 L)` with
`LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L))`. -/
noncomputable def cuspidalModularSymbolsEquivKer (L : ℕ) :
    ParabolicWeightCore.CuspidalModularSymbols ℤ (Gamma1 L) ≃ₗ[ℤ]
      LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L)) :=
  LinearEquiv.ofEq _ _ (cuspidalModularSymbols_eq_ker_cuspOrbitBoundary ℤ (Gamma1 L))

@[simp]
theorem coe_cuspidalModularSymbolsEquivKer_apply (L : ℕ)
    (x : ParabolicWeightCore.CuspidalModularSymbols ℤ (Gamma1 L)) :
    (cuspidalModularSymbolsEquivKer L x : ModularSymbols ℤ (Gamma1 L) 0) = x := by rfl

@[simp]
theorem coe_cuspidalModularSymbolsEquivKer_symm_apply (L : ℕ)
    (x : LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L))) :
    ((cuspidalModularSymbolsEquivKer L).symm x : ModularSymbols ℤ (Gamma1 L) 0) = x := by rfl

/-- For any positive level `L`, `LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L))`
is finitely generated over `ℤ`. -/
theorem moduleFinite_ker_cuspOrbitBoundary_gamma1 (L : ℕ) [NeZero L] :
    Module.Finite ℤ (LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L))) :=
  have _ := moduleFinite_cuspidalModularSymbols_gamma1 L
  Module.Finite.equiv (cuspidalModularSymbolsEquivKer L)

/-- For `L ≥ 4`, `LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L))` is a free
`ℤ`-module. -/
theorem moduleFree_ker_cuspOrbitBoundary_gamma1 {L : ℕ} (hL : 4 ≤ L) :
    Module.Free ℤ (LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L))) :=
  have _ : NeZero L := ⟨by omega⟩
  have _ := moduleFree_cuspidalModularSymbols_gamma1 hL
  Module.Free.of_equiv (cuspidalModularSymbolsEquivKer L)

/-- The weight-two Hecke operator `T_ℓ` transferred to
`LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L))`. -/
noncomputable def kerHeckeT (L ℓ : ℕ) [NeZero L] :
    Module.End ℤ (LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L))) :=
  (cuspidalModularSymbolsEquivKer L).toLinearMap ∘ₗ
    ParabolicWeightCore.cuspidalHeckeT ℤ L ℓ ∘ₗ (cuspidalModularSymbolsEquivKer L).symm.toLinearMap

/-- The weight-two diamond operator `⟨u⟩` transferred to
`LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L))`. -/
noncomputable def kerDiamond (L : ℕ) [NeZero L] (u : (ZMod L)ˣ) :
    Module.End ℤ (LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L))) :=
  (cuspidalModularSymbolsEquivKer L).toLinearMap ∘ₗ
    ParabolicWeightCore.cuspidalDiamond ℤ L u ∘ₗ (cuspidalModularSymbolsEquivKer L).symm.toLinearMap

@[simp]
theorem coe_kerHeckeT_apply (L ℓ : ℕ) [NeZero L] [NeZero ℓ]
    (x : LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L))) :
    (kerHeckeT L ℓ x : ModularSymbols ℤ (Gamma1 L) 0) =
      heckeTSymbol ℤ 0 L ℓ (x : ModularSymbols ℤ (Gamma1 L) 0) := by
  change (cuspidalModularSymbolsEquivKer L
    (ParabolicWeightCore.cuspidalHeckeT ℤ L ℓ ((cuspidalModularSymbolsEquivKer L).symm x)) :
      ModularSymbols ℤ (Gamma1 L) 0) = _
  rw [coe_cuspidalModularSymbolsEquivKer_apply, ParabolicWeightCore.coe_cuspidalHeckeT_apply,
    coe_cuspidalModularSymbolsEquivKer_symm_apply]

@[simp]
theorem coe_kerDiamond_apply (L : ℕ) [NeZero L] (u : (ZMod L)ˣ)
    (x : LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L))) :
    (kerDiamond L u x : ModularSymbols ℤ (Gamma1 L) 0) =
      diamondSymbol ℤ 0 L u (x : ModularSymbols ℤ (Gamma1 L) 0) := by
  change (cuspidalModularSymbolsEquivKer L
    (ParabolicWeightCore.cuspidalDiamond ℤ L u ((cuspidalModularSymbolsEquivKer L).symm x)) :
      ModularSymbols ℤ (Gamma1 L) 0) = _
  rw [coe_cuspidalModularSymbolsEquivKer_apply, ParabolicWeightCore.coe_cuspidalDiamond_apply,
    coe_cuspidalModularSymbolsEquivKer_symm_apply]

@[simp]
theorem cuspidalModularSymbolsEquivKer_symm_kerHeckeT (L ℓ : ℕ) [NeZero L]
    (x : LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L))) :
    (cuspidalModularSymbolsEquivKer L).symm (kerHeckeT L ℓ x) =
      ParabolicWeightCore.cuspidalHeckeT ℤ L ℓ ((cuspidalModularSymbolsEquivKer L).symm x) := by
  change (cuspidalModularSymbolsEquivKer L).symm (cuspidalModularSymbolsEquivKer L
    (ParabolicWeightCore.cuspidalHeckeT ℤ L ℓ ((cuspidalModularSymbolsEquivKer L).symm x))) = _
  exact LinearEquiv.symm_apply_apply _ _

@[simp]
theorem cuspidalModularSymbolsEquivKer_symm_kerDiamond (L : ℕ) [NeZero L] (u : (ZMod L)ˣ)
    (x : LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L))) :
    (cuspidalModularSymbolsEquivKer L).symm (kerDiamond L u x) =
      ParabolicWeightCore.cuspidalDiamond ℤ L u ((cuspidalModularSymbolsEquivKer L).symm x) := by
  change (cuspidalModularSymbolsEquivKer L).symm (cuspidalModularSymbolsEquivKer L
    (ParabolicWeightCore.cuspidalDiamond ℤ L u ((cuspidalModularSymbolsEquivKer L).symm x))) = _
  exact LinearEquiv.symm_apply_apply _ _

@[simp]
theorem kerHeckeT_comp_cuspidalModularSymbolsEquivKer (L ℓ : ℕ) [NeZero L] :
    kerHeckeT L ℓ ∘ₗ (cuspidalModularSymbolsEquivKer L).toLinearMap =
      (cuspidalModularSymbolsEquivKer L).toLinearMap ∘ₗ
        ParabolicWeightCore.cuspidalHeckeT ℤ L ℓ := by
  refine LinearMap.ext fun x ↦ ?_
  change cuspidalModularSymbolsEquivKer L
    (ParabolicWeightCore.cuspidalHeckeT ℤ L ℓ
      ((cuspidalModularSymbolsEquivKer L).symm (cuspidalModularSymbolsEquivKer L x))) = _
  rw [LinearEquiv.symm_apply_apply]; rfl

@[simp]
theorem kerDiamond_comp_cuspidalModularSymbolsEquivKer (L : ℕ) [NeZero L] (u : (ZMod L)ˣ) :
    kerDiamond L u ∘ₗ (cuspidalModularSymbolsEquivKer L).toLinearMap =
      (cuspidalModularSymbolsEquivKer L).toLinearMap ∘ₗ
        ParabolicWeightCore.cuspidalDiamond ℤ L u := by
  refine LinearMap.ext fun x ↦ ?_
  change cuspidalModularSymbolsEquivKer L
    (ParabolicWeightCore.cuspidalDiamond ℤ L u
      ((cuspidalModularSymbolsEquivKer L).symm (cuspidalModularSymbolsEquivKer L x))) = _
  rw [LinearEquiv.symm_apply_apply]; rfl

/-- Dual `ZMod n`-linear operator induced by precomposition with any `ℤ`-endomorphism `T` of a
`ℤ`-module `M`. -/
@[expose]
def dualAddHomZMod {M : Type*} [AddCommGroup M] [Module ℤ M] (n : ℕ) (T : Module.End ℤ M) :
    Module.End (ZMod n) (M →+ ZMod n) where
  toFun φ := φ.comp T.toAddMonoidHom
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp

@[simp]
theorem dualAddHomZMod_apply {M : Type*} [AddCommGroup M] [Module ℤ M] (n : ℕ)
    (T : Module.End ℤ M) (φ : M →+ ZMod n) (x : M) : dualAddHomZMod n T φ x = φ (T x) := rfl

/-- The dual Hecke operator `T_ℓ^*` on
`LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L)) →+ ZMod n`. -/
noncomputable def cuspidalHeckeTDual (L ℓ n : ℕ) [NeZero L] :
    Module.End (ZMod n)
      (LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L)) →+ ZMod n) :=
  dualAddHomZMod n (kerHeckeT L ℓ)

/-- The dual diamond operator `⟨u⟩^*` on
`LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L)) →+ ZMod n`. -/
noncomputable def cuspidalDiamondDual (L n : ℕ) [NeZero L] (u : (ZMod L)ˣ) :
    Module.End (ZMod n)
      (LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L)) →+ ZMod n) :=
  dualAddHomZMod n (kerDiamond L u)

@[simp]
theorem cuspidalHeckeTDual_apply (L ℓ n : ℕ) [NeZero L]
    (φ : LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L)) →+ ZMod n)
    (x : LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L))) :
    cuspidalHeckeTDual L ℓ n φ x = φ (kerHeckeT L ℓ x) := by rfl

@[simp]
theorem cuspidalDiamondDual_apply (L n : ℕ) [NeZero L] (u : (ZMod L)ˣ)
    (φ : LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L)) →+ ZMod n)
    (x : LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L))) :
    cuspidalDiamondDual L n u φ x = φ (kerDiamond L u x) := by rfl

end CuspidalIdentification

/-! ### 3. Finite Free Dual Tensor Equivalence over `ZMod n`-Algebras -/

section DualTensorEquivalence

/-- Canonical `ZMod n`-algebra structure on a commutative ring `A` satisfying `(n : A) = 0`,
induced by `ZMod.castHom`. -/
@[expose, instance_reducible]
noncomputable def algebraZModOfNatCastEqZero {A : Type*} [CommRing A] {n : ℕ} (hnA : (n : A) = 0) :
    Algebra (ZMod n) A :=
  (ZMod.castHom (ringChar.dvd hnA) A).toAlgebra

@[simp]
theorem algebraMap_algebraZModOfNatCastEqZero_apply {A : Type*} [CommRing A] {n : ℕ}
    (hnA : (n : A) = 0) (z : ZMod n) :
    @algebraMap (ZMod n) A _ _ (algebraZModOfNatCastEqZero hnA) z =
      ZMod.castHom (ringChar.dvd hnA) A z := rfl

/-- Any `AddMonoidHom` between `ZMod n`-modules (`n ≠ 0`) is automatically `ZMod n`-linear. -/
@[expose]
def addMonoidHomToZModLinearMap (n : ℕ) [NeZero n] {X Y : Type*}
    [AddCommGroup X] [Module (ZMod n) X] [AddCommGroup Y] [Module (ZMod n) Y]
    (f : X →+ Y) : X →ₗ[ZMod n] Y where
  toFun := f
  map_add' := f.map_add
  map_smul' r x := by
    have hr : r = (r.val : ZMod n) := (ZMod.natCast_zmod_val r).symm
    conv_lhs => rw [hr, Nat.cast_smul_eq_nsmul]
    conv_rhs => rw [RingHom.id_apply, hr, Nat.cast_smul_eq_nsmul]
    exact map_nsmul f r.val x

@[simp]
theorem addMonoidHomToZModLinearMap_apply (n : ℕ) [NeZero n] {X Y : Type*}
    [AddCommGroup X] [Module (ZMod n) X] [AddCommGroup Y] [Module (ZMod n) Y]
    (f : X →+ Y) (x : X) : addMonoidHomToZModLinearMap n f x = f x := rfl

/-- Any `AddEquiv` between `ZMod n`-modules (`n ≠ 0`) is automatically a `ZMod n`-linear
equivalence. -/
@[expose]
def addEquivToZModLinearEquiv (n : ℕ) [NeZero n] {X Y : Type*}
    [AddCommGroup X] [Module (ZMod n) X] [AddCommGroup Y] [Module (ZMod n) Y]
    (e : X ≃+ Y) : X ≃ₗ[ZMod n] Y where
  toFun := e
  map_add' := e.map_add
  map_smul' r x := by
    have hr : r = (r.val : ZMod n) := (ZMod.natCast_zmod_val r).symm
    conv_lhs => rw [hr, Nat.cast_smul_eq_nsmul]
    conv_rhs => rw [RingHom.id_apply, hr, Nat.cast_smul_eq_nsmul]
    exact map_nsmul e r.val x
  invFun := e.symm
  left_inv := e.left_inv
  right_inv := e.right_inv

@[simp]
theorem addEquivToZModLinearEquiv_apply (n : ℕ) [NeZero n] {X Y : Type*}
    [AddCommGroup X] [Module (ZMod n) X] [AddCommGroup Y] [Module (ZMod n) Y]
    (e : X ≃+ Y) (x : X) : addEquivToZModLinearEquiv n e x = e x := rfl

@[simp]
theorem addEquivToZModLinearEquiv_symm_apply (n : ℕ) [NeZero n] {X Y : Type*}
    [AddCommGroup X] [Module (ZMod n) X] [AddCommGroup Y] [Module (ZMod n) Y]
    (e : X ≃+ Y) (y : Y) : (addEquivToZModLinearEquiv n e).symm y = e.symm y := rfl

private lemma map_module_zsmul {M N : Type*} [AddCommGroup M] (hM : Module ℤ M) [AddCommGroup N]
    (φ : M →+ N) (k : ℤ) (x : M) : φ (hM.smul k x) = k • φ x := by
  rw [int_smul_eq_zsmul hM k x, map_zsmul]

private noncomputable def homZModTensorToHom (M : Type*) [AddCommGroup M] [Module ℤ M] (n : ℕ)
    (A : Type*) [CommRing A] [Algebra (ZMod n) A] :
    A ⊗[ZMod n] (M →+ ZMod n) →ₗ[A] (M →ₗ[ℤ] A) :=
  TensorProduct.AlgebraTensorModule.lift <|
    { toFun := fun a ↦
        { toFun := fun φ ↦
            { toFun := fun x ↦ a * algebraMap (ZMod n) A (φ x)
              map_add' := fun x y ↦ by simp [mul_add]
              map_smul' := fun k x ↦ by
                change a * algebraMap (ZMod n) A (φ (‹Module ℤ M›.smul k x)) =
                  k • (a * algebraMap (ZMod n) A (φ x))
                rw [map_module_zsmul, zsmul_eq_mul, map_mul, map_intCast, zsmul_eq_mul]; ring }
          map_add' := fun _ _ ↦ by ext x; simp [mul_add]
          map_smul' := fun r φ ↦ by
            ext x
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
              AddMonoidHom.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def]
            ring }
      map_add' := fun _ _ ↦ by ext φ x; simp [add_mul]
      map_smul' := fun c a ↦ by
        ext φ x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          smul_eq_mul, mul_assoc] }

private lemma homZModTensorToHom_tmul (M : Type*) [AddCommGroup M] [Module ℤ M] (n : ℕ)
    (A : Type*) [CommRing A] [Algebra (ZMod n) A] (a : A) (φ : M →+ ZMod n) (x : M) :
    homZModTensorToHom M n A (a ⊗ₜ[ZMod n] φ) x = a * algebraMap (ZMod n) A (φ x) := rfl

/-- For a finite free `ℤ`-module `M` and any `ZMod n`-algebra `A`, the canonical `A`-linear
isomorphism `A ⊗[ZMod n] (M →+ ZMod n) ≃ₗ[A] (M →ₗ[ℤ] A)` sending `a ⊗ₜ φ` to
`x ↦ a * algebraMap (ZMod n) A (φ x)`. -/
noncomputable def homZModTensorEquivHom (M : Type*) [AddCommGroup M] [Module ℤ M]
    [Module.Finite ℤ M] [Module.Free ℤ M] (n : ℕ) (A : Type*) [CommRing A]
    [Algebra (ZMod n) A] :
    A ⊗[ZMod n] (M →+ ZMod n) ≃ₗ[A] (M →ₗ[ℤ] A) := by
  classical
  let ι := Module.Free.ChooseBasisIndex ℤ M
  let _ : Fintype ι := Module.Free.ChooseBasisIndex.fintype ℤ M
  let b : Module.Basis ι ℤ M := Module.Free.chooseBasis ℤ M
  let e : ι → (M →+ ZMod n) := fun i ↦ (Int.castAddHom (ZMod n)).comp (b.coord i).toAddMonoidHom
  let inv : (M →ₗ[ℤ] A) → A ⊗[ZMod n] (M →+ ZMod n) := fun ψ ↦ ∑ i : ι, ψ (b i) ⊗ₜ[ZMod n] e i
  refine LinearEquiv.ofLinearMap (homZModTensorToHom M n A)
    ⟨⟨inv, fun _ _ ↦ by
      dsimp only [inv]; simp only [LinearMap.add_apply, add_tmul, Finset.sum_add_distrib]⟩,
      fun _ _ ↦ by
        dsimp only [inv]
        simp only [LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
          TensorProduct.smul_tmul', smul_eq_mul]⟩
    ?_ ?_
  · refine LinearMap.ext fun ψ ↦ b.ext fun j ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
      inv, map_sum, LinearMap.sum_apply, homZModTensorToHom_tmul]
    rw [Finset.sum_eq_single j]
    · simp [e]
    · intro i _ hij
      have h0 : b.coord i (b j) = 0 := by
        rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hij]
      simp [e, h0]
    · simp
  · refine TensorProduct.AlgebraTensorModule.ext fun a φ ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply, inv]
    have hterm (i : ι) : (homZModTensorToHom M n A (a ⊗ₜ[ZMod n] φ)) (b i) ⊗ₜ[ZMod n] e i =
        a ⊗ₜ[ZMod n] (φ (b i) • e i) := by
      rw [show (homZModTensorToHom M n A (a ⊗ₜ[ZMod n] φ)) (b i) = φ (b i) • a by
        rw [homZModTensorToHom_tmul, Algebra.smul_def, mul_comm], TensorProduct.smul_tmul]
    simp_rw [hterm, ← TensorProduct.tmul_sum]; congr 1; ext x
    have hsum_eval : ∀ (s : Finset ι) (f : ι → M →+ ZMod n), (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
      fun s f ↦ by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons _ _ _ ih => rw [Finset.sum_cons, AddMonoidHom.add_apply, ih, Finset.sum_cons]
    rw [hsum_eval]; conv_rhs => rw [← b.sum_repr x]
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change φ (b i) * ((b.coord i x : ℤ) : ZMod n) = φ (‹Module ℤ M›.smul (b.repr x i) (b i))
    rw [map_module_zsmul, zsmul_eq_mul, Module.Basis.coord_apply, mul_comm]

@[simp]
theorem homZModTensorEquivHom_tmul (M : Type*) [AddCommGroup M] [Module ℤ M]
    [Module.Finite ℤ M] [Module.Free ℤ M] (n : ℕ) (A : Type*) [CommRing A]
    [Algebra (ZMod n) A] (a : A) (φ : M →+ ZMod n) (x : M) :
    homZModTensorEquivHom M n A (a ⊗ₜ[ZMod n] φ) x = a * algebraMap (ZMod n) A (φ x) := by rfl

/-- Exact naturality of `homZModTensorEquivHom`: base change of the dual operator
`dualAddHomZMod n T` corresponds to precomposition `ψ ↦ ψ ∘ₗ T`. -/
theorem homZModTensorEquivHom_baseChange_dual (M : Type*) [AddCommGroup M] [Module ℤ M]
    [Module.Finite ℤ M] [Module.Free ℤ M] (n : ℕ) (A : Type*) [CommRing A]
    [Algebra (ZMod n) A] (T : Module.End ℤ M) (z : A ⊗[ZMod n] (M →+ ZMod n)) :
    homZModTensorEquivHom M n A (LinearMap.baseChange A (dualAddHomZMod n T) z) =
      (homZModTensorEquivHom M n A z) ∘ₗ T := by
  induction z using TensorProduct.inductionOn with
  | tmul a φ => ext x; simp [LinearMap.baseChange_tmul]
  | add z₁ z₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂, LinearMap.add_comp]

end DualTensorEquivalence

/-! ### 4. Modular Galois Realization Assembly from Weight-Two Torsion Data -/

section GaloisRealizationAssembly

private theorem finite_quotient_maximalIdeal_pow {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)] (m : ℕ) :
    Finite (R ⧸ IsLocalRing.maximalIdeal R ^ m) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hmax : IsLocalRing.maximalIdeal R = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
  have hpow (k : ℕ) : IsLocalRing.maximalIdeal R ^ k = Ideal.span {ϖ ^ k} := by
    rw [hmax, Ideal.span_singleton_pow]
  induction m with
  | zero =>
    have : Subsingleton (R ⧸ IsLocalRing.maximalIdeal R ^ 0) := by
      rw [pow_zero, Ideal.one_eq_top]; exact Submodule.Quotient.subsingleton_iff.mpr rfl
    exact inferInstance
  | succ k ih =>
    let _ : Finite (R ⧸ IsLocalRing.maximalIdeal R ^ k) := ih
    refine Finite.of_surjective
      (fun p : IsLocalRing.ResidueField R × (R ⧸ IsLocalRing.maximalIdeal R ^ k) ↦
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ (k + 1))
          (Quotient.out p.1 * ϖ ^ k + Quotient.out p.2)) fun q ↦ ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    let b : R ⧸ IsLocalRing.maximalIdeal R ^ k := Ideal.Quotient.mk _ x
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp
      ((SetLike.ext_iff.mp (hpow k) _).mp (Ideal.Quotient.eq.mp (Quotient.out_eq b).symm))
    let a : IsLocalRing.ResidueField R := Ideal.Quotient.mk _ r
    refine ⟨(a, b), ?_⟩
    rw [Ideal.Quotient.eq, hpow (k + 1), Ideal.mem_span_singleton]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp
      ((SetLike.ext_iff.mp hmax _).mp (Ideal.Quotient.eq.mp (Quotient.out_eq a)))
    refine ⟨c, ?_⟩
    rw [show Quotient.out a * ϖ ^ k + Quotient.out b - x = (Quotient.out a - r) * ϖ ^ k by
      linear_combination -hr, hc, pow_succ]; ring

private theorem isOpen_subgroup_of_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {H K : Subgroup G} (hH : IsOpen (H : Set G)) (hle : H ≤ K) :
    IsOpen (K : Set G) := isOpen_iff_mem_nhds.mpr fun g hg ↦
  Filter.mem_of_superset
    ((hH.preimage (continuous_const_mul g⁻¹)).mem_nhds (by simp [H.one_mem]))
    fun _ hx ↦ by simpa using K.mul_mem hg (hle hx)

private theorem exists_endRing_quadratic_of_torsion_data
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Ker : Type*} [AddCommGroup Ker] [Module ℤ Ker] [Module.Finite ℤ Ker] [Module.Free ℤ Ker]
    {n : ℕ} [NeZero n] {A : Type} [CommRing A] [Finite A] [Algebra (ZMod n) A]
    (ψ_ker : Ker →ₗ[ℤ] A) (hann : ∀ c : A, (∀ x : Ker, c * ψ_ker x = 0) → c = 0)
    (T : Type) [AddCommGroup T] [Module (ZMod n) T] [Finite T] (Φ : T ≃+ (Ker →+ ZMod n))
    (ρ_T : G →* (T ≃ₗ[ZMod n] T)) (hρ_open : IsOpen (ρ_T.ker : Set G))
    {I : Type*} (kerT kerD : I → Module.End ℤ Ker)
    (heckeT diam : I → (T →+ T)) (a_val d'_val : I → A) (ℓ_val : I → ℕ)
    (hT_int : ∀ i t, Φ (heckeT i t) = dualAddHomZMod n (kerT i) (Φ t))
    (hD_int : ∀ i t, Φ (diam i t) = dualAddHomZMod n (kerD i) (Φ t))
    (hT_comm : ∀ i g t, ρ_T g (heckeT i t) = heckeT i (ρ_T g t))
    (hD_comm : ∀ i g t, ρ_T g (diam i t) = diam i (ρ_T g t))
    (hψ_T : ∀ i, ψ_ker ∘ₗ kerT i = a_val i • ψ_ker)
    (hψ_D : ∀ i, ψ_ker ∘ₗ kerD i = d'_val i • ψ_ker) :
    ∃ (EndR : Type) (_ : Ring EndR) (_ : Finite EndR) (ι : A →+* EndR) (π : G →* EndRˣ),
      Function.Injective ι ∧ (∀ (r : A) (a : EndR), ι r * a = a * ι r) ∧
      IsOpen (π.ker : Set G) ∧ ρ_T.ker ≤ π.ker ∧
      ∀ (i : I) (σ : G),
        (∀ t : T, ρ_T σ (ρ_T σ t) - heckeT i (ρ_T σ t) + ℓ_val i • diam i t = 0) →
        (π σ : EndR) ^ 2 - ι (a_val i) * (π σ : EndR) + ι ((ℓ_val i : A) * d'_val i) = 0 := by
  classical
  let Φ_lin : T ≃ₗ[ZMod n] (Ker →+ ZMod n) := addEquivToZModLinearEquiv n Φ
  let eVT : A ⊗[ZMod n] T ≃ₗ[A] (Ker →ₗ[ℤ] A) :=
    (LinearEquiv.baseChange (ZMod n) A T (Ker →+ ZMod n) Φ_lin).trans
      (homZModTensorEquivHom Ker n A)
  let v_m : A ⊗[ZMod n] T := eVT.symm ψ_ker
  let ρ_V : G →* (A ⊗[ZMod n] T ≃ₗ[A] A ⊗[ZMod n] T) :=
    { toFun := fun g ↦ LinearEquiv.baseChange (ZMod n) A T T (ρ_T g)
      map_one' := by
        ext z; induction z using TensorProduct.inductionOn with
        | tmul _ _ => simp | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      map_mul' := fun _ _ ↦ by
        ext z; induction z using TensorProduct.inductionOn with
        | tmul _ _ => simp | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂] }
  let W_m : Submodule A (A ⊗[ZMod n] T) := Submodule.span A (Set.range fun g ↦ ρ_V g v_m)
  have hv_mem : v_m ∈ W_m := Submodule.subset_span ⟨1, by simp⟩
  have hW_inv : ∀ (g : G) (w : A ⊗[ZMod n] T), w ∈ W_m → ρ_V g w ∈ W_m := fun g w hw ↦ by
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact W_m.add_mem hu hv)
      (fun c _ _ hu ↦ by rw [map_smul]; exact W_m.smul_mem c hu) hw
    rintro _ ⟨h, rfl⟩; exact Submodule.subset_span ⟨g * h, by simp [map_mul]⟩
  have hfin_V : Finite (A ⊗[ZMod n] T) := by
    let _ : Fintype T := Fintype.ofFinite T
    refine Finite.of_surjective (fun c : T → A ↦ ∑ t : T, c t ⊗ₜ[ZMod n] t) fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | tmul a t =>
      refine ⟨Pi.single t a, ?_⟩
      dsimp only
      rw [Finset.sum_eq_single t (fun _ _ ht' ↦ by simp [Pi.single_eq_of_ne ht']) (by simp)]; simp
    | add _ _ ih₁ ih₂ =>
      obtain ⟨c₁, hc₁⟩ := ih₁; obtain ⟨c₂, hc₂⟩ := ih₂
      exact ⟨c₁ + c₂, by simp only [Pi.add_apply, add_tmul, Finset.sum_add_distrib, hc₁, hc₂]⟩
  have _ : Finite W_m := Subtype.finite
  have hfin_End : Finite (Module.End A W_m) :=
    Finite.of_injective (fun f : Module.End A W_m ↦ (f : W_m → W_m)) DFunLike.coe_injective
  let restrictOp : G → Module.End A W_m := fun g ↦ LinearMap.restrict (ρ_V g).toLinearMap (hW_inv g)
  let π : G →* (Module.End A W_m)ˣ :=
    { toFun := fun g ↦
        { val := restrictOp g, inv := restrictOp g⁻¹
          val_inv := LinearMap.ext fun w ↦ Subtype.ext <| by
            change ρ_V g (ρ_V g⁻¹ w.1) = w.1
            rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
          inv_val := LinearMap.ext fun w ↦ Subtype.ext <| by
            change ρ_V g⁻¹ (ρ_V g w.1) = w.1
            rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] }
      map_one' := Units.ext <| LinearMap.ext fun w ↦ Subtype.ext <| by change ρ_V 1 w.1 = w.1; simp
      map_mul' := fun g₁ g₂ ↦ Units.ext <| LinearMap.ext fun w ↦ Subtype.ext <| by
        change ρ_V (g₁ * g₂) w.1 = ρ_V g₁ (ρ_V g₂ w.1); simp }
  let ι : A →+* Module.End A W_m := algebraMap A (Module.End A W_m)
  have hinj_ι : Function.Injective ι := fun c₁ c₂ hc ↦ sub_eq_zero.mp <| by
    have hv0 : (c₁ - c₂) • v_m = 0 := by
      have h1 : c₁ • v_m = c₂ • v_m := congrArg Subtype.val (LinearMap.congr_fun hc ⟨v_m, hv_mem⟩)
      rw [sub_smul c₁ c₂ v_m, h1, sub_self]
    have hψ0 : (c₁ - c₂) • ψ_ker = 0 := by
      have h1 := congrArg eVT hv0; rwa [map_smul, map_zero, LinearEquiv.apply_symm_apply] at h1
    exact hann (c₁ - c₂) fun x ↦ by simpa using LinearMap.congr_fun hψ0 x
  have hcomm_ι : ∀ (r : A) (a : Module.End A W_m), ι r * a = a * ι r := fun r a ↦
    LinearMap.ext fun w ↦ (map_smul a r w).symm
  have hker_le : ρ_T.ker ≤ π.ker := fun g hg ↦ by
    rw [MonoidHom.mem_ker] at hg ⊢
    refine Units.ext <| LinearMap.ext fun w ↦ Subtype.ext ?_
    change ρ_V g w.1 = w.1
    have hρV1 : ρ_V g = 1 := by
      ext z; induction z using TensorProduct.inductionOn with
      | tmul _ _ =>
        simp only [ρ_V, MonoidHom.coe_mk, OneHom.coe_mk, LinearEquiv.baseChange_tmul, hg,
          one_apply_eq_self]
      | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    rw [hρV1, one_apply_eq_self]
  have hOp_W : ∀ (op_k : Module.End ℤ Ker) (op_T : T →+ T) (val : A),
      (∀ t, Φ (op_T t) = dualAddHomZMod n op_k (Φ t)) →
      (∀ g t, ρ_T g (op_T t) = op_T (ρ_T g t)) → (ψ_ker ∘ₗ op_k = val • ψ_ker) →
      ∀ w ∈ W_m, LinearMap.baseChange A (addMonoidHomToZModLinearMap n op_T) w = val • w := by
    intro op_k op_T val h_int h_comm hψ_op
    let Op_V := LinearMap.baseChange A (addMonoidHomToZModLinearMap n op_T)
    have hcomm_V : ∀ g z, ρ_V g (Op_V z) = Op_V (ρ_V g z) := fun g z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul _ t =>
        simp only [ρ_V, Op_V, MonoidHom.coe_mk, OneHom.coe_mk, LinearEquiv.baseChange_tmul,
          LinearMap.baseChange_tmul, addMonoidHomToZModLinearMap_apply, h_comm g t]
      | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
    have hvm : Op_V v_m = val • v_m := by
      apply eVT.injective; rw [map_smul, LinearEquiv.apply_symm_apply]
      have hbc : LinearEquiv.baseChange (ZMod n) A T (Ker →+ ZMod n) Φ_lin (Op_V v_m) =
          LinearMap.baseChange A (dualAddHomZMod n op_k)
            (LinearEquiv.baseChange (ZMod n) A T (Ker →+ ZMod n) Φ_lin v_m) := by
        induction v_m using TensorProduct.inductionOn with
        | tmul _ t =>
          simp only [Op_V, Φ_lin, LinearMap.baseChange_tmul, LinearEquiv.baseChange_tmul,
            addMonoidHomToZModLinearMap_apply, addEquivToZModLinearEquiv_apply, h_int t]
        | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
      change homZModTensorEquivHom Ker n A
        (LinearEquiv.baseChange (ZMod n) A T (Ker →+ ZMod n) Φ_lin (Op_V v_m)) = _
      rw [hbc, homZModTensorEquivHom_baseChange_dual]
      change eVT v_m ∘ₗ op_k = val • ψ_ker; rw [LinearEquiv.apply_symm_apply, hψ_op]
    intro w hw
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hu hv ↦ by rw [map_add, hu, hv, smul_add])
      (fun _ _ _ hu ↦ by rw [map_smul, hu, smul_comm]) hw
    rintro _ ⟨g, rfl⟩; rw [← hcomm_V g v_m, hvm, map_smul]
  refine ⟨Module.End A W_m, @Module.End.instRing A W_m _ (Submodule.addCommGroup W_m) _,
    hfin_End, ι, π, hinj_ι, hcomm_ι,
    isOpen_subgroup_of_le hρ_open hker_le, hker_le, fun i σ hquad_T ↦ ?_⟩
  let T_V := LinearMap.baseChange A (addMonoidHomToZModLinearMap n (heckeT i))
  let D_V := LinearMap.baseChange A (addMonoidHomToZModLinearMap n (diam i))
  have hTV_W := hOp_W (kerT i) (heckeT i) (a_val i) (hT_int i) (hT_comm i) (hψ_T i)
  have hDV_W := hOp_W (kerD i) (diam i) (d'_val i) (hD_int i) (hD_comm i) (hψ_D i)
  have hquad_V : ∀ z : A ⊗[ZMod n] T,
      ρ_V σ (ρ_V σ z) - T_V (ρ_V σ z) + ℓ_val i • D_V z = 0 := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a t =>
      simp only [ρ_V, T_V, D_V, MonoidHom.coe_mk, OneHom.coe_mk, LinearEquiv.baseChange_tmul,
        LinearMap.baseChange_tmul, addMonoidHomToZModLinearMap_apply]
      have hns : ℓ_val i • (a ⊗ₜ[ZMod n] diam i t) = a ⊗ₜ[ZMod n] (ℓ_val i • diam i t) :=
        (map_nsmul (TensorProduct.mk (ZMod n) A T a) (ℓ_val i) (diam i t)).symm
      rw [hns, ← TensorProduct.tmul_sub, ← TensorProduct.tmul_add, hquad_T t,
        TensorProduct.tmul_zero]
    | add z₁ z₂ ih₁ ih₂ =>
      simp only [map_add, smul_add]
      rw [show (ρ_V σ (ρ_V σ z₁) + ρ_V σ (ρ_V σ z₂)) - (T_V (ρ_V σ z₁) + T_V (ρ_V σ z₂)) +
            (ℓ_val i • D_V z₁ + ℓ_val i • D_V z₂) =
          (ρ_V σ (ρ_V σ z₁) - T_V (ρ_V σ z₁) + ℓ_val i • D_V z₁) +
            (ρ_V σ (ρ_V σ z₂) - T_V (ρ_V σ z₂) + ℓ_val i • D_V z₂) by abel, ih₁, ih₂, add_zero]
  refine LinearMap.ext fun w ↦ Subtype.ext ?_
  have hq := hquad_V w.1
  rw [hTV_W (ρ_V σ w.1) (hW_inv σ w.1 w.2), hDV_W w.1 w.2] at hq
  change ρ_V σ (ρ_V σ w.1) - a_val i • (ρ_V σ w.1) + ((ℓ_val i : A) * d'_val i) • w.1 = 0
  rwa [mul_smul, Nat.cast_smul_eq_nsmul A (ℓ_val i)]

/-- Weight-two `p^s`-torsion Galois-Hecke-Igusa package at level `L`: a finite `ZMod (p^s)`-module
`T` identified via an additive isomorphism with the `ZMod (p^s)`-dual of
`LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L))`, carrying an open-kernel
`Gal(ℚ̄/ℚ)` action commuting with the dual Hecke and diamond operators and satisfying unramifiedness
and the Igusa–Kronecker quadratic Frobenius relation at every prime `ℓ ∤ L * p`. -/
@[expose]
def HasWeightTwoTorsionRealization (L s p : ℕ) [NeZero L] : Prop :=
  ∃ (T : Type) (_ : AddCommGroup T) (_ : Module (ZMod (p ^ s)) T) (_ : Finite T)
    (Φ : T ≃+ (LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L)) →+ ZMod (p ^ s)))
    (ρ_T : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* (T ≃ₗ[ZMod (p ^ s)] T))
    (heckeT : ∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ L * p → (T →+ T))
    (diam : ∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ L * p → (T →+ T)),
    IsOpen (ρ_T.ker : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) ∧
    ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓLp : ¬ ℓ ∣ L * p),
      have hcopL : Nat.Coprime ℓ L :=
        hℓ.coprime_iff_not_dvd.mpr fun hd ↦ hℓLp (dvd_mul_of_dvd_left hd p)
      (∀ t : T, Φ (heckeT ℓ hℓ hℓLp t) = cuspidalHeckeTDual L ℓ (p ^ s) (Φ t)) ∧
      (∀ t : T, Φ (diam ℓ hℓ hℓLp t) =
        cuspidalDiamondDual L (p ^ s) (ZMod.unitOfCoprime ℓ hcopL) (Φ t)) ∧
      (∀ (g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (t : T),
        ρ_T g (heckeT ℓ hℓ hℓLp t) = heckeT ℓ hℓ hℓLp (ρ_T g t)) ∧
      (∀ (g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (t : T),
        ρ_T g (diam ℓ hℓ hℓLp t) = diam ℓ hℓ hℓLp (ρ_T g t)) ∧
      ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
        Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ_T.ker ∧
        ∀ (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ), IsArithFrobAt ℤ σ Q →
          ∀ t : T, ρ_T σ (ρ_T σ t) - heckeT ℓ hℓ hℓLp (ρ_T σ t) + ℓ • diam ℓ hℓ hℓLp t = 0

private lemma finite_quotient_maximalIdeal_pow_adicCompletionIntegers
    {K : Type*} [Field K] [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 K)) (m : ℕ) :
    Finite (𝔭.adicCompletionIntegers K ⧸
      IsLocalRing.maximalIdeal (𝔭.adicCompletionIntegers K) ^ m) :=
  finite_quotient_maximalIdeal_pow m

private lemma ringHom_mul_pow_sub_two {O R A : Type*} [CommRing O] [CommRing R] [CommRing A]
    [Algebra O R] (q : R →+* A) (x : O) (ℓ k : ℕ) (hk : 2 ≤ k) :
    (ℓ : A) * q (algebraMap O R x * (ℓ : R) ^ (k - 2)) =
      q (algebraMap O R (x * (ℓ : O) ^ (k - 1))) := by
  rw [← map_natCast q, ← map_mul q]; congr 1
  rw [map_mul, map_pow, map_natCast, mul_left_comm, ← pow_succ', show k - 2 + 1 = k - 1 by omega]

private theorem exists_endRing_of_cuspidal_addHom
    {N M L s p : ℕ} [NeZero L] (hL4 : 4 ≤ L) (hp : p.Prime)
    (hℓLp : ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ M * p → ¬ ℓ ∣ L * p)
    {A : Type} [CommRing A] [Finite A]
    (ψ : ParabolicWeightCore.CuspidalModularSymbols ℤ (Gamma1 L) →+ A)
    (hann_ψ : ∀ c : A, (∀ x, c * ψ x = 0) → c = 0) (hps_A : ((p ^ s : ℕ) : A) = 0)
    (a_val d'_val : ∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ M * p → A)
    (d_val : ∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ M * p → ¬ ℓ ∣ N → A)
    (hψ_T : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓMp : ¬ ℓ ∣ M * p) (x),
      ψ (ParabolicWeightCore.cuspidalHeckeT ℤ L ℓ x) = a_val ℓ hℓ hℓMp * ψ x)
    (hψ_D : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓMp : ¬ ℓ ∣ M * p) (hcopL : Nat.Coprime ℓ L) (x),
      ψ (ParabolicWeightCore.cuspidalDiamond ℤ L (ZMod.unitOfCoprime ℓ hcopL) x) =
        d'_val ℓ hℓ hℓMp * ψ x)
    (hd : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓMp : ¬ ℓ ∣ M * p) (hℓN : ¬ ℓ ∣ N),
      (ℓ : A) * d'_val ℓ hℓ hℓMp = d_val ℓ hℓ hℓMp hℓN)
    (hgal : HasWeightTwoTorsionRealization L s p) :
    ∃ (EndR : Type) (_ : Ring EndR) (_ : Finite EndR) (ι : A →+* EndR)
      (π : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* EndRˣ),
      Function.Injective ι ∧ (∀ (r : A) (a : EndR), ι r * a = a * ι r) ∧
      IsOpen (π.ker : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) ∧
      ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓMp : ¬ ℓ ∣ M * p)
        (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
        Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ π.ker ∧
        ∀ (hℓN : ¬ ℓ ∣ N) (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
          IsArithFrobAt ℤ σ Q →
            (π σ : EndR) ^ 2 - ι (a_val ℓ hℓ hℓMp) * (π σ : EndR) +
              ι (d_val ℓ hℓ hℓMp hℓN) = 0 := by
  have _ : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  let KerL := LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L))
  have _ : Module.Finite ℤ KerL := moduleFinite_ker_cuspOrbitBoundary_gamma1 L
  have _ : Module.Free ℤ KerL := moduleFree_ker_cuspOrbitBoundary_gamma1 hL4
  let ψ_ker : KerL →ₗ[ℤ] A :=
    { toFun := fun x ↦ ψ ((cuspidalModularSymbolsEquivKer L).symm x)
      map_add' := fun _ _ ↦ by rw [map_add, map_add]
      map_smul' := fun k x ↦ by
        rw [map_smul]; exact map_module_zsmul (inferInstance : Module ℤ _) ψ k _ }
  have hann_ker : ∀ c : A, (∀ x : KerL, c * ψ_ker x = 0) → c = 0 := fun c hc ↦
    hann_ψ c fun x ↦ by
      have h : c * ψ ((cuspidalModularSymbolsEquivKer L).symm
          (cuspidalModularSymbolsEquivKer L x)) = 0 := hc (cuspidalModularSymbolsEquivKer L x)
      rwa [LinearEquiv.symm_apply_apply] at h
  let GoodPrime : Type := {ℓ : ℕ // ℓ.Prime ∧ ¬ ℓ ∣ M * p}
  have hcopL : ∀ i : GoodPrime, Nat.Coprime i.1 L := fun i ↦
    i.2.1.coprime_iff_not_dvd.mpr fun hd ↦ hℓLp i.1 i.2.1 i.2.2 (dvd_mul_of_dvd_left hd p)
  let _ : Algebra (ZMod (p ^ s)) A := algebraZModOfNatCastEqZero hps_A
  obtain ⟨T, _, _, _, Φ, ρ_T, heckeT, diam, hρ_open, hdata⟩ := hgal
  have hψ_T_ker : ∀ i : GoodPrime, ψ_ker ∘ₗ kerHeckeT L i.1 = a_val i.1 i.2.1 i.2.2 • ψ_ker :=
    fun i ↦ LinearMap.ext fun x ↦
      (congrArg ψ (cuspidalModularSymbolsEquivKer_symm_kerHeckeT L i.1 x)).trans
        (hψ_T i.1 i.2.1 i.2.2 _)
  have hψ_D_ker : ∀ i : GoodPrime,
      ψ_ker ∘ₗ kerDiamond L (ZMod.unitOfCoprime i.1 (hcopL i)) = d'_val i.1 i.2.1 i.2.2 • ψ_ker :=
    fun i ↦ LinearMap.ext fun x ↦
      (congrArg ψ (cuspidalModularSymbolsEquivKer_symm_kerDiamond L _ x)).trans
        (hψ_D i.1 i.2.1 i.2.2 (hcopL i) _)
  obtain ⟨EndR, hRing, hFin, ι, π, hinj, hcomm, hopen, hker_le, hquad⟩ :=
    exists_endRing_quadratic_of_torsion_data (I := GoodPrime) ψ_ker hann_ker T Φ ρ_T hρ_open
      (fun i ↦ kerHeckeT L i.1) (fun i ↦ kerDiamond L (ZMod.unitOfCoprime i.1 (hcopL i)))
      (fun i ↦ heckeT i.1 i.2.1 (hℓLp i.1 i.2.1 i.2.2))
      (fun i ↦ diam i.1 i.2.1 (hℓLp i.1 i.2.1 i.2.2))
      (fun i ↦ a_val i.1 i.2.1 i.2.2) (fun i ↦ d'_val i.1 i.2.1 i.2.2) (fun i ↦ i.1)
      (fun i t ↦ (hdata i.1 i.2.1 (hℓLp i.1 i.2.1 i.2.2)).1 t)
      (fun i t ↦ (hdata i.1 i.2.1 (hℓLp i.1 i.2.1 i.2.2)).2.1 t)
      (fun i g t ↦ (hdata i.1 i.2.1 (hℓLp i.1 i.2.1 i.2.2)).2.2.1 g t)
      (fun i g t ↦ (hdata i.1 i.2.1 (hℓLp i.1 i.2.1 i.2.2)).2.2.2.1 g t)
      hψ_T_ker hψ_D_ker
  refine ⟨EndR, hRing, hFin, ι, π, hinj, hcomm, hopen, fun ℓ hℓ hℓMp Q _ _ ↦ ?_⟩
  obtain ⟨hinert_T, hfrob_T⟩ := (hdata ℓ hℓ (hℓLp ℓ hℓ hℓMp)).2.2.2.2 Q
  refine ⟨hinert_T.trans hker_le, fun hℓN σ hσ ↦ ?_⟩
  have hq := hquad ⟨ℓ, hℓ, hℓMp⟩ σ (hfrob_T σ hσ)
  rwa [hd ℓ hℓ hℓMp hℓN] at hq

private lemma eval_hecke_eq {M A : Type*} [AddCommGroup M] [Module ℤ M] [CommRing A]
    (ψ : M →ₗ[ℤ] A) (T : Module.End ℤ M) (a : A) (h : ψ ∘ₗ T = a • ψ) (x : M) :
    ψ.toAddMonoidHom (T x) = a * ψ.toAddMonoidHom x := by
  have hx := LinearMap.congr_fun h x
  rwa [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul] at hx

private lemma natCast_eq_zero_of_smul_zero {M A : Type*} [AddCommGroup M] [Module ℤ M]
    [CommRing A] (ψ : M →ₗ[ℤ] A) {n : ℕ} (h : (n : ℤ) • ψ = 0) {x₀ : M} (hx₀ : IsUnit (ψ x₀)) :
    (n : A) = 0 := by
  have hx := LinearMap.congr_fun h x₀
  simp only [LinearMap.smul_apply, LinearMap.zero_apply, zsmul_eq_mul, Int.cast_natCast] at hx
  obtain ⟨u, hu⟩ := hx₀; exact (Units.mul_left_eq_zero u).mp (hu ▸ hx)

private theorem exists_weightTwo_addHom_congruence
    {N M k m : ℕ} [NeZero N] [NeZero M] (hNM : N ∣ M) (hk : 2 ≤ k) (hm : 1 ≤ m)
    (f : HeckeRing.GL2.Newform N (k : ℤ))
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f))) :
    let K := TauCeti.CoefficientField f
    let _ : NumberField K := TauCeti.numberField_CoefficientField f (Int.ofNat_le.mpr hk)
    let p := residuePrime 𝔭
    let 𝒪_𝔭 := 𝔭.adicCompletionIntegers K
    let A_m := 𝒪_𝔭 ⧸ IsLocalRing.maximalIdeal 𝒪_𝔭 ^ m
    let q_m : 𝒪_𝔭 →+* A_m := Ideal.Quotient.mk _
    ∃ (s r : ℕ), m ≤ s ∧ 1 ≤ r ∧
      let L := M * p ^ r
      have _ : NeZero L :=
        ⟨mul_ne_zero (NeZero.ne M) (pow_ne_zero r (prime_residuePrime 𝔭).ne_zero)⟩
      ∃ ψ : ParabolicWeightCore.CuspidalModularSymbols ℤ (Gamma1 L) →+ A_m,
        (∀ c : A_m, (∀ x, c * ψ x = 0) → c = 0) ∧ ((p ^ s : ℕ) : A_m) = 0 ∧
        (∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ M * p → ∀ x,
          ψ (ParabolicWeightCore.cuspidalHeckeT ℤ L ℓ x) =
            q_m (algebraMap (𝓞 K) 𝒪_𝔭 (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ)) *
              ψ x) ∧
        (∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓMp : ¬ ℓ ∣ M * p) (hcopL : Nat.Coprime ℓ L) (x),
          have hcopN : Nat.Coprime ℓ N :=
            hℓ.coprime_iff_not_dvd.mpr fun hd ↦ hℓMp (dvd_mul_of_dvd_left (hd.trans hNM) p)
          ψ (ParabolicWeightCore.cuspidalDiamond ℤ L (ZMod.unitOfCoprime ℓ hcopL) x) =
            q_m (algebraMap (𝓞 K) 𝒪_𝔭
              (Matrix.GeneralLinearGroup.newformCharInt f (ZMod.unitOfCoprime ℓ hcopN)) *
                (ℓ : 𝒪_𝔭) ^ (k - 2)) * ψ x) := by
  let K := TauCeti.CoefficientField f
  let _ : NumberField K := TauCeti.numberField_CoefficientField f (Int.ofNat_le.mpr hk)
  obtain ⟨s, r, hms, hr1, ψ_m, ⟨x₀, hunit_x₀⟩, hann_ψ, hps_ψ, hψ_eig⟩ :=
    ParabolicWeightRestriction.exists_weightTwo_cuspidalModularSymbol_congruence hNM hk hm f 𝔭
  exact ⟨s, r, hms, hr1, ψ_m.toAddMonoidHom, hann_ψ,
    natCast_eq_zero_of_smul_zero ψ_m hps_ψ hunit_x₀,
    fun _ hℓ hℓMp x ↦ eval_hecke_eq ψ_m _ _ (hψ_eig hℓ hℓMp).1 x,
    fun _ hℓ hℓMp _ x ↦ eval_hecke_eq ψ_m _ _ (hψ_eig hℓ hℓMp).2 x⟩

/-- **Target-1 Modular Realization Assembly (`HasModPowQuadraticRealization`)**:
from weight-two `p^s`-torsion Galois-Hecke-Igusa data at every level `L ≥ 5` and exponent `s ≥ 1`,
every weight `k ≥ 2` cuspidal newform `f` of level `N` satisfies
`PseudorepEigenplaneGluing.HasModPowQuadraticRealization f hk 𝔭 M` for every auxiliary level
`M ≥ 5` with `N ∣ M`. -/
theorem hasModPowQuadraticRealization_of_galoisPicZero_data
    {N M k : ℕ} [NeZero N] [NeZero M] (hM5 : 5 ≤ M) (hNM : N ∣ M)
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k)
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f)))
    (hgal : ∀ (L s : ℕ) [NeZero L], 5 ≤ L → 1 ≤ s →
      HasWeightTwoTorsionRealization L s (residuePrime 𝔭)) :
    PseudorepEigenplaneGluing.HasModPowQuadraticRealization f hk 𝔭 M := fun m hm ↦ by
  let K := TauCeti.CoefficientField f
  let _ : NumberField K := TauCeti.numberField_CoefficientField f (Int.ofNat_le.mpr hk)
  let p := residuePrime 𝔭
  have hp : p.Prime := prime_residuePrime 𝔭
  let 𝒪_𝔭 := 𝔭.adicCompletionIntegers K
  let A_m := 𝒪_𝔭 ⧸ IsLocalRing.maximalIdeal 𝒪_𝔭 ^ m
  let q_m : 𝒪_𝔭 →+* A_m := Ideal.Quotient.mk _
  obtain ⟨s, r, hms, _, ψ, hann_ψ, hps_Am, hψ_T, hψ_D⟩ :=
    exists_weightTwo_addHom_congruence hNM hk hm f 𝔭
  let L := M * p ^ r
  have _ : NeZero L := ⟨mul_ne_zero (NeZero.ne M) (pow_ne_zero r hp.ne_zero)⟩
  have hL5 : 5 ≤ L := hM5.trans (Nat.le_mul_of_pos_right M (pow_pos hp.pos r))
  have hℓLp : ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ M * p → ¬ ℓ ∣ L * p := fun ℓ hℓ hℓMp hd ↦ by
    rw [show L * p = M * p ^ (r + 1) by dsimp only [L]; ring] at hd
    exact (hℓ.dvd_mul.mp hd).elim (fun h ↦ hℓMp (dvd_mul_of_dvd_left h p))
      fun h ↦ hℓMp (dvd_mul_of_dvd_right (hℓ.dvd_of_dvd_pow h) M)
  have hcopN : ∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ M * p → Nat.Coprime ℓ N := fun ℓ hℓ hℓMp ↦
    hℓ.coprime_iff_not_dvd.mpr fun hd ↦ hℓMp (dvd_mul_of_dvd_left (hd.trans hNM) p)
  have _ : Finite A_m := finite_quotient_maximalIdeal_pow_adicCompletionIntegers 𝔭 m
  exact exists_endRing_of_cuspidal_addHom (N := N) (M := M) (L := L) (s := s) (p := p) (A := A_m)
    (by omega) hp hℓLp ψ hann_ψ hps_Am
    (fun ℓ _ _ ↦ q_m (algebraMap (𝓞 K) 𝒪_𝔭 (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ)))
    (fun ℓ hℓ hℓMp ↦ q_m (algebraMap (𝓞 K) 𝒪_𝔭
      (Matrix.GeneralLinearGroup.newformCharInt f (ZMod.unitOfCoprime ℓ (hcopN ℓ hℓ hℓMp))) *
      (ℓ : 𝒪_𝔭) ^ (k - 2)))
    (fun ℓ hℓ _ hℓN ↦ q_m (algebraMap (𝓞 K) 𝒪_𝔭
      (Matrix.GeneralLinearGroup.newformCharInt f
        (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) * (ℓ : 𝓞 K) ^ (k - 1))))
    hψ_T hψ_D (fun ℓ hℓ hℓMp _ ↦ ringHom_mul_pow_sub_two q_m _ ℓ k hk)
    (hgal L s hL5 (hm.trans hms))

/-- **Full Modular Galois Assembly from Weight-Two Torsion Data**:
given weight-two `p^s`-torsion Galois-Hecke-Igusa data at every level `L ≥ 5` and exponent `s ≥ 1`,
every weight `k ≥ 2` cuspidal newform `f` of level `N` admits an entrywise continuous, totally odd,
absolutely irreducible `𝔭`-adic Galois representation `Gal(ℚ̄/ℚ) →* GL₂(K_{f, 𝔭})` unramified
outside `N` and `𝔭` with Frobenius trace `a_ℓ(f)` and determinant `χ_f(ℓ) ℓ^{k - 1}` — the exact
conclusion of `HeckeRing.GL2.Newform.exists_galoisRep_adicCompletion` under standard Lean axioms. -/
theorem exists_galoisRep_adicCompletion_of_galoisPicZero_data
    {N k : ℕ} [NeZero N]
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k)
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f)))
    (hgal : ∀ (L s : ℕ) [NeZero L], 5 ≤ L → 1 ≤ s →
      HasWeightTwoTorsionRealization L s (residuePrime 𝔭)) :
    let _ : NumberField (TauCeti.CoefficientField f) :=
      TauCeti.numberField_CoefficientField f (Int.ofNat_le.mpr hk)
    ∃ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
        GL (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f)),
      Continuous (fun σ ↦
        (ρ σ : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f)))) ∧
      Matrix.GeneralLinearGroup.IsTotallyOddRep
        (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ ∧
      Matrix.GeneralLinearGroup.IsAbsIrreducibleOnSubgroup ⊤ ρ ∧
      ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N),
        (ℓ : 𝓞 (TauCeti.CoefficientField f)) ∉ 𝔭.asIdeal →
        ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
          [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
          Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ.ker ∧
          ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
            Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))) =
              algebraMap (TauCeti.CoefficientField f)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))
                (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : TauCeti.CoefficientField f) ∧
            Matrix.det (ρ σ : Matrix (Fin 2) (Fin 2)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))) =
              algebraMap (TauCeti.CoefficientField f)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))
                (Matrix.GeneralLinearGroup.newformCharInt f
                  (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) :
                  TauCeti.CoefficientField f) *
                (ℓ : 𝔭.adicCompletion (TauCeti.CoefficientField f)) ^ (k - 1) :=
  PseudorepEigenplaneGluing.exists_galoisRep_adicCompletion_of_hasModPowQuadraticRealization
    f hk 𝔭 fun _ _ hM5 hNM ↦
      hasModPowQuadraticRealization_of_galoisPicZero_data hM5 hNM f hk 𝔭 hgal

end GaloisRealizationAssembly

end PaperLib.GaloisRepresentation.ModularNewform.ModularSymbolFreeness

end
