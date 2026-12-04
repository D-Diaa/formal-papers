module

public import PaperLib.ModelTheory.Algebra.TameHenselianPCFCore.AnscombeFehmDefinability
public import PaperLib.ModelTheory.Algebra.TameHenselianPCFCore.HahnSeriesRegularity
public import PaperLib.ModelTheory.Algebra.ValuedField
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.HahnSeries.Basic
public import Mathlib.RingTheory.HahnSeries.Multiplication

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AbsoluteIrreducibility
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CafureMatera
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.SchwartzZippel
import PaperLib.ModelTheory.Algebra.ModelCompleteness
import PaperLib.RingTheory.HahnSeries.Henselian
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

/-!
# Existential Closedness in Laurent Series and $\mathbb{Z}$-Largeness of Infinite Algebraic Fields

This module proves that every infinite algebraic extension $F$ of $\mathbb{F}_p$ is existentially
closed in the formal Laurent series field $F(\!(t)\!)$ (combining the regularity and absolutely
irreducible generator results of `HahnSeriesRegularity` with finite-field descent and the
Cafure–Matera Lang–Weil hypersurface bound), and consequently that every infinite algebraic
extension of $\mathbb{F}_p$ is $\mathbb{Z}$-large.

All results are proved under standard Lean axioms.

## Main declarations

- `Field.existentiallyClosed_hahnSeries_of_infinite_isAlgebraic_zmod`: any infinite algebraic
  extension `F` of `ZMod p` is existentially closed in `HahnSeries ℤ F`.
- `Field.isZLarge_of_infinite_isAlgebraic_zmod_unconditional`: unconditional proof that every
  infinite algebraic extension of `ZMod p` is $\mathbb{Z}$-large.
- `Field.isZLarge_algebraicClosure_zmod`, `Field.not_isZLarge_zmod`: concrete positive and negative
  witnesses showing sharpness of the `[Infinite F]` hypothesis.
-/

public section

noncomputable section

universe u

open FirstOrder FirstOrder.Language FirstOrder.ValuedField Polynomial MvPolynomial

open Field
open PaperLib.HahnSeries

namespace PaperLib.Field

/-! ### 1. Reducing Existential $\mathcal{L}_{\mathrm{ring}}$-Formulas to Polynomial Systems -/

private def ringTermToMvPoly {F : Type u} [_root_.CommRing F] {m : ℕ} :
    Language.ring.Term (F ⊕ Fin m) → MvPolynomial (Fin m) F
  | .var (Sum.inl c) => MvPolynomial.C c
  | .var (Sum.inr i) => MvPolynomial.X i
  | .func .add ts => ringTermToMvPoly (ts 0) + ringTermToMvPoly (ts 1)
  | .func .mul ts => ringTermToMvPoly (ts 0) * ringTermToMvPoly (ts 1)
  | .func .neg ts => -ringTermToMvPoly (ts 0)
  | .func .zero _ => 0
  | .func .one _ => 1

private lemma realize_ringTermToMvPoly {F K : Type*} [_root_.CommRing F] [_root_.CommRing K]
    [Algebra F K] {m : ℕ} (a : Fin m → K) (t : Language.ring.Term (F ⊕ Fin m)) :
    @Term.realize Language.ring K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _
      (Sum.elim (algebraMap F K) a) t = MvPolynomial.aeval a (ringTermToMvPoly t) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  open FirstOrder.Ring.CompatibleRing in
  induction t with
  | var z => cases z <;> simp [ringTermToMvPoly]
  | func g ts ih =>
      rw [Term.realize_func]
      cases g with
      | add => simp [ringTermToMvPoly, funMap_add, ih 0, ih 1]
      | mul => simp [ringTermToMvPoly, funMap_mul, ih 0, ih 1]
      | neg => simp [ringTermToMvPoly, funMap_neg, ih 0]
      | zero => simp [ringTermToMvPoly, funMap_zero]
      | one => simp [ringTermToMvPoly, funMap_one]

private lemma realize_ringTermToMvPoly_id {F : Type u} [_root_.CommRing F] {m : ℕ}
    (b : Fin m → F) (t : Language.ring.Term (F ⊕ Fin m)) :
    @Term.realize Language.ring F (FirstOrder.Ring.compatibleRingOfRing F).toStructure _
      (Sum.elim id b) t = MvPolynomial.eval b (ringTermToMvPoly t) := by
  have h := realize_ringTermToMvPoly (F := F) (K := F) b t
  rw [MvPolynomial.aeval_def, Algebra.algebraMap_self] at h
  exact h

private lemma exists_poly_system_of_isQF {F K : Type u} [_root_.Field F] [_root_.Field K]
    [Algebra F K] {m : ℕ} {ψ : Language.ring.BoundedFormula F m} (hψ : ψ.IsQF) (a : Fin m → K) :
    ∃ eqs neqs : Finset (MvPolynomial (Fin m) F),
      (∀ p ∈ eqs, MvPolynomial.aeval a p = 0) ∧
      (∀ q ∈ neqs, MvPolynomial.aeval a q ≠ 0) ∧
      ∀ b : Fin m → F,
        (∀ p ∈ eqs, MvPolynomial.eval b p = 0) →
        (∀ q ∈ neqs, MvPolynomial.eval b q ≠ 0) →
        (@BoundedFormula.Realize Language.ring F
            (FirstOrder.Ring.compatibleRingOfRing F).toStructure _ _ ψ id b ↔
          @BoundedFormula.Realize Language.ring K
            (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ _ ψ (algebraMap F K) a) := by
  classical
  induction hψ with
  | falsum => exact ⟨∅, ∅, by simp, by simp, fun _ _ _ ↦ Iff.rfl⟩
  | of_isAtomic h =>
      cases h with
      | equal t₁ t₂ =>
          let _ := (FirstOrder.Ring.compatibleRingOfRing F).toStructure
          let _ := (FirstOrder.Ring.compatibleRingOfRing K).toStructure
          let p := ringTermToMvPoly t₁ - ringTermToMvPoly t₂
          by_cases hp : MvPolynomial.aeval a p = 0
          · refine ⟨{p}, ∅, by simpa using hp, by simp, fun b hEq _ ↦ ?_⟩
            have hK : @BoundedFormula.Realize Language.ring K
                (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ _ (t₁ =' t₂)
                (algebraMap F K) a := by
              rw [BoundedFormula.realize_bdEqual, realize_ringTermToMvPoly,
                realize_ringTermToMvPoly]
              exact sub_eq_zero.mp (by simpa [p] using hp)
            have hF : @BoundedFormula.Realize Language.ring F
                (FirstOrder.Ring.compatibleRingOfRing F).toStructure _ _ (t₁ =' t₂) id b := by
              rw [BoundedFormula.realize_bdEqual, realize_ringTermToMvPoly_id,
                realize_ringTermToMvPoly_id]
              exact sub_eq_zero.mp (by simpa [p] using hEq p (Finset.mem_singleton_self p))
            exact iff_of_true hF hK
          · refine ⟨∅, {p}, by simp, by simpa using hp, fun b _ hNeq ↦ ?_⟩
            have hK : ¬ @BoundedFormula.Realize Language.ring K
                (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ _ (t₁ =' t₂)
                (algebraMap F K) a := by
              rw [BoundedFormula.realize_bdEqual, realize_ringTermToMvPoly,
                realize_ringTermToMvPoly]
              exact fun heq ↦ hp (by simp [p, heq])
            have hF : ¬ @BoundedFormula.Realize Language.ring F
                (FirstOrder.Ring.compatibleRingOfRing F).toStructure _ _ (t₁ =' t₂) id b := by
              rw [BoundedFormula.realize_bdEqual, realize_ringTermToMvPoly_id,
                realize_ringTermToMvPoly_id]
              exact fun heq ↦ hNeq p (Finset.mem_singleton_self p) (by simp [p, heq])
            exact iff_of_false hF hK
      | rel r _ => exact Empty.elim r
  | imp _ _ ih₁ ih₂ =>
      obtain ⟨e₁, n₁, he₁, hn₁, h₁⟩ := ih₁
      obtain ⟨e₂, n₂, he₂, hn₂, h₂⟩ := ih₂
      refine ⟨e₁ ∪ e₂, n₁ ∪ n₂, fun p hp ↦ ?_, fun q hq ↦ ?_, fun b hEq hNeq ↦ ?_⟩
      · rcases Finset.mem_union.mp hp with hp | hp
        · exact he₁ p hp
        · exact he₂ p hp
      · rcases Finset.mem_union.mp hq with hq | hq
        · exact hn₁ q hq
        · exact hn₂ q hq
      · let _ := (FirstOrder.Ring.compatibleRingOfRing F).toStructure
        let _ := (FirstOrder.Ring.compatibleRingOfRing K).toStructure
        rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp]
        exact imp_congr
          (h₁ b (fun p hp ↦ hEq p (Finset.mem_union_left _ hp))
            (fun q hq ↦ hNeq q (Finset.mem_union_left _ hq)))
          (h₂ b (fun p hp ↦ hEq p (Finset.mem_union_right _ hp))
            (fun q hq ↦ hNeq q (Finset.mem_union_right _ hq)))

/-! ### 2. Finite-Field Descent, Cafure–Matera, and Polynomial-System Transfer -/

private lemma finSuccEquiv_map {k L : Type*} [CommSemiring k] [CommSemiring L] (f : k →+* L)
    (r : ℕ) (P : MvPolynomial (Fin (r + 1)) k) :
    MvPolynomial.finSuccEquiv L r (MvPolynomial.map f P) =
      (MvPolynomial.finSuccEquiv k r P).map (MvPolynomial.map f) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      simp [MvPolynomial.finSuccEquiv_apply, Polynomial.map_C]
  | add p q hp hq =>
      simp [map_add, hp, hq]
  | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.map_X, hp, Polynomial.map_mul]
      congr 1
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [MvPolynomial.finSuccEquiv_X_zero]
      · simp [MvPolynomial.finSuccEquiv_X_succ]

private lemma eval_finSuccEquiv_symm {R : Type*} [CommSemiring R] {r : ℕ}
    (Q : Polynomial (MvPolynomial (Fin r) R)) (y : R) (x : Fin r → R) :
    MvPolynomial.eval (Fin.cons y x) ((MvPolynomial.finSuccEquiv R r).symm Q) =
      (Q.map (MvPolynomial.eval x)).eval y := by
  have hmain : ∀ P : MvPolynomial (Fin (r + 1)) R,
      MvPolynomial.eval (Fin.cons y x) P =
        ((MvPolynomial.finSuccEquiv R r P).map (MvPolynomial.eval x)).eval y := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
        simp [MvPolynomial.finSuccEquiv_apply, Polynomial.map_C]
    | add p q hp hq =>
        simp [map_add, hp, hq]
    | mul_X p i hp =>
        simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]
        congr 1
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [MvPolynomial.finSuccEquiv_X_zero]
        · simp [MvPolynomial.finSuccEquiv_X_succ]
  simpa using hmain ((MvPolynomial.finSuccEquiv R r).symm Q)

private lemma exists_finite_subfield_card_gt {p : ℕ} [Fact p.Prime] {F : Type u}
    [_root_.Field F] [Infinite F] [Algebra (ZMod p) F] [Algebra.IsAlgebraic (ZMod p) F]
    (T : Finset F) (M : ℕ) :
    ∃ E : IntermediateField (ZMod p) F, Finite E ∧ (∀ c ∈ T, c ∈ E) ∧ M < Nat.card E := by
  classical
  obtain ⟨S, -, hScard⟩ := (Set.infinite_univ (α := F)).exists_subset_card_eq (M + 1)
  let E : IntermediateField (ZMod p) F :=
    IntermediateField.adjoin (ZMod p) ((T ∪ S : Finset F) : Set F)
  have hfin_dim : FiniteDimensional (ZMod p) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hfin : Finite E := Module.finite_of_finite (ZMod p)
  refine ⟨E, hfin, fun c hc ↦ IntermediateField.subset_adjoin (ZMod p) _
      (Finset.mem_coe.mpr (Finset.mem_union_left S hc)), ?_⟩
  have hinj : Function.Injective (fun x : S ↦ (⟨x.1, IntermediateField.subset_adjoin (ZMod p) _
      (Finset.mem_coe.mpr (Finset.mem_union_right T x.2))⟩ : E)) :=
    fun a b h ↦ Subtype.ext (congrArg (Subtype.val : E → F) h)
  have hle : Nat.card S ≤ Nat.card E := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, hScard] at hle
  omega

/-- Descend a polynomial in `MvPolynomial σ F` to a subfield `E` containing all its coefficients. -/
private lemma exists_mvPoly_descent {F : Type u} [_root_.Field F] {σ : Type*}
    (E : Subfield F) (f : MvPolynomial σ F) (hf : ∀ m ∈ f.support, f.coeff m ∈ E) :
    ∃ fE : MvPolynomial σ E, fE.map E.subtype = f := by
  classical
  refine ⟨∑ m ∈ f.support.attach, MvPolynomial.monomial m.1 ⟨f.coeff m.1, hf m.1 m.2⟩, ?_⟩
  rw [map_sum]
  conv_rhs => rw [f.as_sum, ← Finset.sum_attach f.support]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MvPolynomial.map_monomial]; rfl

/-- Over an infinite algebraic extension `F` of `ZMod p`, any absolutely irreducible hypersurface
`H ∈ F[X_0, ..., X_r]` monic in `X_0` of positive degree `d` admits an `F`-rational point outside
the vanishing locus of any nonzero `D ∈ F[X_1, ..., X_r]`. -/
private lemma exists_point_hypersurface_ne_zero {p : ℕ} [Fact p.Prime] {F : Type u}
    [_root_.Field F] [Infinite F] [Algebra (ZMod p) F] [Algebra.IsAlgebraic (ZMod p) F]
    {r : ℕ} (hr : 1 ≤ r)
    (H_poly : Polynomial (MvPolynomial (Fin r) F))
    (hH_mon : H_poly.Monic) (hd_pos : 0 < H_poly.natDegree)
    (hH_abs : ((MvPolynomial.finSuccEquiv F r).symm H_poly).IsAbsolutelyIrreducible)
    (D : MvPolynomial (Fin r) F) (hD0 : D ≠ 0) :
    ∃ (x : Fin r → F) (y : F), (H_poly.map (MvPolynomial.eval x)).eval y = 0 ∧
      MvPolynomial.eval x D ≠ 0 := by
  classical
  set H : MvPolynomial (Fin (r + 1)) F := (MvPolynomial.finSuccEquiv F r).symm H_poly
  set δ := H.totalDegree
  set d := H_poly.natDegree
  obtain ⟨C, hC0, hLW⟩ := MvPolynomial.exists_langWeil_constant.{u} (Fin (r + 1)) δ
  let T : Finset F := H.support.image H.coeff ∪ D.support.image D.coeff
  let M : ℕ := (Nat.ceil C + d * D.totalDegree + 2) ^ 2
  obtain ⟨E, hEfin, hTE, hMlt⟩ := exists_finite_subfield_card_gt (p := p) T M
  let _ : Fintype E := Fintype.ofFinite E
  have hq_gt : M < Fintype.card E := by rwa [Nat.card_eq_fintype_card] at hMlt
  have hHE_ex : ∃ H_E : MvPolynomial (Fin (r + 1)) E, H_E.map E.toSubfield.subtype = H :=
    exists_mvPoly_descent E.toSubfield H fun m hm ↦
      hTE (H.coeff m) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm))
  have hDE_ex : ∃ D_E : MvPolynomial (Fin r) E, D_E.map E.toSubfield.subtype = D :=
    exists_mvPoly_descent E.toSubfield D fun m hm ↦
      hTE (D.coeff m) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm))
  obtain ⟨H_E, hHE_map⟩ := hHE_ex
  obtain ⟨D_E, hDE_map⟩ := hDE_ex
  have hE_alg : algebraMap E F = E.toSubfield.subtype := rfl
  have hHE_abs : H_E.IsAbsolutelyIrreducible :=
    (MvPolynomial.isAbsolutelyIrreducible_map_iff (k := E) (L := F) (f := H_E)).mp (by
      simpa [hE_alg, hHE_map] using hH_abs)
  have hHE_deg : H_E.totalDegree = δ := by
    have := MvPolynomial.totalDegree_map_algebraMap (F := E) (K := F) H_E
    simpa [hE_alg, hHE_map] using this.symm
  have hDE_ne : D_E ≠ 0 := fun h0 ↦ hD0 (by rw [← hDE_map, h0, map_zero])
  have hDE_deg : D_E.totalDegree = D.totalDegree := by
    have := MvPolynomial.totalDegree_map_algebraMap (F := E) (K := F) D_E
    simpa [hE_alg, hDE_map] using this.symm
  let H_E_poly : Polynomial (MvPolynomial (Fin r) E) := MvPolynomial.finSuccEquiv E r H_E
  have hHE_poly_map : H_E_poly.map (MvPolynomial.map E.toSubfield.subtype) = H_poly :=
    (finSuccEquiv_map E.toSubfield.subtype r H_E).symm.trans (by
      rw [hHE_map, AlgEquiv.apply_symm_apply])
  have hHE_poly_deg : H_E_poly.natDegree = d := by
    rw [show d = H_poly.natDegree from rfl, ← hHE_poly_map, Polynomial.natDegree_map_eq_of_injective
      (MvPolynomial.map_injective E.toSubfield.subtype E.toSubfield.subtype_injective)]
  have hHE_poly_mon : H_E_poly.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hHE_poly_deg]
    apply MvPolynomial.map_injective E.toSubfield.subtype E.toSubfield.subtype_injective
    rw [← Polynomial.coeff_map, hHE_poly_map, map_one]; exact hH_mon.coeff_natDegree
  set q := Fintype.card E
  let Z_H : Finset (Fin (r + 1) → E) := Finset.univ.filter fun v ↦ MvPolynomial.eval v H_E = 0
  let Z_bad : Finset (Fin (r + 1) → E) :=
    Z_H.filter fun v ↦ MvPolynomial.eval (v ∘ Fin.succ) D_E = 0
  let Z_D : Finset (Fin r → E) := Finset.univ.filter fun x ↦ MvPolynomial.eval x D_E = 0
  have hZD_card : Z_D.card ≤ D.totalDegree * q ^ (r - 1) := by
    have hSZ := MvPolynomial.card_affineZero_le_totalDegree_mul_pow (L := E) (σ := Fin r) hDE_ne
    have hcard_eq : Z_D.card = Fintype.card {x : Fin r → E // MvPolynomial.eval x D_E = 0} := by
      rw [Fintype.card_subtype]
    simpa [hcard_eq, hDE_deg, Fintype.card_fin] using hSZ
  have hZbad_card : Z_bad.card ≤ d * (D.totalDegree * q ^ (r - 1)) := by
    have hfiber : ∀ x ∈ Z_D, (Z_bad.filter fun v ↦ v ∘ Fin.succ = x).card ≤ d := by
      intro x _
      let fx : Polynomial E := H_E_poly.map (MvPolynomial.eval x)
      have hfx_mon : fx.Monic := hHE_poly_mon.map _
      have hfx_deg : fx.natDegree = d := by rw [hHE_poly_mon.natDegree_map, hHE_poly_deg]
      have hinj : Set.InjOn (fun v : Fin (r + 1) → E ↦ v 0)
          (Z_bad.filter fun v ↦ v ∘ Fin.succ = x : Set (Fin (r + 1) → E)) := by
        intro v₁ hv₁ v₂ hv₂ h0
        have h1 : v₁ ∘ Fin.succ = x := (Finset.mem_filter.mp hv₁).2
        have h2 : v₂ ∘ Fin.succ = x := (Finset.mem_filter.mp hv₂).2
        funext i; refine Fin.cases h0 (fun j ↦ ?_) i
        exact (congrFun h1 j).trans (congrFun h2 j).symm
      have hsub : (Z_bad.filter fun v ↦ v ∘ Fin.succ = x).image (fun v ↦ v 0) ⊆
          fx.roots.toFinset := by
        intro y hy
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
        have hv_bad := (Finset.mem_filter.mp hv).1
        have hv_x : v ∘ Fin.succ = x := (Finset.mem_filter.mp hv).2
        have hv_H : MvPolynomial.eval v H_E = 0 :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hv_bad).1).2
        have hv_cons : Fin.cons (v 0) x = v := by
          funext i; refine Fin.cases rfl (fun j ↦ ?_) i; exact (congrFun hv_x j).symm
        have hroot : fx.IsRoot (v 0) := by
          change (H_E_poly.map (MvPolynomial.eval x)).eval (v 0) = 0
          rw [← eval_finSuccEquiv_symm, AlgEquiv.symm_apply_apply, hv_cons, hv_H]
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hfx_mon.ne_zero).mpr hroot)
      calc (Z_bad.filter fun v ↦ v ∘ Fin.succ = x).card
          = ((Z_bad.filter fun v ↦ v ∘ Fin.succ = x).image (fun v ↦ v 0)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ fx.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ fx.roots.card := Multiset.toFinset_card_le _
        _ ≤ fx.natDegree := Polynomial.card_roots' fx
        _ = d := hfx_deg
    have hmaps : ∀ v ∈ Z_bad, v ∘ Fin.succ ∈ Z_D := fun v hv ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
    calc Z_bad.card
        = ∑ x ∈ Z_D, (Z_bad.filter fun v ↦ v ∘ Fin.succ = x).card :=
          Finset.card_eq_sum_card_fiberwise hmaps
      _ ≤ ∑ _x ∈ Z_D, d := Finset.sum_le_sum hfiber
      _ = Z_D.card * d := by simp
      _ = d * Z_D.card := mul_comm _ _
      _ ≤ d * (D.totalDegree * q ^ (r - 1)) := Nat.mul_le_mul_left d hZD_card
  have hZH_eq : Z_H.card = MvPolynomial.affineHypersurfaceCard E H_E := by
    rw [MvPolynomial.affineHypersurfaceCard_eq_natCard, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have hLW_E := hLW E H_E hHE_deg hHE_abs
  have hZH_ge :
      (q : ℝ) ^ r - C * ((q : ℝ) ^ (r - 1) * Real.sqrt (q : ℝ)) ≤ (Z_H.card : ℝ) := by
    have hcard_fin : Fintype.card (Fin (r + 1)) = r + 1 := Fintype.card_fin (r + 1)
    have hrpow : (q : ℝ) ^ ((Fintype.card (Fin (r + 1)) : ℝ) - 3 / 2) =
        (q : ℝ) ^ (r - 1) * Real.sqrt (q : ℝ) := by
      rw [hcard_fin]
      have hr2 : 2 ≤ r + 1 := by omega
      simpa using MvPolynomial.natCast_rpow_sub_three_div_two (q := q) (d := r + 1) hr2
    rw [hrpow, ← hZH_eq, hcard_fin, Nat.add_sub_cancel] at hLW_E
    linarith only [(abs_le.mp hLW_E).1]
  have hZbad_lt_ZH : Z_bad.card < Z_H.card := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow_pos : (0 : ℝ) < (q : ℝ) ^ (r - 1) := pow_pos hq_pos _
    have hsqrt_gt : (Nat.ceil C + d * D.totalDegree + 2 : ℝ) < Real.sqrt (q : ℝ) := by
      have hM_lt_R : ((Nat.ceil C + d * D.totalDegree + 2 : ℝ) ^ 2) < (q : ℝ) := by
        exact_mod_cast hq_gt
      have hsq : Real.sqrt ((Nat.ceil C + d * D.totalDegree + 2 : ℝ) ^ 2) < Real.sqrt (q : ℝ) :=
        Real.sqrt_lt_sqrt (sq_nonneg _) hM_lt_R
      rwa [Real.sqrt_sq (by positivity)] at hsq
    have hC_le : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
    have hq_eq : (q : ℝ) = Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) :=
      (Real.mul_self_sqrt hq_pos.le).symm
    have hstep : C * Real.sqrt (q : ℝ) + (d * D.totalDegree : ℝ) < (q : ℝ) := by
      have hceil0 : (0 : ℝ) ≤ (Nat.ceil C : ℝ) := Nat.cast_nonneg _
      have hdD0 : (0 : ℝ) ≤ (d : ℝ) * (D.totalDegree : ℝ) := by positivity
      have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (q : ℝ) := by linarith only [hsqrt_gt, hceil0, hdD0]
      have hsqrt_pos : (0 : ℝ) < Real.sqrt (q : ℝ) := by linarith only [hsqrt_ge1]
      have h1 : (C + (d : ℝ) * (D.totalDegree : ℝ)) * Real.sqrt (q : ℝ) <
          Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) :=
        mul_lt_mul_of_pos_right (by linarith only [hsqrt_gt, hC_le]) hsqrt_pos
      have h2 : (d : ℝ) * (D.totalDegree : ℝ) ≤ (d : ℝ) * (D.totalDegree : ℝ) * Real.sqrt (q : ℝ) :=
        le_mul_of_one_le_right hdD0 hsqrt_ge1
      linarith only [hq_eq, h1, h2]
    have hmul := mul_lt_mul_of_pos_left hstep hpow_pos
    have hqr : (q : ℝ) ^ (r - 1) * (q : ℝ) = (q : ℝ) ^ r := by
      rw [← pow_succ, Nat.sub_add_cancel hr]
    have hbad_R : (Z_bad.card : ℝ) ≤ (d * D.totalDegree : ℝ) * (q : ℝ) ^ (r - 1) := by
      have h1 : (Z_bad.card : ℝ) ≤ ((d * (D.totalDegree * q ^ (r - 1)) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hZbad_card
      push_cast at h1; linarith only [h1]
    have hlt_R : (Z_bad.card : ℝ) < (Z_H.card : ℝ) := by
      have hmul' : C * ((q : ℝ) ^ (r - 1) * Real.sqrt (q : ℝ)) +
          (d * D.totalDegree : ℝ) * (q : ℝ) ^ (r - 1) < (q : ℝ) ^ r := by
        rw [← hqr]; linarith only [hmul]
      linarith only [hZH_ge, hbad_R, hmul']
    exact_mod_cast hlt_R
  obtain ⟨v, hv⟩ : (Z_H \ Z_bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    exact not_lt_of_ge (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)) hZbad_lt_ZH
  obtain ⟨hvH, hvnot⟩ := Finset.mem_sdiff.mp hv
  have hvH0 : MvPolynomial.eval v H_E = 0 := (Finset.mem_filter.mp hvH).2
  have hvD0 : MvPolynomial.eval (v ∘ Fin.succ) D_E ≠ 0 := fun h0 ↦
    hvnot (Finset.mem_filter.mpr ⟨hvH, h0⟩)
  let x : Fin r → F := fun j ↦ (v j.succ : F)
  let y : F := (v 0 : F)
  refine ⟨x, y, ?_, ?_⟩
  · have hcons : Fin.cons y x = fun i ↦ (v i : F) := by
      funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    rw [← eval_finSuccEquiv_symm, hcons]
    change MvPolynomial.eval (fun i ↦ (v i : F)) H = 0
    rw [← hHE_map, MvPolynomial.eval_map]
    have hev := MvPolynomial.hom_eval₂ H_E (RingHom.id E) E.toSubfield.subtype v
    rw [RingHom.comp_id] at hev
    exact hev.symm.trans (by
      change E.toSubfield.subtype (MvPolynomial.eval v H_E) = 0; rw [hvH0, map_zero])
  · rw [← hDE_map, MvPolynomial.eval_map]
    have hev := MvPolynomial.hom_eval₂ D_E (RingHom.id E) E.toSubfield.subtype (v ∘ Fin.succ)
    rw [RingHom.comp_id] at hev
    intro h0
    exact hvD0 (E.toSubfield.subtype_injective (by
      change E.toSubfield.subtype (MvPolynomial.eval (v ∘ Fin.succ) D_E) = E.toSubfield.subtype 0
      rw [map_zero]; exact hev.trans h0))

private lemma exists_cleared_denominators_of_monic_generator {F L : Type u}
    [_root_.Field F] [_root_.Field L] [Algebra F L] {n r : ℕ}
    (u : Fin r → L) (hu_indep : AlgebraicIndependent F u) (w : L)
    (hw_top : IntermediateField.adjoin (IntermediateField.adjoin F (Set.range u))
      ({w} : Set L) = ⊤)
    [Algebra.IsAlgebraic (IntermediateField.adjoin F (Set.range u)) L] (a : Fin n → L) :
    ∃ (D : MvPolynomial (Fin r) F) (N_a : Fin n → Polynomial (MvPolynomial (Fin r) F)),
      D ≠ 0 ∧ ∀ i : Fin n,
        ((N_a i).map (MvPolynomial.aeval u).toRingHom).eval w = MvPolynomial.aeval u D * a i := by
  classical
  let K : IntermediateField F L := IntermediateField.adjoin F (Set.range u)
  let R := MvPolynomial (Fin r) F
  let φ_R : R →ₐ[F] L := MvPolynomial.aeval u
  have hφR_inj : Function.Injective φ_R := algebraicIndependent_iff_injective_aeval.mp hu_indep
  let φ_K : R →ₐ[F] K := MvPolynomial.aeval fun j ↦
    (⟨u j, IntermediateField.subset_adjoin F _ (Set.mem_range_self j)⟩ : K)
  have hφK_val : ∀ f : R, (φ_K f : L) = φ_R f := fun f ↦ by
    have hcomp : K.val.comp φ_K = φ_R := by ext j; simp [φ_K, φ_R]
    exact AlgHom.congr_fun hcomp f
  let liftK : FractionRing R →ₐ[F] L := IsFractionRing.liftAlgHom hφR_inj
  have hliftK_range : liftK.fieldRange = K := by
    rw [IsFractionRing.liftAlgHom_fieldRange_eq_of_range_eq hφR_inj]
    exact MvPolynomial.aeval_range u
  let eK : FractionRing R ≃ₐ[F] K :=
    (AlgEquiv.ofInjectiveField liftK).trans (IntermediateField.equivOfEq hliftK_range)
  have heK_alg : ∀ f : R, eK (algebraMap R (FractionRing R) f) = φ_K f := fun f ↦
    Subtype.ext (by
      change liftK (algebraMap R (FractionRing R) f) = (φ_K f : L)
      rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap, hφK_val]; rfl)
  have ha_poly : ∀ i : Fin n, ∃ g : Polynomial K, Polynomial.aeval w g = a i := fun i ↦ by
    have hmem : a i ∈ Algebra.adjoin K ({w} : Set L) := by
      rw [(IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic w)).mp hw_top]; trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval K w] at hmem
    exact hmem
  choose g_a hg_a using ha_poly
  have hden_a : ∀ i : Fin n, ∀ k ∈ (g_a i).support, ∃ s : R, s ≠ 0 ∧ ∃ c : R,
      eK.symm ((g_a i).coeff k) * algebraMap R (FractionRing R) s =
        algebraMap R (FractionRing R) c := fun i k _ ↦ by
    obtain ⟨⟨c, ⟨s, hs⟩⟩, hcs⟩ := IsLocalization.surj (nonZeroDivisors R)
      (eK.symm ((g_a i).coeff k))
    exact ⟨s, mem_nonZeroDivisors_iff_ne_zero.mp hs, c, hcs⟩
  choose sa hsa ca hca using hden_a
  let D : R := ∏ i : Fin n, ∏ k ∈ (g_a i).support.attach, sa i k.1 k.2
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ hsa i k.1 k.2
  have hD_clear : ∀ i : Fin n, ∃ N : Polynomial R,
      (N.map φ_R.toRingHom).eval w = φ_R D * a i := fun i ↦ by
    have hcoeff_clear : ∀ k (hk : k ∈ (g_a i).support), ∃ c : R,
        φ_K c = φ_K D * (g_a i).coeff k := fun k hk ↦ by
      let rest_i : R := ∏ j ∈ Finset.univ.erase i, ∏ l ∈ (g_a j).support.attach, sa j l.1 l.2
      let rest_k : R := ∏ l ∈ (g_a i).support.attach.erase ⟨k, hk⟩, sa i l.1 l.2
      refine ⟨ca i k hk * (rest_k * rest_i), ?_⟩
      apply eK.symm.injective
      rw [← heK_alg, AlgEquiv.symm_apply_apply, map_mul eK.symm, ← heK_alg,
        AlgEquiv.symm_apply_apply]
      have hDsplit : D = (sa i k hk * rest_k) * rest_i := by
        have h1 : D = (∏ l ∈ (g_a i).support.attach, sa i l.1 l.2) * rest_i :=
          (Finset.mul_prod_erase Finset.univ
            (fun j ↦ ∏ l ∈ (g_a j).support.attach, sa j l.1 l.2) (Finset.mem_univ i)).symm
        have h2 : (∏ l ∈ (g_a i).support.attach, sa i l.1 l.2) = sa i k hk * rest_k :=
          (Finset.mul_prod_erase (g_a i).support.attach (fun l ↦ sa i l.1 l.2)
            (Finset.mem_attach _ ⟨k, hk⟩)).symm
        rw [h1, h2]
      rw [hDsplit, map_mul, map_mul, map_mul, map_mul]
      linear_combination (algebraMap R (FractionRing R) rest_k *
        algebraMap R (FractionRing R) rest_i) * (hca i k hk).symm
    choose cN hcN using hcoeff_clear
    let N : Polynomial R := ∑ k ∈ (g_a i).support.attach, Polynomial.monomial k.1 (cN k.1 k.2)
    refine ⟨N, ?_⟩
    rw [← hg_a i, Polynomial.aeval_eq_sum_range, Finset.mul_sum]
    have hN_map : N.map φ_R.toRingHom =
        ∑ k ∈ (g_a i).support.attach, Polynomial.monomial k.1 (φ_R (cN k.1 k.2)) := by
      simp [N, Polynomial.map_sum, Polynomial.map_monomial]
    rw [hN_map, ← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom]
    have hsum_supp : ∑ k ∈ (g_a i).support.attach,
          (Polynomial.monomial k.1 (φ_R (cN k.1 k.2))).eval w =
        ∑ k ∈ (g_a i).support, φ_R D * ((g_a i).coeff k • w ^ k) := by
      rw [← Finset.sum_attach (g_a i).support]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.eval_monomial, ← hφK_val, hcN k.1 k.2, MulMemClass.coe_mul, hφK_val,
        Algebra.smul_def, mul_assoc]; rfl
    rw [hsum_supp]
    exact Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp k hk)))
      (fun k _ hk ↦ by simp [Polynomial.notMem_support_iff.mp hk])
  choose N_a hN_a using hD_clear
  exact ⟨D, N_a, hD0, hN_a⟩

private lemma dvd_of_eval_map_eq_zero {F L : Type u} [_root_.Field F] [_root_.Field L]
    [Algebra F L] {r : ℕ} (u : Fin r → L) (hu_indep : AlgebraicIndependent F u) (w : L)
    (H_poly : Polynomial (MvPolynomial (Fin r) F)) (hH_mon : H_poly.Monic)
    (hH_K_eq : H_poly.map (MvPolynomial.aeval fun j ↦
      (⟨u j, IntermediateField.subset_adjoin F _ (Set.mem_range_self j)⟩ :
        IntermediateField.adjoin F (Set.range u))).toRingHom =
      minpoly (IntermediateField.adjoin F (Set.range u)) w)
    (Q : Polynomial (MvPolynomial (Fin r) F))
    (hQ : (Q.map (MvPolynomial.aeval u).toRingHom).eval w = 0) : H_poly ∣ Q := by
  let K : IntermediateField F L := IntermediateField.adjoin F (Set.range u)
  let R := MvPolynomial (Fin r) F
  let φ_R : R →ₐ[F] L := MvPolynomial.aeval u
  have hφR_inj : Function.Injective φ_R := algebraicIndependent_iff_injective_aeval.mp hu_indep
  let φ_K : R →ₐ[F] K := MvPolynomial.aeval fun j ↦
    (⟨u j, IntermediateField.subset_adjoin F _ (Set.mem_range_self j)⟩ : K)
  have hφK_val : ∀ f : R, (φ_K f : L) = φ_R f := fun f ↦
    AlgHom.congr_fun (by ext j; simp [φ_K, φ_R] : K.val.comp φ_K = φ_R) f
  have hφK_inj : Function.Injective φ_K := fun _ _ h ↦ hφR_inj (by rw [← hφK_val, ← hφK_val, h])
  have hrem_zero : Q %ₘ H_poly = 0 := by
    apply Polynomial.map_injective φ_K.toRingHom hφK_inj; rw [Polynomial.map_zero]
    have hdiv : Q = H_poly * (Q /ₘ H_poly) + Q %ₘ H_poly :=
      (Polynomial.modByMonic_add_div Q H_poly).symm.trans (add_comm _ _)
    have hH_K_eq' : H_poly.map φ_K.toRingHom = minpoly K w := hH_K_eq
    have hdiv_map := congrArg (Polynomial.map φ_K.toRingHom) hdiv
    simp only [Polynomial.map_add, Polynomial.map_mul, hH_K_eq'] at hdiv_map
    have hrootK : Polynomial.aeval w (Q.map φ_K.toRingHom) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map,
        show (algebraMap K L).comp φ_K.toRingHom = φ_R.toRingHom from RingHom.ext hφK_val,
        ← Polynomial.eval_map, hQ]
    have hdvdK : minpoly K w ∣ (Q %ₘ H_poly).map φ_K.toRingHom := by
      have hd1 := minpoly.dvd K w hrootK; rw [hdiv_map] at hd1
      exact (dvd_add_right (dvd_mul_right _ _)).mp hd1
    by_contra hne
    have hdeg_lt : ((Q %ₘ H_poly).map φ_K.toRingHom).degree < (minpoly K w).degree := by
      rw [← hH_K_eq', Polynomial.degree_map_eq_of_injective hφK_inj,
        Polynomial.degree_map_eq_of_injective hφK_inj]
      exact Polynomial.degree_modByMonic_lt Q hH_mon
    exact not_lt_of_ge (Polynomial.degree_le_of_dvd hdvdK hne) hdeg_lt
  exact ⟨Q /ₘ H_poly, by
    have := (Polynomial.modByMonic_add_div Q H_poly).symm; rwa [hrem_zero, zero_add] at this⟩

private lemma eval_eq_zero_of_cleared_denominators {F L : Type u} [_root_.Field F] [_root_.Field L]
    [Algebra F L] {n r : ℕ} (u : Fin r → L) (hu_indep : AlgebraicIndependent F u) (w : L)
    (H_poly : Polynomial (MvPolynomial (Fin r) F)) (hH_mon : H_poly.Monic)
    (hH_K_eq : H_poly.map (MvPolynomial.aeval fun j ↦
      (⟨u j, IntermediateField.subset_adjoin F _ (Set.mem_range_self j)⟩ :
        IntermediateField.adjoin F (Set.range u))).toRingHom =
      minpoly (IntermediateField.adjoin F (Set.range u)) w)
    (a : Fin n → L) (D : MvPolynomial (Fin r) F) (N_a : Fin n → Polynomial (MvPolynomial (Fin r) F))
    (hN_a : ∀ i : Fin n,
      ((N_a i).map (MvPolynomial.aeval u).toRingHom).eval w = MvPolynomial.aeval u D * a i)
    (x : Fin r → F) (y : F) (hHxy : (H_poly.map (MvPolynomial.eval x)).eval y = 0)
    (hDx_ne : MvPolynomial.eval x D ≠ 0) (P : MvPolynomial (Fin n) F)
    (hP : MvPolynomial.aeval a P = 0) :
    MvPolynomial.eval
      (fun i ↦ ((N_a i).map (MvPolynomial.eval x)).eval y / MvPolynomial.eval x D) P = 0 := by
  classical
  let R := MvPolynomial (Fin r) F
  let φ_R : R →ₐ[F] L := MvPolynomial.aeval u
  let b : Fin n → F := fun i ↦ ((N_a i).map (MvPolynomial.eval x)).eval y / MvPolynomial.eval x D
  set k := P.totalDegree
  let P_tilde : Polynomial R := ∑ m ∈ P.support,
    Polynomial.C (MvPolynomial.C (P.coeff m) * D ^ (k - m.sum fun _ e ↦ e)) *
      ∏ i : Fin n, (N_a i) ^ (m i)
  have hPtilde_eval_L : (P_tilde.map φ_R.toRingHom).eval w = 0 := by
    have hmap : (P_tilde.map φ_R.toRingHom).eval w =
        ∑ m ∈ P.support, (algebraMap F L (P.coeff m) * (φ_R D) ^ (k - m.sum fun _ e ↦ e)) *
          ∏ i : Fin n, ((N_a i).map φ_R.toRingHom).eval w ^ (m i) := by
      dsimp only [P_tilde]
      rw [Polynomial.map_sum, ← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Polynomial.coe_evalRingHom, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, map_mul, map_pow]
      have hC : φ_R.toRingHom (MvPolynomial.C (P.coeff m)) = algebraMap F L (P.coeff m) :=
        MvPolynomial.aeval_C u (P.coeff m)
      have hD : φ_R.toRingHom D = φ_R D := rfl
      rw [hC, hD]; congr 1
      refine Finset.prod_congr rfl fun i _ ↦ by rw [Polynomial.map_pow, Polynomial.eval_pow]
    rw [hmap]
    have hterm : ∀ m ∈ P.support,
        (algebraMap F L (P.coeff m) * (φ_R D) ^ (k - m.sum fun _ e ↦ e)) *
          ∏ i : Fin n, ((N_a i).map φ_R.toRingHom).eval w ^ (m i) =
        (φ_R D) ^ k * (algebraMap F L (P.coeff m) * ∏ i : Fin n, a i ^ (m i)) := by
      intro m hm
      have hdeg_le : m.sum (fun _ e ↦ e) ≤ k := MvPolynomial.le_totalDegree hm
      have hprod : ∏ i : Fin n, ((N_a i).map φ_R.toRingHom).eval w ^ (m i) =
          (φ_R D) ^ (m.sum fun _ e ↦ e) * ∏ i : Fin n, a i ^ (m i) := by
        have hN_a' : ∀ i : Fin n, ((N_a i).map φ_R.toRingHom).eval w = φ_R D * a i := hN_a
        simp_rw [hN_a', mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        congr 2; rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
      rw [hprod]
      have hpow : (φ_R D) ^ (k - m.sum fun _ e ↦ e) * (φ_R D) ^ (m.sum fun _ e ↦ e) =
          (φ_R D) ^ k := by rw [← pow_add, Nat.sub_add_cancel hdeg_le]
      rw [← hpow, mul_comm (algebraMap F L (P.coeff m)), mul_assoc,
        ← mul_assoc (algebraMap F L (P.coeff m)), mul_comm (algebraMap F L (P.coeff m)),
        mul_assoc ((φ_R D) ^ (m.sum fun _ e ↦ e)), ← mul_assoc]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hP0 : ∑ m ∈ P.support, algebraMap F L (P.coeff m) * ∏ i : Fin n, a i ^ (m i) = 0 := by
      have h1 := hP; rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at h1
      simpa [Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _] using h1
    rw [hP0, mul_zero]
  obtain ⟨Q_P, hQP⟩ := dvd_of_eval_map_eq_zero u hu_indep w H_poly hH_mon hH_K_eq P_tilde
    hPtilde_eval_L
  have hPtilde_xy : (P_tilde.map (MvPolynomial.eval x)).eval y = 0 := by
    rw [hQP, Polynomial.map_mul, Polynomial.eval_mul, hHxy, zero_mul]
  have hPtilde_b : (P_tilde.map (MvPolynomial.eval x)).eval y =
      (MvPolynomial.eval x D) ^ k * MvPolynomial.eval b P := by
    dsimp only [P_tilde]
    rw [Polynomial.map_sum, ← Polynomial.coe_evalRingHom, map_sum, MvPolynomial.eval_eq' b P,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Polynomial.coe_evalRingHom, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, map_mul, map_pow,
      MvPolynomial.eval_C]
    have hdeg_le : m.sum (fun _ e ↦ e) ≤ k := MvPolynomial.le_totalDegree hm
    have hprod : ∏ i : Fin n, ((N_a i ^ m i).map (MvPolynomial.eval x)).eval y =
        (MvPolynomial.eval x D) ^ (m.sum fun _ e ↦ e) * ∏ i : Fin n, (b i) ^ (m i) := by
      have hb_mul : ∀ i : Fin n, ((N_a i ^ m i).map (MvPolynomial.eval x)).eval y =
          (MvPolynomial.eval x D * b i) ^ (m i) := fun i ↦ by
        rw [Polynomial.map_pow, Polynomial.eval_pow]
        congr 1; simp only [b]; exact (mul_div_cancel₀ _ hDx_ne).symm
      simp_rw [hb_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      congr 2; rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
    rw [hprod]
    have hpow : (MvPolynomial.eval x D) ^ (k - m.sum fun _ e ↦ e) *
        (MvPolynomial.eval x D) ^ (m.sum fun _ e ↦ e) = (MvPolynomial.eval x D) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hdeg_le]
    rw [← hpow, mul_comm (P.coeff m), mul_assoc, ← mul_assoc (P.coeff m), mul_comm (P.coeff m),
      mul_assoc ((MvPolynomial.eval x D) ^ (m.sum fun _ e ↦ e)), ← mul_assoc]
  rw [hPtilde_b] at hPtilde_xy
  exact (mul_eq_zero.mp hPtilde_xy).resolve_left (pow_ne_zero k hDx_ne)

/-- Core polynomial-system solver: any finite polynomial system over an infinite algebraic
extension `F` of `ZMod p` having a solution in `HahnSeries ℤ F` already has a solution in `F`. -/
private lemma exists_poly_solution_of_hahnSeries {p : ℕ} [Fact p.Prime] {F : Type u}
    [_root_.Field F] [Infinite F] [Algebra (ZMod p) F]
    [Algebra.IsAlgebraic (ZMod p) F] {n : ℕ}
    (S : Finset (MvPolynomial (Fin n) F)) (a : Fin n → HahnSeries ℤ F)
    (ha : ∀ P ∈ S, MvPolynomial.aeval a P = 0) :
    ∃ b : Fin n → F, ∀ P ∈ S, MvPolynomial.eval b P = 0 := by
  classical
  let L : IntermediateField F (HahnSeries ℤ F) := IntermediateField.adjoin F (Set.range a)
  have _ : PerfectField F := Algebra.IsAlgebraic.perfectField (ZMod p)
  have _ : Algebra.IsRegularExtension F L :=
    HahnSeries.isRegularExtension_intermediateField_of_perfectField L
  have hL_fg : L.FG := ⟨Finset.univ.image a, by simp [L]⟩
  have haL : ∀ i : Fin n, a i ∈ L := fun i ↦
    IntermediateField.subset_adjoin F _ (Set.mem_range_self i)
  rcases exists_separating_monic_absIrred_generator_of_fg L hL_fg with hF |
      ⟨r, hr, u, hu_indep, w, H_poly, hH_mon, hd_pos, hH_abs, hKL_alg, hw_top, hH_K_eq⟩
  · have haF : ∀ i : Fin n, ∃ c : F, algebraMap F (HahnSeries ℤ F) c = a i := fun i ↦ by
      obtain ⟨c, hc⟩ := hF ⟨a i, haL i⟩
      exact ⟨c, congrArg Subtype.val hc⟩
    choose b hb using haF
    refine ⟨b, fun P hP ↦ ?_⟩
    apply (algebraMap F (HahnSeries ℤ F)).injective
    have hev : MvPolynomial.aeval b P = MvPolynomial.eval b P := by
      rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]; rfl
    rw [map_zero, ← hev, ← MvPolynomial.aeval_algebraMap_apply]
    simpa [Function.comp_def, hb] using ha P hP
  · have _ := hKL_alg
    let aL : Fin n → L := fun i ↦ ⟨a i, haL i⟩
    have haL_zero : ∀ P ∈ S, MvPolynomial.aeval aL P = 0 := fun P hP ↦ by
      apply Subtype.ext
      have hcomp : L.val.comp (MvPolynomial.aeval aL) = MvPolynomial.aeval a := by
        ext i; simp [aL]
      simpa [← AlgHom.congr_fun hcomp P] using ha P hP
    obtain ⟨D, N_a, hD0, hN_a⟩ :=
      exists_cleared_denominators_of_monic_generator u hu_indep w hw_top aL
    obtain ⟨x, y, hHxy, hDx_ne⟩ := exists_point_hypersurface_ne_zero (p := p) hr H_poly hH_mon
      hd_pos hH_abs D hD0
    exact ⟨fun i ↦ ((N_a i).map (MvPolynomial.eval x)).eval y / MvPolynomial.eval x D,
      fun P hP ↦ eval_eq_zero_of_cleared_denominators u hu_indep w H_poly hH_mon hH_K_eq aL D N_a
        hN_a x y hHxy hDx_ne P (haL_zero P hP)⟩

/-! ### 3. Existential Closedness in `HahnSeries ℤ F` -/

/-- Every infinite algebraic extension `F` of `ZMod p` is existentially closed in `HahnSeries ℤ F`:
any existential $\mathcal{L}_{\mathrm{ring}}$-formula with parameters in `F` that holds in
`HahnSeries ℤ F` (via `HahnSeries.C`) already holds in `F`. -/
theorem existentiallyClosed_hahnSeries_of_infinite_isAlgebraic_zmod
    {p : ℕ} [Fact p.Prime] (F : Type u) [_root_.Field F] [Infinite F]
    [Algebra (ZMod p) F] [Algebra.IsAlgebraic (ZMod p) F]
    (φ : Language.ring.Formula F) (hφ : φ.IsExistential)
    (hreal : @Language.Formula.Realize Language.ring (HahnSeries ℤ F)
      (FirstOrder.Ring.compatibleRingOfRing (HahnSeries ℤ F)).toStructure _ φ HahnSeries.C) :
    @Language.Formula.Realize Language.ring F
      (FirstOrder.Ring.compatibleRingOfRing F).toStructure _ φ id := by
  classical
  have hmain : ∀ {n : ℕ} {θ : Language.ring.BoundedFormula F n} (_ : θ.IsExistential),
      (∃ xs : Fin n → HahnSeries ℤ F,
        @BoundedFormula.Realize Language.ring (HahnSeries ℤ F)
          (FirstOrder.Ring.compatibleRingOfRing _).toStructure _ _ θ HahnSeries.C xs) →
      ∃ ys : Fin n → F,
        @BoundedFormula.Realize Language.ring F
          (FirstOrder.Ring.compatibleRingOfRing _).toStructure _ _ θ id ys := by
    intro n θ hθ
    induction hθ with
    | @of_isQF m ψ hψ =>
        rintro ⟨xs, hxs⟩
        obtain ⟨eqs, neqs, heqs, hneqs, hiff⟩ := exists_poly_system_of_isQF hψ xs
        let Q : MvPolynomial (Fin m) F := ∏ q ∈ neqs, q
        have hQ0 : MvPolynomial.aeval xs Q ≠ 0 := by
          rw [map_prod]
          exact Finset.prod_ne_zero_iff.mpr hneqs
        let xs' : Fin (m + 1) → HahnSeries ℤ F := Fin.snoc xs (MvPolynomial.aeval xs Q)⁻¹
        let S : Finset (MvPolynomial (Fin (m + 1)) F) :=
          eqs.image (MvPolynomial.rename Fin.castSucc) ∪
            {MvPolynomial.X (Fin.last m) * MvPolynomial.rename Fin.castSucc Q - 1}
        have hS : ∀ P ∈ S, MvPolynomial.aeval xs' P = 0 := by
          intro P hP
          rcases Finset.mem_union.mp hP with hP | hP
          · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hP
            rw [MvPolynomial.aeval_rename]
            have hcomp : xs' ∘ Fin.castSucc = xs := by ext i; simp [xs']
            rw [hcomp]; exact heqs p hp
          · rw [Finset.mem_singleton.mp hP, map_sub, map_mul, map_one, MvPolynomial.aeval_X,
              MvPolynomial.aeval_rename]
            have hcomp : xs' ∘ Fin.castSucc = xs := by ext i; simp [xs']
            rw [hcomp, show xs' (Fin.last m) = (MvPolynomial.aeval xs Q)⁻¹ by simp [xs'],
              inv_mul_cancel₀ hQ0, sub_self]
        obtain ⟨ys', hys'⟩ := exists_poly_solution_of_hahnSeries (p := p) S xs' hS
        let ys : Fin m → F := ys' ∘ Fin.castSucc
        have hEq : ∀ p ∈ eqs, MvPolynomial.eval ys p = 0 := fun p hp ↦ by
          have := hys' (MvPolynomial.rename Fin.castSucc p)
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
          rwa [MvPolynomial.eval_rename] at this
        have hNeq : ∀ q ∈ neqs, MvPolynomial.eval ys q ≠ 0 := fun q hq h0 ↦ by
          have h1 := hys' (MvPolynomial.X (Fin.last m) * MvPolynomial.rename Fin.castSucc Q - 1)
            (Finset.mem_union_right _ (Finset.mem_singleton_self _))
          simp only [map_sub, map_mul, map_one, MvPolynomial.eval_X,
            MvPolynomial.eval_rename] at h1
          have hQys : MvPolynomial.eval ys Q = 0 := by
            rw [map_prod]; exact Finset.prod_eq_zero hq h0
          rw [show ys' ∘ Fin.castSucc = ys from rfl, hQys, mul_zero, zero_sub,
            neg_eq_zero] at h1
          exact one_ne_zero h1
        exact ⟨ys, (hiff ys hEq hNeq).mpr (by
          rw [show (algebraMap F (HahnSeries ℤ F) : F → HahnSeries ℤ F) = HahnSeries.C from
            congrArg DFunLike.coe HahnSeries.C_eq_algebraMap.symm]
          exact hxs)⟩
    | @ex m ψ hψ ih =>
        rintro ⟨xs, hxs⟩
        let _ := (FirstOrder.Ring.compatibleRingOfRing (HahnSeries ℤ F)).toStructure
        let _ := (FirstOrder.Ring.compatibleRingOfRing F).toStructure
        rw [BoundedFormula.realize_ex] at hxs
        obtain ⟨x, hx⟩ := hxs
        obtain ⟨ys', hys'⟩ := ih ⟨Fin.snoc xs x, hx⟩
        refine ⟨ys' ∘ Fin.castSucc, ?_⟩
        rw [BoundedFormula.realize_ex]
        refine ⟨ys' (Fin.last m), ?_⟩
        have hsnoc : Fin.snoc (ys' ∘ Fin.castSucc) (ys' (Fin.last m)) = ys' := by
          ext i; refine Fin.lastCases ?_ ?_ i <;> simp
        rwa [hsnoc]
  have hdH : @BoundedFormula.Realize Language.ring (HahnSeries ℤ F)
      (FirstOrder.Ring.compatibleRingOfRing (HahnSeries ℤ F)).toStructure _ _ φ
      HahnSeries.C Fin.elim0 := by
    have h := hreal
    dsimp only [Language.Formula.Realize] at h
    have heq : @default (Fin 0 → HahnSeries ℤ F) Unique.instInhabited = Fin.elim0 :=
      Subsingleton.elim _ _
    rwa [← heq]
  obtain ⟨ys, hys⟩ := hmain hφ ⟨Fin.elim0, hdH⟩
  dsimp only [Language.Formula.Realize]
  have heq : ys = @default (Fin 0 → F) Unique.instInhabited := Subsingleton.elim _ _
  rwa [← heq]

/-! ### 4. Unconditional $\mathbb{Z}$-Largeness and Concrete Witnesses -/

private lemma henselian_of_ringEquiv {R S : Type*} [_root_.CommRing R] [_root_.CommRing S]
    [IsLocalRing S] [HenselianLocalRing R] (e : R ≃+* S) :
    HenselianLocalRing S := by
  refine ⟨fun f hmon a₀ hfev hderiv ↦ ?_⟩
  let fR := f.map e.symm.toRingHom
  obtain ⟨a, ha_root, ha_diff⟩ := HenselianLocalRing.is_henselian fR (hmon.map e.symm.toRingHom)
    (e.symm.toRingHom a₀)
    (by
      dsimp only [fR]; rw [Polynomial.eval_map_apply, IsLocalRing.mem_maximalIdeal]
      exact fun hu ↦ (IsLocalRing.mem_maximalIdeal _).mp hfev (by simpa using hu.map e.toRingHom))
    (by
      dsimp only [fR]; rw [Polynomial.derivative_map, Polynomial.eval_map_apply]
      exact hderiv.map e.symm.toRingHom)
  refine ⟨e a, ?_, ?_⟩
  · have h1 : e (fR.eval a) = f.eval (e a) := by
      dsimp only [fR]; rw [Polynomial.eval_map]
      simpa using Polynomial.hom_eval₂ f e.symm.toRingHom e.toRingHom a
    change f.eval (e a) = 0; rw [← h1, ha_root, map_zero]
  · rw [IsLocalRing.mem_maximalIdeal]
    exact fun hu ↦ (IsLocalRing.mem_maximalIdeal _).mp ha_diff
      (by simpa using hu.map e.symm.toRingHom)

private lemma henselianLocalRing_hahnSeries_valuationSubring {F : Type u} [_root_.Field F] :
    HenselianLocalRing (HahnSeries.valuation ℤ F).valuationSubring := by
  let V := (HahnSeries.valuation ℤ F).valuationSubring
  have hsub : V.toSubring = HahnSeries.nonnegSubring ℤ F :=
    HahnSeries.valuationSubring_toSubring_eq_nonnegSubring (Γ := ℤ) (K := F)
  have hiff : ∀ x : HahnSeries ℤ F, x ∈ HahnSeries.nonnegSubring ℤ F ↔ x ∈ V := fun x ↦ by
    change x ∈ HahnSeries.nonnegSubring ℤ F ↔ x ∈ V.toSubring; rw [hsub]
  let e : HahnSeries.nonnegSubring ℤ F ≃+* V :=
    { toFun := fun x ↦ ⟨x.1, (hiff x.1).mp x.2⟩, invFun := fun y ↦ ⟨y.1, (hiff y.1).mpr y.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have _ : HenselianLocalRing (HahnSeries.nonnegSubring ℤ F) :=
    HahnSeries.henselianLocalRing_nonnegSubring_of_field
  exact henselian_of_ringEquiv e

private lemma hahnSeries_valuationSubring_ne_top {F : Type u} [_root_.Field F] :
    (HahnSeries.valuation ℤ F).valuationSubring ≠ ⊤ := by
  intro htop
  have hmem : HahnSeries.single (-1 : ℤ) (1 : F) ∈
      (HahnSeries.valuation ℤ F).valuationSubring := htop ▸ ValuationSubring.mem_top _
  have hsub : (HahnSeries.valuation ℤ F).valuationSubring.toSubring =
      HahnSeries.nonnegSubring ℤ F :=
    HahnSeries.valuationSubring_toSubring_eq_nonnegSubring (Γ := ℤ) (K := F)
  have hnn : HahnSeries.single (-1 : ℤ) (1 : F) ∈ HahnSeries.nonnegSubring ℤ F := by
    change HahnSeries.single (-1 : ℤ) (1 : F) ∈
      (HahnSeries.valuation ℤ F).valuationSubring.toSubring at hmem
    rwa [hsub] at hmem
  have hle : (0 : WithTop ℤ) ≤ (HahnSeries.single (-1 : ℤ) (1 : F)).orderTop := hnn
  rw [HahnSeries.orderTop_single one_ne_zero] at hle
  exact absurd (WithTop.coe_le_coe.mp hle) (by decide)

private def hahnSeries_residueFieldEquiv {F : Type u} [_root_.Field F] :
    IsLocalRing.ResidueField (HahnSeries.valuation ℤ F).valuationSubring ≃+* F := by
  let V := (HahnSeries.valuation ℤ F).valuationSubring
  have hsub : V.toSubring = HahnSeries.nonnegSubring ℤ F :=
    HahnSeries.valuationSubring_toSubring_eq_nonnegSubring (Γ := ℤ) (K := F)
  have hmem_iff : ∀ x : HahnSeries ℤ F, x ∈ V ↔ (0 : WithTop ℤ) ≤ x.orderTop := fun x ↦ by
    change x ∈ V.toSubring ↔ _; rw [hsub]; rfl
  let coeff0 : V →+* F :=
    { toFun := fun x ↦ x.1.coeff 0
      map_one' := by simp
      map_zero' := by simp
      map_add' := fun x y ↦ by simp
      map_mul' := fun x y ↦ by
        have hx : (0 : WithTop ℤ) ≤ x.1.orderTop := (hmem_iff x.1).mp x.2
        have hy : (0 : WithTop ℤ) ≤ y.1.orderTop := (hmem_iff y.1).mp y.2
        change (x.1 * y.1).coeff 0 = x.1.coeff 0 * y.1.coeff 0
        rw [HahnSeries.coeff_mul]
        have hzero : ∀ p : ℤ × ℤ, p.1 + p.2 = 0 → p ≠ (0, 0) →
            x.1.coeff p.1 * y.1.coeff p.2 = 0 := fun ⟨a, b⟩ hab hne ↦ by
          by_cases ha : a < 0
          · rw [HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr ha).trans_le hx), zero_mul]
          · have hne' : a ≠ 0 ∨ b ≠ 0 := by rwa [ne_eq, Prod.mk.injEq, not_and_or] at hne
            have hb : b < 0 := by omega
            rw [HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr hb).trans_le hy), mul_zero]
        rw [Finset.sum_eq_single (0, 0)
          (fun p hp hne ↦ hzero p (Finset.mem_antidiagonal.mp hp).2.2 hne)
          (fun hnot ↦ by
            by_cases hx0 : x.1.coeff 0 = 0
            · simp [hx0]
            · by_cases hy0 : y.1.coeff 0 = 0
              · simp [hy0]
              · exact (hnot (Finset.mem_antidiagonal.mpr ⟨by simp [hx0], by simp [hy0],
                  add_zero 0⟩)).elim)] }
  have hker : ∀ x : V, x ∈ IsLocalRing.maximalIdeal V → coeff0 x = 0 := fun x hx ↦ by
    by_contra hc0
    have hinv : x.1⁻¹ ∈ V := by
      rw [hmem_iff]
      have hx0 : x.1 ≠ 0 := fun h0 ↦ hc0 (by simp [coeff0, h0])
      have hord : x.1.orderTop = (0 : WithTop ℤ) := le_antisymm
        (HahnSeries.orderTop_le_of_coeff_ne_zero hc0) ((hmem_iff x.1).mp x.2)
      have hmul := HahnSeries.orderTop_mul (x := x.1) (y := x.1⁻¹)
      rw [mul_inv_cancel₀ hx0, HahnSeries.orderTop_one, hord, zero_add] at hmul
      exact le_of_eq hmul
    exact (IsLocalRing.mem_maximalIdeal _).mp hx (isUnit_iff_exists_inv.mpr
      ⟨⟨x.1⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ fun h0 ↦ hc0 (by simp [coeff0, h0]))⟩)
  let φ : IsLocalRing.ResidueField V →+* F := Ideal.Quotient.lift (IsLocalRing.maximalIdeal V)
    coeff0 hker
  refine RingEquiv.ofBijective φ ⟨φ.injective, fun c ↦ ?_⟩
  have hcV : HahnSeries.C c ∈ V := by
    rw [hmem_iff]
    by_cases hc : c = 0
    · simp [hc]
    · rw [HahnSeries.C_apply, HahnSeries.orderTop_single hc]; exact le_rfl
  refine ⟨IsLocalRing.residue V ⟨HahnSeries.C c, hcV⟩, ?_⟩
  change Ideal.Quotient.lift (IsLocalRing.maximalIdeal V) coeff0 hker
    (Ideal.Quotient.mk _ ⟨HahnSeries.C c, hcV⟩) = c
  rw [Ideal.Quotient.lift_mk]; simp [coeff0]

/-- **Unconditional $\mathbb{Z}$-Largeness of Infinite Algebraic Extensions of $\mathbb{F}_p$**:
every infinite algebraic extension `F` of `ZMod p` is $\mathbb{Z}$-large, proved unconditionally
under standard Lean axioms via existential closedness in `HahnSeries ℤ F` and special-model
transfer. -/
theorem isZLarge_of_infinite_isAlgebraic_zmod_unconditional
    {p : ℕ} [Fact p.Prime] (F : Type u) [_root_.Field F] [Infinite F]
    [Algebra (ZMod p) F] [Algebra.IsAlgebraic (ZMod p) F] :
    PaperLib.Field.IsZLarge F := by
  let _ := (FirstOrder.Ring.compatibleRingOfRing F).toStructure
  let _ := (FirstOrder.Ring.compatibleRingOfRing (HahnSeries ℤ F)).toStructure
  obtain ⟨N, sN, _, eElem, embH, _⟩ :=
    FirstOrder.Language.exists_embedding_into_elementary_extension_of_existential_imp
      (L := Language.ring) (HahnSeries.C : F → HahnSeries ℤ F) (id : F → F)
      (fun ψ hψ hreal ↦
        existentiallyClosed_hahnSeries_of_infinite_isAlgebraic_zmod (p := p) F ψ hψ hreal)
  have _ : N ⊨ Theory.field := ⟨fun σ hσ ↦ (eElem.map_sentence σ).mp
    ((inferInstance : F ⊨ Theory.field).realize_of_mem σ hσ)⟩
  let _ : _root_.Field N := FirstOrder.Field.fieldOfModelField N
  have hN_compat : (FirstOrder.Ring.compatibleRingOfRing N).toStructure = sN := by
    let _ : FirstOrder.Ring.CompatibleRing N := FirstOrder.Field.compatibleRingOfModelField N
    refine FirstOrder.Language.Structure.ext (funext fun _ ↦ funext fun f ↦ funext fun x ↦ ?_)
      (funext fun _ ↦ funext fun r ↦ Empty.elim r)
    cases f with
    | add => exact (FirstOrder.Ring.CompatibleRing.funMap_add x).symm
    | mul => exact (FirstOrder.Ring.CompatibleRing.funMap_mul x).symm
    | neg => exact (FirstOrder.Ring.CompatibleRing.funMap_neg x).symm
    | zero => exact (FirstOrder.Ring.CompatibleRing.funMap_zero x).symm
    | one => exact (FirstOrder.Ring.CompatibleRing.funMap_one x).symm
  have hNF : RingElemEquiv N F := by
    rw [ringElemEquiv_iff]; intro σ; rw [hN_compat]; exact (eElem.map_sentence σ).symm
  let fH : HahnSeries ℤ F →+* N :=
    let _ := FirstOrder.Field.compatibleRingOfModelField N
    { toFun := embH
      map_zero' := by
        simpa [FirstOrder.Ring.CompatibleRing.funMap_zero] using
          embH.map_fun (n := 0) .zero Fin.elim0
      map_one' := by
        simpa [FirstOrder.Ring.CompatibleRing.funMap_one] using
          embH.map_fun (n := 0) .one Fin.elim0
      map_add' := fun x y ↦ by
        simpa [FirstOrder.Ring.CompatibleRing.funMap_add] using
          embH.map_fun (n := 2) .add ![x, y]
      map_mul' := fun x y ↦ by
        simpa [FirstOrder.Ring.CompatibleRing.funMap_mul] using
          embH.map_fun (n := 2) .mul ![x, y] }
  let E : Subfield N := fH.fieldRange
  let eH : HahnSeries ℤ F ≃+* E := RingEquiv.ofBijective fH.rangeRestrictField
    ⟨fun _ _ h ↦ fH.injective (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  let V₀ : ValuationSubring (HahnSeries ℤ F) := (HahnSeries.valuation ℤ F).valuationSubring
  have _ : HenselianLocalRing V₀ := henselianLocalRing_hahnSeries_valuationSubring
  have hV₀_ne : V₀ ≠ ⊤ := hahnSeries_valuationSubring_ne_top
  let V : ValuationSubring E := V₀.comap eH.symm.toRingHom
  let eV : V₀ ≃+* V :=
    { toFun := fun x ↦ ⟨eH x.1, by simp [V]⟩, invFun := fun y ↦ ⟨eH.symm y.1, y.2⟩,
      left_inv := fun x ↦ Subtype.ext (eH.symm_apply_apply x.1),
      right_inv := fun y ↦ Subtype.ext (eH.apply_symm_apply y.1),
      map_mul' := fun x y ↦ Subtype.ext (map_mul eH x.1 y.1),
      map_add' := fun x y ↦ Subtype.ext (map_add eH x.1 y.1) }
  have hV_ne : V ≠ ⊤ := fun htop ↦ hV₀_ne <| by
    ext x; simp only [ValuationSubring.mem_top, iff_true]
    have hmem : eH x ∈ V := htop ▸ ValuationSubring.mem_top _
    change eH.symm (eH x) ∈ V₀ at hmem; rwa [eH.symm_apply_apply] at hmem
  have _ : HenselianLocalRing V := henselian_of_ringEquiv eV
  let eRes : IsLocalRing.ResidueField V ≃+* F :=
    (IsLocalRing.ResidueField.mapEquiv eV.symm).trans hahnSeries_residueFieldEquiv
  exact isZLarge_of_ringElemEquiv_of_henselian_residueField_equiv
    (RingElemEquiv.refl F) hNF E V hV_ne eRes

/-- Concrete positive witness: the algebraic closure $\overline{\mathbb{F}_p}$ is
$\mathbb{Z}$-large for every prime $p$. -/
theorem isZLarge_algebraicClosure_zmod (p : ℕ) [Fact p.Prime] :
    PaperLib.Field.IsZLarge (AlgebraicClosure (ZMod p)) := by
  have _ : Infinite (AlgebraicClosure (ZMod p)) := by
    refine not_finite_iff_infinite.mp fun hfin ↦ ?_
    let _ : Fintype (AlgebraicClosure (ZMod p)) := Fintype.ofFinite _
    let P : Polynomial (AlgebraicClosure (ZMod p)) :=
      (∏ a : AlgebraicClosure (ZMod p), (Polynomial.X - Polynomial.C a)) + 1
    have hdeg_prod : (∏ a : AlgebraicClosure (ZMod p), (Polynomial.X - Polynomial.C a)).natDegree =
        Fintype.card (AlgebraicClosure (ZMod p)) := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_sub_C a]; simp
    have hdegP : P.degree ≠ 0 := by
      have hcard : 0 < Fintype.card (AlgebraicClosure (ZMod p)) := Fintype.card_pos
      have hnd : P.natDegree = Fintype.card (AlgebraicClosure (ZMod p)) :=
        (Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp [hdeg_prod, hcard])).trans
          hdeg_prod
      have hP0 : P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hnd; omega
      rw [Polynomial.degree_eq_natDegree hP0]; exact_mod_cast (show P.natDegree ≠ 0 by omega)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hdegP
    have hev : P.eval r = 1 := by
      simp [P, Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ r) (sub_self r)]
    exact one_ne_zero (hev.symm.trans hr)
  exact isZLarge_of_infinite_isAlgebraic_zmod_unconditional (p := p) (AlgebraicClosure (ZMod p))

/-- Concrete negative witness (sharpness of `[Infinite F]`): the finite field $\mathbb{F}_p$ is not
$\mathbb{Z}$-large for any prime $p$. -/
theorem not_isZLarge_zmod (p : ℕ) [Fact p.Prime] : ¬ PaperLib.Field.IsZLarge (ZMod p) := by
  rintro ⟨K', _, E, V, hFK', hne, _, _⟩
  have _ : Finite K' := hFK'.finite_iff.mp inferInstance
  have _ : Finite E := Subtype.finite
  apply hne; ext x; simp only [ValuationSubring.mem_top, iff_true]
  by_cases hx0 : x = 0; · exact hx0 ▸ V.zero_mem
  rcases V.mem_or_inv_mem x with hx | hxi; · exact hx
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (Units.mk0 x hx0))
  have h1 : x * x ^ (n - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hn]; exact congrArg Units.val hpow
  have h2 : (x⁻¹) ^ (n - 1) * x ^ (n - 1) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hx0, one_pow]
  rw [mul_right_cancel₀ (pow_ne_zero (n - 1) hx0) (h1.trans h2.symm)]; exact pow_mem hxi (n - 1)

end PaperLib.Field
end
end
