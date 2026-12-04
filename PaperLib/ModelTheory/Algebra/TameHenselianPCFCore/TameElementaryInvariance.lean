module

public import PaperLib.ModelTheory.Algebra.TameHenselianPCFCore.OstrowskiTame
public import PaperLib.ModelTheory.Algebra.ValuedField
public import PaperLib.ModelTheory.Algebra.ValuedFieldDefinability
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Norm.Basic

/-!
# First-Order Axiomatization and Elementary Invariance of Tame Valued Fields

This module constructs explicit first-order sentences in `FirstOrder.Language.valuedRing`
expressing the Artin–Schreier and Kummer-`λ^p` defectlessness criteria over every finite
extension `K[X]/(P)` via companion-matrix multiplication and determinant norms, and proves
elementary invariance of `ValuationSubring.IsTame` under standard Lean axioms.

## Main declarations

- `FirstOrder.ValuedField.artinSchreierExtSentence`: first-order sentence asserting the
  Artin–Schreier criterion modulo the unique valuation extension over every degree-`n`
  monic irreducible extension `K[X]/(P)`.
- `FirstOrder.ValuedField.kummerExtSentence`: first-order sentence asserting the Kummer-`λ^p`
  criterion modulo the unique valuation extension over every degree-`n` monic irreducible
  extension `K[X]/(P)` containing a primitive `p`-th root of unity.
- `FirstOrder.ValuedField.valElemEquiv_isTame`,
  `FirstOrder.ValuedField.valElemEquiv_isTame_iff`: elementary invariance of
  `ValuationSubring.IsTame` across `ValElemEquiv`.
-/

public section

universe u v

open PaperLib.ValuationSubring

open FirstOrder FirstOrder.Language FirstOrder.ValuedField Polynomial ValuationSubring IsLocalRing
open scoped IntermediateField

namespace PaperLib.FirstOrder.ValuedField

section FirstOrderTame

private lemma henselianDefect_eq_of_eq {K L : Type*} [_root_.Field K] [_root_.Field L]
    [Algebra K L] {A₁ A₂ : ValuationSubring K} {B₁ B₂ : ValuationSubring L}
    (hA : A₁ = A₂) (hB : B₁ = B₂)
    (h₁ : B₁.comap (algebraMap K L) = A₁) (h₂ : B₂.comap (algebraMap K L) = A₂) :
    henselianDefect h₁ = henselianDefect h₂ := by
  subst hA; subst hB; rfl

private noncomputable def monicPolyOver {R : Type*} [_root_.CommRing R] {n : ℕ}
    (a : Fin n → R) : R[X] :=
  X ^ n + ∑ i : Fin n, C (a i) * X ^ (i : ℕ)

private lemma monic_monicPolyOver {R : Type*} [_root_.CommRing R] {n : ℕ} (a : Fin n → R) :
    (monicPolyOver a).Monic := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  · refine (Polynomial.monic_X_pow n).add_of_left ?_
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    exact fun i _ ↦
      lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.mpr i.isLt)

private lemma natDegree_monicPolyOver {K : Type*} [_root_.Field K] {n : ℕ} (a : Fin n → K) :
    (monicPolyOver a).natDegree = n := by
  have hlt : (∑ i : Fin n, C (a i) * X ^ (i : ℕ)).degree < (X ^ n : K[X]).degree := by
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun i _ ↦
        lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.mpr i.isLt))
  rw [monicPolyOver, Polynomial.natDegree_eq_of_degree_eq_some
    (by rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow])]

private lemma map_monicPolyOver {R S : Type*} [_root_.CommRing R] [_root_.CommRing S]
    (f : R →+* S) {n : ℕ} (a : Fin n → R) :
    (monicPolyOver a).map f = monicPolyOver (f ∘ a) := by
  simp [monicPolyOver, Polynomial.map_sum]

private lemma monicPolyOver_coeff {K : Type*} [_root_.Field K] {m : ℕ} (p : K[X])
    (hp : p.Monic) (hpm : p.natDegree = m) :
    monicPolyOver (fun i : Fin m ↦ p.coeff i) = p := by
  ext k
  simp only [monicPolyOver, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  by_cases hk : k < m
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk.ne), zero_add,
      Finset.sum_eq_single ⟨k, hk⟩
        (fun i _ hi ↦ by simp [show k ≠ (i : ℕ) from fun h ↦ hi (Fin.ext h.symm)])
        (by simp)]
    simp
  · rw [Finset.sum_eq_zero fun i _ ↦ by
      simp [(lt_of_lt_of_le i.isLt (not_lt.mp hk)).ne'], add_zero]
    split_ifs with hkm
    · subst hkm; rw [← hpm]; exact hp.leadingCoeff.symm
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

private def companionMatrix {R : Type*} [_root_.CommRing R] {n : ℕ} (a : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if (j : ℕ) + 1 = (i : ℕ) then 1 else if (j : ℕ) + 1 = n then -(a i) else 0

private def mulMat {R : Type*} [_root_.CommRing R] {n : ℕ} (a v : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  ∑ k : Fin n, v k • (companionMatrix a) ^ (k : ℕ)

private lemma mapMatrix_mulMat {R S : Type*} [_root_.CommRing R] [_root_.CommRing S]
    (f : R →+* S) {n : ℕ} (a v : Fin n → R) :
    f.mapMatrix (mulMat a v) = mulMat (f ∘ a) (f ∘ v) := by
  have hC : f.mapMatrix (companionMatrix a) = companionMatrix (f ∘ a) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, companionMatrix, Matrix.of_apply]
    split_ifs <;> simp
  simp only [mulMat, map_sum, ← hC]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsmul : ∀ (r : R) (M : Matrix (Fin n) (Fin n) R),
      f.mapMatrix (r • M) = f r • f.mapMatrix M := fun r M ↦ by
    ext i j; simp [RingHom.mapMatrix_apply]
  rw [hsmul, map_pow]; rfl

private lemma leftMulMatrix_eq_mulMat {K : Type*} [_root_.Field K] {n : ℕ} (a : Fin n → K)
    (hirr : Irreducible (monicPolyOver a)) :
    let pb := AdjoinRoot.powerBasis hirr.ne_zero
    let b : Module.Basis (Fin n) K (AdjoinRoot (monicPolyOver a)) :=
      pb.basis.reindex (finCongr (by rw [AdjoinRoot.powerBasis_dim, natDegree_monicPolyOver]))
    ∀ v : Fin n → K, Algebra.leftMulMatrix b (b.equivFun.symm v) = mulMat a v := by
  intro pb b v
  set α : AdjoinRoot (monicPolyOver a) := AdjoinRoot.root (monicPolyOver a)
  have hb : ∀ j : Fin n, b j = α ^ (j : ℕ) := fun j ↦ by
    simp [b, pb, AdjoinRoot.powerBasis_gen, α]
  have hαn : α ^ n = ∑ i : Fin n, (-a i) • b i := by
    have h0 : Polynomial.eval₂ (AdjoinRoot.of (monicPolyOver a)) α
        (X ^ n + ∑ i : Fin n, C (a i) * X ^ (i : ℕ)) = 0 :=
      AdjoinRoot.eval₂_root (monicPolyOver a)
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum] at h0
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow] at h0
    have hsum : ∑ i : Fin n, (-a i) • b i =
        -(∑ i : Fin n, AdjoinRoot.of _ (a i) * α ^ (i : ℕ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hb i, neg_smul, Algebra.smul_def]; rfl
    rw [hsum]; exact eq_neg_of_add_eq_zero_left h0
  have hC : Algebra.leftMulMatrix b α = companionMatrix a := by
    ext i j
    rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    change b.repr (α * b j) i = companionMatrix a i j
    rw [hb j, ← pow_succ']
    by_cases hlt : (j : ℕ) + 1 < n
    · have heq : α ^ ((j : ℕ) + 1) = b ⟨(j : ℕ) + 1, hlt⟩ := (hb ⟨(j : ℕ) + 1, hlt⟩).symm
      rw [heq, b.repr_self, Finsupp.single_apply, companionMatrix, Matrix.of_apply]
      by_cases hij : (j : ℕ) + 1 = (i : ℕ)
      · simp [hij]
      · simp [hij, show (⟨(j : ℕ) + 1, hlt⟩ : Fin n) ≠ i from fun h ↦ hij (congrArg Fin.val h),
          show (j : ℕ) + 1 ≠ n by omega]
    · have hjn : (j : ℕ) + 1 = n := by have := j.isLt; omega
      have hαn' : α ^ n = b.equivFun.symm (fun k ↦ -a k) := by
        rw [b.equivFun_symm_apply]; exact hαn
      rw [hjn, hαn', ← b.equivFun_apply, LinearEquiv.apply_symm_apply, companionMatrix,
        Matrix.of_apply]
      simp [hjn, show n ≠ (i : ℕ) by have := i.isLt; omega]
  have hhom : ∀ k : ℕ, Algebra.leftMulMatrix b (α ^ k) = (companionMatrix a) ^ k := fun k ↦ by
    rw [Algebra.leftMulMatrix_apply, map_pow, ← LinearMap.toMatrix_pow,
      ← Algebra.leftMulMatrix_apply, hC]
  have hv : b.equivFun.symm v = ∑ k : Fin n, v k • α ^ (k : ℕ) := by
    rw [b.equivFun_symm_apply]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hb k]
  rw [hv, map_sum, mulMat]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, hhom k]

private noncomputable def fcrTerm {α : Type*} (p : FreeCommRing α) :
    Language.valuedRing.Term α :=
  ringTerm (FirstOrder.Ring.termOfFreeCommRing p)

private lemma realize_fcrTerm {K : Type u} [_root_.Field K] (A : ValuationSubring K) {α : Type*}
    (p : FreeCommRing α) (v : α → K) :
    @Term.realize _ K (valStructure A) _ v (fcrTerm p) = FreeCommRing.lift v p := by
  let _ : Language.ring.Structure K := (FirstOrder.Ring.compatibleRingOfRing K).toStructure
  let _ : FirstOrder.Ring.CompatibleRing K := FirstOrder.Ring.compatibleRingOfRing K
  let _ : Language.valuedRing.Structure K := valStructure A
  have _ : Language.valuedRing.ringLHom.IsExpansionOn K := valStructure_isExpansionOn A
  dsimp only [fcrTerm]
  rw [LHom.realize_onTerm, FirstOrder.Ring.realize_termOfFreeCommRing]

private noncomputable def fcrValPred {α : Type*} (p : FreeCommRing α) :
    Language.valuedRing.Formula α :=
  valPred (n := 0) (fcrTerm (p.map Sum.inl))

private lemma realize_fcrValPred {K : Type u} [_root_.Field K] (A : ValuationSubring K) {α : Type*}
    (p : FreeCommRing α) (v : α → K) :
    @Formula.Realize _ K (valStructure A) _ (fcrValPred p) v ↔ FreeCommRing.lift v p ∈ A := by
  let _ : FirstOrder.Ring.CompatibleRing K := FirstOrder.Ring.compatibleRingOfRing K
  change @BoundedFormula.Realize _ K (valStructure A) _ 0
    (valPred (ringTerm (FirstOrder.Ring.termOfFreeCommRing (p.map Sum.inl)))) v Fin.elim0 ↔ _
  rw [realize_valPred, FirstOrder.Ring.realize_termOfFreeCommRing]
  have hl : ((FreeCommRing.lift (Sum.elim v Fin.elim0)).comp (FreeCommRing.map Sum.inl)) p =
      FreeCommRing.lift v p :=
    RingHom.congr_fun (FreeCommRing.hom_ext fun a ↦ by simp) p
  exact hl ▸ Iff.rfl

private lemma realize_formula_iInf {L : Language} {M : Type*} [L.Structure M] {α ι : Type*}
    [Finite ι] (f : ι → L.Formula α) (v : α → M) :
    (Formula.iInf f).Realize v ↔ ∀ i, (f i).Realize v :=
  BoundedFormula.realize_iInf

private lemma realize_formula_iSup {L : Language} {M : Type*} [L.Structure M] {α ι : Type*}
    [Finite ι] (f : ι → L.Formula α) (v : α → M) :
    (Formula.iSup f).Realize v ↔ ∃ i, (f i).Realize v :=
  BoundedFormula.realize_iSup

private lemma coeff_monicPolyOver_of_lt {R : Type*} [_root_.CommRing R] {n : ℕ}
    (a : Fin n → R) (k : Fin n) : (monicPolyOver a).coeff k = a k := by
  simp only [monicPolyOver, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, k.isLt.ne, ↓reduceIte, zero_add]
  rw [Finset.sum_eq_single k
    (fun i _ hi ↦ by simp [show (k : ℕ) ≠ (i : ℕ) from fun h ↦ hi (Fin.ext h.symm)])
    (by simp)]
  simp

private noncomputable def isIrredMonicFormula (n : ℕ) : Language.valuedRing.Formula (Fin n) :=
  Formula.iInf fun d : Fin n ↦
    if 0 < (d : ℕ) then
      (Formula.iExs (Fin d ⊕ Fin (n - d)) <|
        Formula.iInf fun k : Fin n ↦
          (fcrTerm ((monicPolyOver (fun i : Fin d ↦ FreeCommRing.of (Sum.inr (Sum.inl i))) *
            monicPolyOver (fun j : Fin (n - d) ↦ FreeCommRing.of (Sum.inr (Sum.inr j)))).coeff
              k)).equal
          (fcrTerm (FreeCommRing.of (Sum.inl k)))).not
    else ⊤

private lemma realize_isIrredMonicFormula {K : Type u} [_root_.Field K] (A : ValuationSubring K)
    {n : ℕ} (hn : 0 < n) (a : Fin n → K) :
    @Formula.Realize _ K (valStructure A) _ (isIrredMonicFormula n) a ↔
      Irreducible (monicPolyOver a) := by
  let _ := valStructure A
  have hreal : (isIrredMonicFormula n).Realize a ↔
      ∀ d : Fin n, 0 < (d : ℕ) → ¬ ∃ (b : Fin d → K) (r : Fin (n - d) → K),
        monicPolyOver b * monicPolyOver r = monicPolyOver a := by
    simp only [isIrredMonicFormula, realize_formula_iInf]
    refine forall_congr' fun d ↦ ?_
    split_ifs with hd
    · simp only [Formula.realize_not, Formula.realize_iExs, realize_formula_iInf,
        Formula.realize_equal, realize_fcrTerm, hd, true_implies]
      refine not_congr ⟨fun ⟨br, hbr⟩ ↦ ⟨br ∘ Sum.inl, br ∘ Sum.inr, ?_⟩,
        fun ⟨b, r, hbr⟩ ↦ ⟨Sum.elim b r, fun k ↦ ?_⟩⟩
      · have hdeg :
            (monicPolyOver (br ∘ Sum.inl) * monicPolyOver (br ∘ Sum.inr)).natDegree = n := by
          rw [Polynomial.natDegree_mul (monic_monicPolyOver _).ne_zero
              (monic_monicPolyOver _).ne_zero,
            natDegree_monicPolyOver, natDegree_monicPolyOver]
          omega
        ext k
        by_cases hk : k < n
        · have hk' := hbr ⟨k, hk⟩
          rw [← Polynomial.coeff_map, Polynomial.map_mul, map_monicPolyOver,
            map_monicPolyOver] at hk'
          have h1 : (FreeCommRing.lift (Sum.elim a br) ∘
              fun i : Fin d ↦ FreeCommRing.of (Sum.inr (Sum.inl i))) = br ∘ Sum.inl := by
            ext i; simp
          have h2 : (FreeCommRing.lift (Sum.elim a br) ∘
              fun j : Fin (n - d) ↦ FreeCommRing.of (Sum.inr (Sum.inr j))) = br ∘ Sum.inr := by
            ext j; simp
          rw [h1, h2, FreeCommRing.lift_of] at hk'
          exact hk'.trans (coeff_monicPolyOver_of_lt a ⟨k, hk⟩).symm
        · by_cases hkn : k = n
          · subst hkn
            have h1 := ((monic_monicPolyOver (br ∘ Sum.inl)).mul
              (monic_monicPolyOver (br ∘ Sum.inr))).leadingCoeff
            rw [Polynomial.leadingCoeff, hdeg] at h1
            have h2 := (monic_monicPolyOver a).leadingCoeff
            rw [Polynomial.leadingCoeff, natDegree_monicPolyOver] at h2
            rw [h1, h2]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
              Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_monicPolyOver]; omega)]
      · rw [← Polynomial.coeff_map, Polynomial.map_mul, map_monicPolyOver, map_monicPolyOver]
        have hcomp1 : (FreeCommRing.lift (Sum.elim a (Sum.elim b r)) ∘
            fun i : Fin d ↦ FreeCommRing.of (Sum.inr (Sum.inl i))) = b := by ext i; simp
        have hcomp2 : (FreeCommRing.lift (Sum.elim a (Sum.elim b r)) ∘
            fun j : Fin (n - d) ↦ FreeCommRing.of (Sum.inr (Sum.inr j))) = r := by ext j; simp
        rw [hcomp1, hcomp2, hbr, FreeCommRing.lift_of, coeff_monicPolyOver_of_lt]; rfl
    · exact ⟨fun _ h ↦ absurd h hd, fun _ ↦ BoundedFormula.realize_top.mpr trivial⟩
  rw [hreal, irreducible_iff]
  have hnotunit : ¬ IsUnit (monicPolyOver a) := fun hu ↦ by
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [natDegree_monicPolyOver] at h0; omega
  refine ⟨fun hno ↦ ⟨hnotunit, fun f g hfg ↦ ?_⟩, fun ⟨_, hfac⟩ d hd ⟨b, r, hbr⟩ ↦ ?_⟩
  · by_contra hnot; push Not at hnot
    have hf0 : f ≠ 0 := left_ne_zero_of_mul (hfg ▸ (monic_monicPolyOver a).ne_zero)
    have hg0 : g ≠ 0 := right_ne_zero_of_mul (hfg ▸ (monic_monicPolyOver a).ne_zero)
    have hsum : f.natDegree + g.natDegree = n := by
      rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, natDegree_monicPolyOver]
    have hfp : 0 < f.natDegree := Nat.pos_of_ne_zero fun h0 ↦
      hnot.1 (Polynomial.isUnit_iff_degree_eq_zero.mpr <| by
        rw [Polynomial.degree_eq_natDegree hf0, h0]; rfl)
    have hgp : 0 < g.natDegree := Nat.pos_of_ne_zero fun h0 ↦
      hnot.2 (Polynomial.isUnit_iff_degree_eq_zero.mpr <| by
        rw [Polynomial.degree_eq_natDegree hg0, h0]; rfl)
    let f₁ := C f.leadingCoeff⁻¹ * f
    let g₁ := C g.leadingCoeff⁻¹ * g
    have hf1 : f₁.Monic := Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
      (inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf0))
    have hg1 : g₁.Monic := Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
      (inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg0))
    have hmul_lc : f.leadingCoeff * g.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hfg]; exact (monic_monicPolyOver a).leadingCoeff
    have hfg1 : f₁ * g₁ = monicPolyOver a := by
      dsimp [f₁, g₁]
      rw [show C f.leadingCoeff⁻¹ * f * (C g.leadingCoeff⁻¹ * g) =
          C ((f.leadingCoeff * g.leadingCoeff)⁻¹) * (f * g) by rw [mul_inv, map_mul]; ring,
        hmul_lc, inv_one, map_one, one_mul, hfg]
    have hdeg_f1 : f₁.natDegree = f.natDegree :=
      Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf0))
    have hdeg_g1 : g₁.natDegree = n - f.natDegree := by
      rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg0))]
      omega
    exact hno ⟨f.natDegree, by omega⟩ hfp
      ⟨fun i ↦ f₁.coeff i, fun j ↦ g₁.coeff j, by
        rw [monicPolyOver_coeff f₁ hf1 hdeg_f1, monicPolyOver_coeff g₁ hg1 hdeg_g1, hfg1]⟩
  · have hd_lt := d.isLt
    rcases hfac hbr.symm with hu | hu
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [natDegree_monicPolyOver] at h0; omega
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [natDegree_monicPolyOver] at h0; omega

/-- First-order `Language.valuedRing` sentence asserting that for every monic irreducible
polynomial `P` of degree `n`, the extension `K[X]/(P)` satisfies the Artin–Schreier criterion
modulo the unique extension of the valuation subring (characterized via the field norm). -/
noncomputable def artinSchreierExtSentence (p n : ℕ) : Language.valuedRing.Sentence :=
  Formula.iAlls (Fin n) <|
    ((isIrredMonicFormula n).relabel Sum.inr).imp <|
      Formula.iAlls (Fin n) <| Formula.iExs (Fin n) <|
        fcrValPred
          (let a : Fin n → FreeCommRing (((Empty ⊕ Fin n) ⊕ Fin n) ⊕ Fin n) :=
            fun i ↦ FreeCommRing.of (Sum.inl (Sum.inl (Sum.inr i)))
          let c : Fin n → FreeCommRing (((Empty ⊕ Fin n) ⊕ Fin n) ⊕ Fin n) :=
            fun i ↦ FreeCommRing.of (Sum.inl (Sum.inr i))
          let x : Fin n → FreeCommRing (((Empty ⊕ Fin n) ⊕ Fin n) ⊕ Fin n) :=
            fun i ↦ FreeCommRing.of (Sum.inr i)
          (mulMat a c - ((mulMat a x) ^ p - mulMat a x)).det)

/-- First-order `Language.valuedRing` sentence asserting that for every monic irreducible
polynomial `P` of degree `n` and every primitive `p`-th root of unity `ζ ∈ K[X]/(P)` (cut out by
`∑_{k < p} ζ ^ k = 0`), the extension `K[X]/(P)` satisfies the Kummer-`λ^p` criterion modulo the
unique extension of the valuation subring. -/
noncomputable def kummerExtSentence (p n : ℕ) (hn : 0 < n) : Language.valuedRing.Sentence :=
  Formula.iAlls (Fin n) <|
    ((isIrredMonicFormula n).relabel Sum.inr).imp <|
      Formula.iAlls (Fin n) <|
        (Formula.iInf fun i : Fin n ↦
          (fcrTerm ((∑ k ∈ Finset.range p,
            (mulMat (fun j : Fin n ↦ FreeCommRing.of (Sum.inl (Sum.inr j)))
              (fun j : Fin n ↦ FreeCommRing.of (Sum.inr j))) ^ k) i ⟨0, hn⟩)).equal
          (fcrTerm 0)).imp <|
        Formula.iAlls (Fin n) <|
          (Formula.iSup fun i : Fin n ↦
            ((fcrTerm (FreeCommRing.of (Sum.inr i))).equal (fcrTerm 0)).not).imp <|
          Formula.iExs (Fin n) <|
            (Formula.iSup fun i : Fin n ↦
              ((fcrTerm (FreeCommRing.of (Sum.inr i))).equal (fcrTerm 0)).not) ⊓
            Formula.iExs Unit (
              let a : Fin n →
                  FreeCommRing (((((Empty ⊕ Fin n) ⊕ Fin n) ⊕ Fin n) ⊕ Fin n) ⊕ Unit) :=
                fun j ↦ FreeCommRing.of (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr j)))))
              let z : Fin n →
                  FreeCommRing (((((Empty ⊕ Fin n) ⊕ Fin n) ⊕ Fin n) ⊕ Fin n) ⊕ Unit) :=
                fun j ↦ FreeCommRing.of (Sum.inl (Sum.inl (Sum.inl (Sum.inr j))))
              let c : Fin n →
                  FreeCommRing (((((Empty ⊕ Fin n) ⊕ Fin n) ⊕ Fin n) ⊕ Fin n) ⊕ Unit) :=
                fun j ↦ FreeCommRing.of (Sum.inl (Sum.inl (Sum.inr j)))
              let x : Fin n →
                  FreeCommRing (((((Empty ⊕ Fin n) ⊕ Fin n) ⊕ Fin n) ⊕ Fin n) ⊕ Unit) :=
                fun j ↦ FreeCommRing.of (Sum.inl (Sum.inr j))
              let t := FreeCommRing.of (Sum.inr ())
              (fcrTerm (t * ((mulMat a z - 1) ^ p).det)).equal
                (fcrTerm ((mulMat a c * (mulMat a x) ^ p - 1).det)) ⊓
              fcrValPred t)

private lemma realize_artinSchreierExtSentence {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) [HenselianLocalRing A] {p n : ℕ} (hn : 0 < n) :
    @Sentence.Realize _ K (valStructure A) (artinSchreierExtSentence p n) ↔
      ∀ (a : Fin n → K) (_ : Irreducible (monicPolyOver a))
        [Fact (Irreducible (monicPolyOver a))]
        [FiniteDimensional K (AdjoinRoot (monicPolyOver a))],
        ∀ c : AdjoinRoot (monicPolyOver a), ∃ x : AdjoinRoot (monicPolyOver a),
          c - (x ^ p - x) ∈ A.algebraicExtension (AdjoinRoot (monicPolyOver a)) := by
  let _ := valStructure A
  change Formula.Realize (M := K) (artinSchreierExtSentence p n) default ↔ _
  simp only [artinSchreierExtSentence, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_relabel, Formula.realize_iExs, realize_fcrValPred]
  refine forall_congr' fun a ↦ ?_
  have hrel : (Sum.elim (default : Empty → K) a ∘ Sum.inr) = a := rfl
  rw [hrel, realize_isIrredMonicFormula A hn a]
  refine imp_congr_right fun hirr ↦ ?_
  have _ : Fact (Irreducible (monicPolyOver a)) := ⟨hirr⟩
  let E := AdjoinRoot (monicPolyOver a)
  let pb := AdjoinRoot.powerBasis hirr.ne_zero
  let b : Module.Basis (Fin n) K E :=
    pb.basis.reindex (finCongr (by rw [AdjoinRoot.powerBasis_dim, natDegree_monicPolyOver]))
  have _ : FiniteDimensional K E := Module.Finite.of_basis b
  have hdet : ∀ cv xv : Fin n → K,
      FreeCommRing.lift (Sum.elim (Sum.elim (Sum.elim (default : Empty → K) a) cv) xv)
        (mulMat (fun i ↦ FreeCommRing.of (Sum.inl (Sum.inl (Sum.inr i))))
            (fun i ↦ FreeCommRing.of (Sum.inl (Sum.inr i))) -
          ((mulMat (fun i ↦ FreeCommRing.of (Sum.inl (Sum.inl (Sum.inr i))))
              (fun i ↦ FreeCommRing.of (Sum.inr i))) ^ p -
            mulMat (fun i ↦ FreeCommRing.of (Sum.inl (Sum.inl (Sum.inr i))))
              (fun i ↦ FreeCommRing.of (Sum.inr i)))).det =
        Algebra.norm K
          (b.equivFun.symm cv - ((b.equivFun.symm xv) ^ p - b.equivFun.symm xv)) := by
    intro cv xv
    rw [RingHom.map_det, map_sub, map_sub, map_pow, mapMatrix_mulMat, mapMatrix_mulMat]
    have hc : (FreeCommRing.lift (Sum.elim (Sum.elim (Sum.elim (default : Empty → K) a) cv) xv) ∘
        fun i ↦ FreeCommRing.of (Sum.inl (Sum.inr i))) = cv := by ext i; simp
    have hx : (FreeCommRing.lift (Sum.elim (Sum.elim (Sum.elim (default : Empty → K) a) cv) xv) ∘
        fun i ↦ FreeCommRing.of (Sum.inr i)) = xv := by ext i; simp
    have ha : (FreeCommRing.lift (Sum.elim (Sum.elim (Sum.elim (default : Empty → K) a) cv) xv) ∘
        fun i ↦ FreeCommRing.of (Sum.inl (Sum.inl (Sum.inr i)))) = a := by ext i; simp
    rw [ha, hc, hx, ← leftMulMatrix_eq_mulMat a hirr cv, ← leftMulMatrix_eq_mulMat a hirr xv,
      Algebra.norm_eq_matrix_det b, map_sub, map_sub, map_pow]
  refine ⟨fun h _ _ c ↦ ?_, fun h cv ↦ ?_⟩
  · obtain ⟨xv, hxv⟩ := h (b.equivFun c)
    refine ⟨b.equivFun.symm xv, (mem_algebraicExtension_iff_norm_mem A).mpr ?_⟩
    simpa [hdet, LinearEquiv.symm_apply_apply] using hxv
  · obtain ⟨x, hx⟩ := h (b.equivFun.symm cv)
    refine ⟨b.equivFun x, ?_⟩
    rw [hdet, LinearEquiv.symm_apply_apply]
    exact (mem_algebraicExtension_iff_norm_mem A).mp hx

private lemma realize_kummerExtSentence {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) [HenselianLocalRing A] [CharZero K] {p n : ℕ} [Fact p.Prime]
    (hn : 0 < n) :
    @Sentence.Realize _ K (valStructure A) (kummerExtSentence p n hn) ↔
      ∀ (a : Fin n → K) (_ : Irreducible (monicPolyOver a))
        [Fact (Irreducible (monicPolyOver a))]
        [FiniteDimensional K (AdjoinRoot (monicPolyOver a))],
        ∀ ζ : AdjoinRoot (monicPolyOver a), IsPrimitiveRoot ζ p →
          ∀ c : AdjoinRoot (monicPolyOver a), c ≠ 0 →
            ∃ x : AdjoinRoot (monicPolyOver a), x ≠ 0 ∧
              (c * x ^ p - 1) / (ζ - 1) ^ p ∈
                A.algebraicExtension (AdjoinRoot (monicPolyOver a)) := by
  have hp : p.Prime := Fact.out
  let _ := valStructure A
  change Formula.Realize (M := K) (kummerExtSentence p n hn) default ↔ _
  simp only [kummerExtSentence, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_relabel,
    Formula.realize_iExs, Formula.realize_inf, Formula.realize_not, Formula.realize_equal,
    realize_formula_iInf, realize_formula_iSup, realize_fcrTerm, realize_fcrValPred, map_zero]
  refine forall_congr' fun a ↦ ?_
  have hrel : (Sum.elim (default : Empty → K) a ∘ Sum.inr) = a := rfl
  rw [hrel, realize_isIrredMonicFormula A hn a]
  refine imp_congr_right fun hirr ↦ ?_
  have _ : Fact (Irreducible (monicPolyOver a)) := ⟨hirr⟩
  let E := AdjoinRoot (monicPolyOver a)
  let pb := AdjoinRoot.powerBasis hirr.ne_zero
  let b : Module.Basis (Fin n) K E :=
    pb.basis.reindex (finCongr (by rw [AdjoinRoot.powerBasis_dim, natDegree_monicPolyOver]))
  have _ : FiniteDimensional K E := Module.Finite.of_basis b
  have _ : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have hne0_iff : ∀ v : Fin n → K, (∃ i : Fin n, v i ≠ 0) ↔ b.equivFun.symm v ≠ 0 := fun v ↦ by
    rw [ne_eq, b.equivFun.symm.map_eq_zero_iff, ← ne_eq, Function.ne_iff]
    rfl
  have hprim_iff : ∀ zv : Fin n → K,
      (∀ i : Fin n, (∑ k ∈ Finset.range p, (mulMat a zv) ^ k) i ⟨0, hn⟩ = 0) ↔
        IsPrimitiveRoot (b.equivFun.symm zv) p := fun zv ↦ by
    set ζ := b.equivFun.symm zv
    have hcol : ∀ i : Fin n, (∑ k ∈ Finset.range p, (mulMat a zv) ^ k) i ⟨0, hn⟩ =
        b.repr (∑ k ∈ Finset.range p, ζ ^ k) i := fun i ↦ by
      rw [← leftMulMatrix_eq_mulMat a hirr zv]
      have h1 : ∑ k ∈ Finset.range p, (Algebra.leftMulMatrix b ζ) ^ k =
          Algebra.leftMulMatrix b (∑ k ∈ Finset.range p, ζ ^ k) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ (map_pow (Algebra.leftMulMatrix b) ζ k).symm
      rw [h1, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
      change b.repr ((∑ k ∈ Finset.range p, ζ ^ k) * b ⟨0, hn⟩) i = _
      have hb0 : b ⟨0, hn⟩ = 1 := by simp [b, pb]
      rw [hb0, mul_one]
    simp_rw [hcol]
    have hsum0_iff : (∀ i : Fin n, b.repr (∑ k ∈ Finset.range p, ζ ^ k) i = 0) ↔
        ∑ k ∈ Finset.range p, ζ ^ k = 0 := by
      rw [← b.repr.map_eq_zero_iff, Finsupp.ext_iff]; rfl
    rw [hsum0_iff, IsPrimitiveRoot.iff_orderOf]
    refine ⟨fun h0 ↦ orderOf_eq_prime
      (sub_eq_zero.mp (by rw [← geom_sum_mul, h0, zero_mul]))
      (fun h1 ↦ by
        rw [h1] at h0
        simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h0
        exact Nat.cast_ne_zero.mpr hp.ne_zero h0),
      fun hord ↦ ?_⟩
    have hζ : IsPrimitiveRoot ζ p := IsPrimitiveRoot.iff_orderOf.mpr hord
    exact mul_right_cancel₀ (sub_ne_zero.mpr (hζ.ne_one hp.one_lt))
      (by rw [geom_sum_mul, hζ.pow_eq_one, sub_self, zero_mul])
  have hval_iff : ∀ (zv cv xv : Fin n → K), IsPrimitiveRoot (b.equivFun.symm zv) p →
      ((∃ t : K, t * ((mulMat a zv - 1) ^ p).det =
          (mulMat a cv * (mulMat a xv) ^ p - 1).det ∧ t ∈ A) ↔
        (b.equivFun.symm cv * (b.equivFun.symm xv) ^ p - 1) / (b.equivFun.symm zv - 1) ^ p ∈
          A.algebraicExtension E) := fun zv cv xv hζ ↦ by
    set ζ := b.equivFun.symm zv
    set c := b.equivFun.symm cv
    set x := b.equivFun.symm xv
    have hden : ((mulMat a zv - 1) ^ p).det = Algebra.norm K ((ζ - 1) ^ p) := by
      rw [← leftMulMatrix_eq_mulMat a hirr zv, Algebra.norm_eq_matrix_det b,
        map_pow, map_sub, map_one]
    have hnum : (mulMat a cv * (mulMat a xv) ^ p - 1).det = Algebra.norm K (c * x ^ p - 1) := by
      rw [← leftMulMatrix_eq_mulMat a hirr cv, ← leftMulMatrix_eq_mulMat a hirr xv,
        Algebra.norm_eq_matrix_det b, map_sub, map_mul, map_pow, map_one]
    have hden0 : Algebra.norm K ((ζ - 1) ^ p) ≠ 0 :=
      (Algebra.norm_eq_zero_iff (R := K)).not.mpr
        (pow_ne_zero p (sub_ne_zero.mpr (hζ.ne_one hp.one_lt)))
    have hdiv : Algebra.norm K ((c * x ^ p - 1) / (ζ - 1) ^ p) =
        Algebra.norm K (c * x ^ p - 1) / Algebra.norm K ((ζ - 1) ^ p) :=
      (eq_div_iff hden0).mpr <| by
        rw [← map_mul, div_mul_cancel₀ _ (pow_ne_zero p (sub_ne_zero.mpr (hζ.ne_one hp.one_lt)))]
    rw [hden, hnum, mem_algebraicExtension_iff_norm_mem, hdiv]
    exact ⟨fun ⟨t, ht, htA⟩ ↦ by rwa [(eq_div_iff hden0).mpr ht] at htA,
      fun hA ↦ ⟨_, div_mul_cancel₀ _ hden0, hA⟩⟩
  have hlift_z : ∀ zv : Fin n → K, ∀ i : Fin n,
      FreeCommRing.lift (Sum.elim (Sum.elim (default : Empty → K) a) zv)
        ((∑ k ∈ Finset.range p, (mulMat (fun j ↦ FreeCommRing.of (Sum.inl (Sum.inr j)))
          (fun j ↦ FreeCommRing.of (Sum.inr j))) ^ k) i ⟨0, hn⟩) =
      (∑ k ∈ Finset.range p, (mulMat a zv) ^ k) i ⟨0, hn⟩ := fun zv i ↦ by
    have ha : (FreeCommRing.lift (Sum.elim (Sum.elim (default : Empty → K) a) zv) ∘
        fun j : Fin n ↦ FreeCommRing.of (Sum.inl (Sum.inr j))) = a := by ext j; simp
    have hz : (FreeCommRing.lift (Sum.elim (Sum.elim (default : Empty → K) a) zv) ∘
        fun j : Fin n ↦ FreeCommRing.of (Sum.inr j)) = zv := by ext j; simp
    have hm : (FreeCommRing.lift (Sum.elim (Sum.elim (default : Empty → K) a) zv)).mapMatrix
        (∑ k ∈ Finset.range p, (mulMat (fun j ↦ FreeCommRing.of (Sum.inl (Sum.inr j)))
          (fun j ↦ FreeCommRing.of (Sum.inr j))) ^ k) =
        ∑ k ∈ Finset.range p, (mulMat a zv) ^ k := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [map_pow, mapMatrix_mulMat, ha, hz]
    exact congrFun (congrFun hm i) ⟨0, hn⟩
  have hlift_t : ∀ (zv cv xv : Fin n → K) (t : Unit → K),
      FreeCommRing.lift
        (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (default : Empty → K) a) zv) cv) xv) t)
        (FreeCommRing.of (Sum.inr ()) * ((mulMat
          (fun j ↦ FreeCommRing.of (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr j))))))
          (fun j ↦ FreeCommRing.of (Sum.inl (Sum.inl (Sum.inl (Sum.inr j))))) - 1) ^ p).det) =
        t () * ((mulMat a zv - 1) ^ p).det ∧
      FreeCommRing.lift
        (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (default : Empty → K) a) zv) cv) xv) t)
        ((mulMat (fun j ↦ FreeCommRing.of (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr j))))))
            (fun j ↦ FreeCommRing.of (Sum.inl (Sum.inl (Sum.inr j)))) *
          (mulMat (fun j ↦ FreeCommRing.of (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr j))))))
            (fun j ↦ FreeCommRing.of (Sum.inl (Sum.inr j)))) ^ p - 1).det) =
        (mulMat a cv * (mulMat a xv) ^ p - 1).det := fun zv cv xv t ↦ by
    let φ := FreeCommRing.lift
      (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (default : Empty → K) a) zv) cv) xv) t)
    have ha : (φ ∘ fun j : Fin n ↦
        FreeCommRing.of (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr j)))))) = a := by
      ext j; simp [φ]
    have hz : (φ ∘ fun j : Fin n ↦
        FreeCommRing.of (Sum.inl (Sum.inl (Sum.inl (Sum.inr j))))) = zv := by
      ext j; simp [φ]
    have hc : (φ ∘ fun j : Fin n ↦
        FreeCommRing.of (Sum.inl (Sum.inl (Sum.inr j)))) = cv := by
      ext j; simp [φ]
    have hx : (φ ∘ fun j : Fin n ↦
        FreeCommRing.of (Sum.inl (Sum.inr j))) = xv := by
      ext j; simp [φ]
    constructor
    · change φ _ = _
      rw [map_mul, show φ (FreeCommRing.of (Sum.inr ())) = t () by simp [φ], RingHom.map_det,
        map_pow, map_sub, map_one, mapMatrix_mulMat, ha, hz]
    · change φ _ = _
      rw [RingHom.map_det, map_sub, map_mul, map_pow, map_one, mapMatrix_mulMat, mapMatrix_mulMat,
        ha, hc, hx]
  refine ⟨fun h _ _ ζ hζ c hc0 ↦ ?_, fun h zv hzv cv hcv ↦ ?_⟩
  · have hzv := (hprim_iff (b.equivFun ζ)).mpr (by simpa using hζ)
    have hcv := (hne0_iff (b.equivFun c)).mpr (by simpa using hc0)
    obtain ⟨xv, hxv0, ⟨t, hteq, htA⟩⟩ :=
      h (b.equivFun ζ) (fun i ↦ by rw [hlift_z]; exact hzv i) (b.equivFun c) (by simpa using hcv)
    have hlt := hlift_t (b.equivFun ζ) (b.equivFun c) xv t
    refine ⟨b.equivFun.symm xv, (hne0_iff xv).mp (by simpa using hxv0), ?_⟩
    have hmem := (hval_iff (b.equivFun ζ) (b.equivFun c) xv (by simpa using hζ)).mp
      ⟨t (), hlt.1.symm.trans (hteq.trans hlt.2), by simpa using htA⟩
    simpa using hmem
  · have hζ : IsPrimitiveRoot (b.equivFun.symm zv) p :=
      (hprim_iff zv).mp fun i ↦ by rw [← hlift_z zv i]; exact hzv i
    obtain ⟨x, hx0, hxA⟩ := h (b.equivFun.symm zv) hζ (b.equivFun.symm cv)
      ((hne0_iff cv).mp (by simpa using hcv))
    obtain ⟨t, hteq, htA⟩ := (hval_iff zv cv (b.equivFun x) hζ).mpr (by simpa using hxA)
    have hlt := hlift_t zv cv (b.equivFun x) (fun _ ↦ t)
    refine ⟨b.equivFun x, by simpa using (hne0_iff (b.equivFun x)).mpr (by simpa using hx0),
      fun _ ↦ t, hlt.1.trans (hteq.trans hlt.2.symm), by simpa using htA⟩

private lemma exists_adjoinRoot_algEquiv_monicPolyOver {K : Type u} [_root_.Field K]
    [PerfectField K] (E : Type u) [_root_.Field E] [Algebra K E] [FiniteDimensional K E] :
    ∃ (n : ℕ) (_ : 0 < n) (a : Fin n → K) (_ : Irreducible (monicPolyOver a)),
      Nonempty (AdjoinRoot (monicPolyOver a) ≃ₐ[K] E) := by
  obtain ⟨α, hα_top⟩ := Field.exists_primitive_element K E
  let P := minpoly K α
  have hP_int : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  let n : ℕ := P.natDegree
  let a : Fin n → K := fun i ↦ P.coeff i
  have hP_eq : monicPolyOver a = P := monicPolyOver_coeff P (minpoly.monic hP_int) rfl
  have hirr : Irreducible (monicPolyOver a) := by rw [hP_eq]; exact minpoly.irreducible hP_int
  have _ : Fact (Irreducible (monicPolyOver a)) := ⟨hirr⟩
  let f : AdjoinRoot (monicPolyOver a) →ₐ[K] E :=
    AdjoinRoot.liftAlgHom _ (Algebra.ofId K E) α (by rw [hP_eq]; exact minpoly.aeval K α)
  have hsurj : Function.Surjective f := fun y ↦ by
    have hy : y ∈ Algebra.adjoin K ({α} : Set E) := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hP_int.isAlgebraic, hα_top]
      trivial
    obtain ⟨q, rfl⟩ := Algebra.adjoin_singleton_eq_range_aeval K α ▸ hy
    refine ⟨AdjoinRoot.mk _ q, ?_⟩
    rw [← AdjoinRoot.aeval_eq q, ← Polynomial.aeval_algHom_apply, AdjoinRoot.liftAlgHom_root]
    rfl
  exact ⟨n, minpoly.natDegree_pos hP_int, a, hirr,
    ⟨AlgEquiv.ofBijective f ⟨f.injective, hsurj⟩⟩⟩

private lemma comap_algEquiv_algebraicExtension_cross {K E₁ E₂ : Type*} [_root_.Field K]
    [_root_.Field E₁] [_root_.Field E₂] [Algebra K E₁] [Algebra K E₂]
    [Algebra.IsAlgebraic K E₁] [Algebra.IsAlgebraic K E₂]
    (A : ValuationSubring K) [HenselianLocalRing A] (e : E₁ ≃ₐ[K] E₂) :
    (A.algebraicExtension E₂).comap e.toRingHom = A.algebraicExtension E₁ :=
  ValuationSubring.eq_of_comap_eq A (by
    ext x; change e (algebraMap K E₁ x) ∈ A.algebraicExtension E₂ ↔ x ∈ A
    rw [e.commutes]; exact SetLike.ext_iff.mp (A.comap_algebraicExtension (L := E₂)) x)
    (A.comap_algebraicExtension (L := E₁))

private lemma isDefectless_of_forall_kummer_ext {L : Type v} [_root_.Field L]
    (B : ValuationSubring L) [HenselianLocalRing B] [CharZero L] (p : ℕ) [Fact p.Prime]
    [CharP (ResidueField B) p] [PerfectField (ResidueField B)] (hpdiv : B.IsPDivisibleValueGroup p)
    (hKum : ∀ (F : Type v) [_root_.Field F] [Algebra L F] [FiniteDimensional L F]
      (ζ : F), IsPrimitiveRoot ζ p →
      ∀ c : F, c ≠ 0 → ∃ x : F, x ≠ 0 ∧ (c * x ^ p - 1) / (ζ - 1) ^ p ∈ B.algebraicExtension F) :
    B.IsDefectless := by
  have hp : p.Prime := Fact.out
  rw [ValuationSubring.isDefectless_iff_forall_prime_deg_galois B p]
  intro E _ _ _ M _ _ _ _ hfin
  let _ : Algebra L M := ((algebraMap E M).comp (algebraMap L E)).toAlgebra
  have _ : IsScalarTower L E M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let Kbar := AlgebraicClosure M
  have _ : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  have _ : CharZero Kbar := charZero_of_injective_algebraMap (algebraMap E Kbar).injective
  let Φ : E[X] := ∑ k ∈ Finset.range p, X ^ k
  have hΦ_deg : Φ.natDegree = p - 1 := by
    have hp1 := hp.one_lt
    have hsplit : Φ = X ^ (p - 1) + ∑ k ∈ Finset.range (p - 1), X ^ k := by
      dsimp [Φ]; nth_rw 1 [show p = (p - 1) + 1 by omega]
      rw [Finset.sum_range_succ, add_comm]
    have hlt : (∑ k ∈ Finset.range (p - 1), (X : E[X]) ^ k).degree <
        (X ^ (p - 1) : E[X]).degree := by
      rw [Polynomial.degree_X_pow]
      exact lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun k hk ↦ by
          rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk))
    rw [hsplit, Polynomial.natDegree_eq_of_degree_eq_some
      (by rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow])]
  have hΦ_ne0 : Φ ≠ 0 := fun h0 ↦ by
    have := hΦ_deg; rw [h0, Polynomial.natDegree_zero] at this; have := hp.one_lt; omega
  obtain ⟨ζ, hζ_root⟩ := IsAlgClosed.exists_root (Φ.map (algebraMap E Kbar)) (by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap E Kbar).injective,
      Polynomial.degree_eq_natDegree hΦ_ne0, hΦ_deg]
    exact_mod_cast (show p - 1 ≠ 0 by have := hp.one_lt; omega))
  have hζ_sum : ∑ k ∈ Finset.range p, ζ ^ k = 0 := by
    simpa [Φ, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_finsetSum] using hζ_root
  have hζ_prim : IsPrimitiveRoot ζ p := IsPrimitiveRoot.iff_orderOf.mpr <| orderOf_eq_prime
    (sub_eq_zero.mp (by rw [← geom_sum_mul, hζ_sum, zero_mul]))
    (fun h1 ↦ by
      rw [h1] at hζ_sum
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hζ_sum
      exact Nat.cast_ne_zero.mpr hp.ne_zero hζ_sum)
  let F : IntermediateField E Kbar := IntermediateField.adjoin E {ζ}
  have hζ_aeval : Polynomial.aeval ζ Φ = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hζ_root
  have hζ_int : IsIntegral E ζ := IsAlgebraic.isIntegral ⟨Φ, hΦ_ne0, hζ_aeval⟩
  have hfin_EF_lt : Module.finrank E F < p := by
    rw [IntermediateField.adjoin.finrank hζ_int]
    have hdvd : minpoly E ζ ∣ Φ := minpoly.dvd E ζ hζ_aeval
    have hle := Polynomial.natDegree_le_of_dvd hdvd hΦ_ne0; rw [hΦ_deg] at hle
    have := hp.pos; omega
  have _ : FiniteDimensional E F := IntermediateField.adjoin.finiteDimensional hζ_int
  have _ : FiniteDimensional L F := Module.Finite.trans E F
  have hnot_dvd : ¬ p ∣ Module.finrank E F :=
    Nat.not_dvd_of_pos_of_lt Module.finrank_pos hfin_EF_lt
  let OE := B.algebraicExtension E
  have _ : CharP (ResidueField OE) p :=
    (RingHom.charP_iff_charP (residueFieldMap (B.comap_algebraicExtension (L := E))) p).mp
      inferInstance
  have hd_EF : henselianDefect (OE.comap_algebraicExtension (L := F)) = 1 :=
    ValuationSubring.henselianDefect_eq_one_of_not_dvd_finrank OE p hnot_dvd
  let N : IntermediateField M Kbar := IntermediateField.adjoin M {ζ}
  have hζ_intM : IsIntegral M ζ := hζ_int.tower_top
  have _ : FiniteDimensional M N := IntermediateField.adjoin.finiteDimensional hζ_intM
  have _ : FiniteDimensional E N := Module.Finite.trans M N
  have _ : Algebra.IsAlgebraic E N := Algebra.IsAlgebraic.of_finite E N
  have _ : IsScalarTower L E N := ⟨fun l e x ↦ Subtype.ext (smul_assoc l e x.1)⟩
  have _ : FiniteDimensional L N := Module.Finite.trans E N
  have _ : Algebra.IsAlgebraic L N := Algebra.IsAlgebraic.of_finite L N
  let fFN : F →ₐ[E] N :=
    { toFun := fun x ↦ ⟨x.1, by
        have hx : x.1 ∈ Algebra.adjoin E ({ζ} : Set Kbar) := by
          rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζ_int.isAlgebraic]
          exact x.2
        let NS : Subalgebra E Kbar :=
          { N.toSubring with
            algebraMap_mem' := fun e ↦ IntermediateField.algebraMap_mem N (algebraMap E M e) }
        exact (Algebra.adjoin_le (Set.singleton_subset_iff.mpr
          (IntermediateField.mem_adjoin_simple_self M ζ)) : Algebra.adjoin E {ζ} ≤ NS) hx⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
      commutes' := fun _ ↦ rfl }
  let _ : Algebra F N := fFN.toAlgebra
  have _ : IsScalarTower E F N := ⟨fun e x y ↦ Subtype.ext (smul_mul_assoc e x.1 y.1)⟩
  have _ : IsScalarTower L F N := ⟨fun l x y ↦ Subtype.ext (smul_mul_assoc l x.1 y.1)⟩
  have _ : FiniteDimensional F N := Module.Finite.right E F N
  obtain ⟨θ, hθ_top⟩ := Field.exists_primitive_element E M
  let q := minpoly E θ
  have hq_int : IsIntegral E θ := Algebra.IsIntegral.isIntegral θ
  have hq_deg : q.natDegree = p := by
    have h1 := IntermediateField.adjoin.finrank hq_int; rw [hθ_top] at h1
    have h2 := IntermediateField.topEquiv.toLinearEquiv.finrank_eq.trans hfin
    dsimp [q]; omega
  have hθN_root : Polynomial.aeval (algebraMap M N θ) (q.map (algebraMap E F)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    change Polynomial.aeval ((IsScalarTower.toAlgHom E M N) θ) q = 0
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hFN_adjoin : Algebra.adjoin F ({algebraMap M N θ} : Set N) = ⊤ := by
    rw [_root_.eq_top_iff]; intro w _
    have hw : w.1 ∈ Algebra.adjoin M ({ζ} : Set Kbar) := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζ_intM.isAlgebraic]
      exact w.2
    obtain ⟨r, hr⟩ := Algebra.adjoin_singleton_eq_range_aeval M ζ ▸ hw
    have hw_eq : w = r.eval₂ (algebraMap M N)
        (algebraMap F N ⟨ζ, IntermediateField.mem_adjoin_simple_self E ζ⟩) :=
      Subtype.ext (by
        rw [← hr]
        change (Polynomial.aeval ζ r : Kbar) = N.toSubring.subtype _
        rw [Polynomial.aeval_def, Polynomial.hom_eval₂]; rfl)
    rw [hw_eq]
    refine Polynomial.induction_on' r (fun u v hu hv ↦ by
      rw [Polynomial.eval₂_add]; exact Subalgebra.add_mem _ hu hv) (fun k m ↦ ?_)
    rw [Polynomial.eval₂_monomial]
    have hm : algebraMap M N m ∈ Algebra.adjoin F ({algebraMap M N θ} : Set N) := by
      have hm' : m ∈ Algebra.adjoin E ({θ} : Set M) := by
        rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hq_int.isAlgebraic,
          hθ_top]
        trivial
      obtain ⟨s, rfl⟩ := Algebra.adjoin_singleton_eq_range_aeval E θ ▸ hm'
      change (IsScalarTower.toAlgHom E M N) (Polynomial.aeval θ s) ∈ _
      rw [← Polynomial.aeval_algHom_apply]
      change Polynomial.aeval (algebraMap M N θ) s ∈ _
      rw [← Polynomial.aeval_map_algebraMap F]
      exact Polynomial.aeval_mem_adjoin_singleton F _
    exact Subalgebra.mul_mem _ hm (Subalgebra.pow_mem _ (Subalgebra.algebraMap_mem _ _) k)
  have _ : Polynomial.IsSplittingField F N (q.map (algebraMap E F)) :=
    ⟨by rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq E F N,
          IsScalarTower.algebraMap_eq E M N, ← Polynomial.map_map]
        exact (Normal.splits (inferInstance : Normal E M) θ).map (algebraMap M N),
     by rw [_root_.eq_top_iff]; intro w _
        exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr <|
          (Polynomial.mem_rootSet_of_ne (Polynomial.map_ne_zero (minpoly.monic hq_int).ne_zero)).mpr
            hθN_root) (hFN_adjoin ▸ Algebra.mem_top)⟩
  have _ : Normal F N := Normal.of_isSplittingField (q.map (algebraMap E F))
  have _ : CharZero F := charZero_of_injective_algebraMap (algebraMap E F).injective
  have _ : IsGalois F N := ⟨⟩
  have hfin_FN : Module.finrank F N = p := by
    have hle : Module.finrank F N ≤ p := by
      have htop' : F⟮algebraMap M N θ⟯ = ⊤ :=
        IntermediateField.toSubalgebra_injective (by
          rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
            (Algebra.IsAlgebraic.isAlgebraic _), hFN_adjoin]; rfl)
      have h1 := IntermediateField.adjoin.finrank
        (Algebra.IsIntegral.isIntegral (R := F) (algebraMap M N θ))
      rw [htop', IntermediateField.topEquiv.toLinearEquiv.finrank_eq] at h1
      rw [h1]
      exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd F _ hθN_root)
        (Polynomial.map_ne_zero (minpoly.monic hq_int).ne_zero)).trans
        (by rw [Polynomial.natDegree_map_eq_of_injective (algebraMap E F).injective, hq_deg])
    have hdvd : p ∣ Module.finrank F N := by
      have hm1 := Module.finrank_mul_finrank E F N
      have hm2 := Module.finrank_mul_finrank E M N
      rw [hfin] at hm2
      exact (hp.dvd_mul.mp ⟨Module.finrank M N, hm1.trans hm2.symm⟩).resolve_left hnot_dvd
    exact le_antisymm hle (Nat.le_of_dvd Module.finrank_pos hdvd)
  let OF := B.algebraicExtension F
  have _ : CharP (ResidueField OF) p :=
    (RingHom.charP_iff_charP (residueFieldMap (B.comap_algebraicExtension (L := F))) p).mp
      inferInstance
  have _ : B.valuation.HasExtension OF.valuation :=
    (B.hasExtension_valuation_iff OF).mpr
      (mem_extensions_iff.mpr (B.comap_algebraicExtension (L := F)))
  have _ : FiniteDimensional (ResidueField B) (ResidueField OF) :=
    B.finiteDimensional_residueField OF
  have _ : PerfectField (ResidueField OF) := Algebra.IsAlgebraic.perfectField (ResidueField B)
  have hOF_pdiv : OF.IsPDivisibleValueGroup p :=
    ValuationSubring.isPDivisibleValueGroup_algebraicExtension B hp.ne_zero hpdiv
  have hζF : IsPrimitiveRoot (⟨ζ, IntermediateField.mem_adjoin_simple_self E ζ⟩ : F) p :=
    IsPrimitiveRoot.of_map_of_injective (f := F.val.toRingHom) hζ_prim F.val.injective
  have hd_FN : henselianDefect (OF.comap_algebraicExtension (L := N)) = 1 :=
    (ValuationSubring.forall_prime_deg_galois_henselianDefect_eq_one_iff_kummer OF p hOF_pdiv
      hζF).mpr (hKum F _ hζF) N hfin_FN
  have hEFN_eq : OE.algebraicExtension F = OF :=
    ValuationSubring.algebraicExtension_algebraicExtension B
  have hEN_eq : OF.algebraicExtension N = OE.algebraicExtension N := by
    rw [ValuationSubring.algebraicExtension_algebraicExtension,
      ValuationSubring.algebraicExtension_algebraicExtension]
  have hBC1 : (OE.algebraicExtension N).comap (algebraMap F N) = OE.algebraicExtension F := by
    rw [hEFN_eq, ← hEN_eq]; exact comap_algebraicExtension _
  have hd_EN : henselianDefect (OE.comap_algebraicExtension (L := N)) = 1 := by
    rw [henselianDefect_tower (A := OE) (OE.comap_algebraicExtension (L := F)) hBC1
        (OE.comap_algebraicExtension (L := N)),
      hd_EF, henselianDefect_eq_of_eq hEFN_eq hEN_eq.symm hBC1
        (OF.comap_algebraicExtension (L := N)), hd_FN, mul_one]
  have hBC2 : (OE.algebraicExtension N).comap (algebraMap M N) = OE.algebraicExtension M := by
    rw [← ValuationSubring.algebraicExtension_algebraicExtension OE (L := M) (M := N)]
    exact comap_algebraicExtension _
  exact Nat.eq_one_of_mul_eq_one_right
    (hd_EN ▸ henselianDefect_tower (A := OE) (OE.comap_algebraicExtension (L := M)) hBC2
      (OE.comap_algebraicExtension (L := N))).symm

/-- **Elementary invariance of tameness (`ValuationSubring.IsTame`).**
If two valued fields `(K, A)` and `(L, B)` are elementarily equivalent in `Language.valuedRing`
and `A` is tame, then `B` is tame. -/
theorem valElemEquiv_isTame {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L} (h : ValElemEquiv A B) (hA : A.IsTame) :
    B.IsTame := by
  have hres : RingElemEquiv (ResidueField A) (ResidueField B) :=
    residueField_ringElemEquiv_of_valElemEquiv h
  have _ : HenselianLocalRing A := hA.1
  have _ : HenselianLocalRing B := henselianLocalRing_of_valElemEquiv h hA.1
  have _ : PerfectField (ResidueField A) := hA.2.2.1
  have _ : PerfectField (ResidueField B) := hres.perfectField_iff.mp hA.2.2.1
  have hB_pdiv : ∀ p : ℕ, p.Prime → CharP (ResidueField B) p → B.IsPDivisibleValueGroup p :=
    fun p hp hcharB ↦ n_divisible_valueGroup_of_valElemEquiv h hp.ne_zero
      (hA.2.2.2 p hp ((hres.charP_iff p).mpr hcharB))
  refine isTame_iff.mpr ⟨inferInstance, ?_, inferInstance, hB_pdiv⟩
  rcases CharP.char_is_prime_or_zero (ResidueField B) (ringChar (ResidueField B)) with hp | h0
  · set p := ringChar (ResidueField B)
    have _ : Fact p.Prime := ⟨hp⟩
    have _ : CharP (ResidueField B) p := ringChar.charP (ResidueField B)
    have _ : CharP (ResidueField A) p := (hres.charP_iff p).mpr inferInstance
    have _ : PerfectField K := hA.perfectField
    have _ : PerfectField L := h.ringElemEquiv.perfectField_iff.mp inferInstance
    rcases CharP.char_is_prime_or_zero L (ringChar L) with hq | hq0
    · have hqp : ringChar L = p := by
        have _ : CharP L (ringChar L) := ringChar.charP L
        have hzero : ((ringChar L : ℕ) : ResidueField B) = 0 := by
          rw [← map_natCast (residue B), show ((ringChar L : ℕ) : B) = 0 from
            Subtype.ext (CharP.cast_eq_zero L _), map_zero]
        exact (hq.dvd_iff_eq hp.ne_one).mp
          ((CharP.cast_eq_zero_iff (ResidueField B) p _).mp hzero)
      have _ : CharP L p := hqp ▸ ringChar.charP L
      have _ : CharP K p := (h.ringElemEquiv.charP_iff p).mpr inferInstance
      rw [ValuationSubring.isDefectless_iff_forall_prime_deg_galois B p]
      intro E _ _ _ M _ _ _ _ hfin
      obtain ⟨n, hn, a, hirr, ⟨e⟩⟩ := exists_adjoinRoot_algEquiv_monicPolyOver (K := L) E
      have _ : Fact (Irreducible (monicPolyOver a)) := ⟨hirr⟩
      have _ : FiniteDimensional L (AdjoinRoot (monicPolyOver a)) :=
        Module.Finite.of_basis (AdjoinRoot.powerBasis hirr.ne_zero).basis
      have hsentA : @Sentence.Realize _ K (valStructure A) (artinSchreierExtSentence p n) := by
        rw [realize_artinSchreierExtSentence A hn]; intro a' _ _ _
        let E' := AdjoinRoot (monicPolyOver a')
        let OE' := A.algebraicExtension E'
        have _ : CharP E' p := (RingHom.charP_iff_charP (algebraMap K E') p).mp inferInstance
        have _ : CharP (ResidueField OE') p :=
          (RingHom.charP_iff_charP (residueFieldMap (A.comap_algebraicExtension (L := E'))) p).mp
            inferInstance
        have _ : A.valuation.HasExtension OE'.valuation :=
          (A.hasExtension_valuation_iff OE').mpr
            (mem_extensions_iff.mpr (A.comap_algebraicExtension (L := E')))
        have _ : FiniteDimensional (ResidueField A) (ResidueField OE') :=
          A.finiteDimensional_residueField OE'
        have _ : PerfectField (ResidueField OE') :=
          Algebra.IsAlgebraic.perfectField (ResidueField A)
        exact (ValuationSubring.forall_prime_deg_galois_henselianDefect_eq_one_iff_artinSchreier
            OE' p (ValuationSubring.isPDivisibleValueGroup_algebraicExtension A hp.ne_zero
              (hA.2.2.2 p hp inferInstance))).mp
          (fun M' _ _ _ _ _ ↦ (isDefectless_iff_henselianDefect_eq_one OE').mp
            (isDefectless_algebraicExtension hA.2.1) M')
      have hAS_adjoin := (realize_artinSchreierExtSentence B hn).mp
        ((valElemEquiv_iff.mp h (artinSchreierExtSentence p n)).mp hsentA) a hirr
      let OE := B.algebraicExtension E
      have _ : CharP E p := (RingHom.charP_iff_charP (algebraMap L E) p).mp inferInstance
      have _ : CharP (ResidueField OE) p :=
        (RingHom.charP_iff_charP (residueFieldMap (B.comap_algebraicExtension (L := E))) p).mp
          inferInstance
      have _ : B.valuation.HasExtension OE.valuation :=
        (B.hasExtension_valuation_iff OE).mpr
          (mem_extensions_iff.mpr (B.comap_algebraicExtension (L := E)))
      have _ : FiniteDimensional (ResidueField B) (ResidueField OE) :=
        B.finiteDimensional_residueField OE
      have _ : PerfectField (ResidueField OE) := Algebra.IsAlgebraic.perfectField (ResidueField B)
      refine (ValuationSubring.forall_prime_deg_galois_henselianDefect_eq_one_iff_artinSchreier OE p
        (ValuationSubring.isPDivisibleValueGroup_algebraicExtension B hp.ne_zero
          (hB_pdiv p hp inferInstance))).mpr (fun c ↦ ?_) M hfin
      obtain ⟨x, hx⟩ := hAS_adjoin (e.symm c)
      refine ⟨e x, ?_⟩
      have hcom := comap_algEquiv_algebraicExtension_cross B e
      have : e (e.symm c - (x ^ p - x)) ∈ OE := (SetLike.ext_iff.mp hcom _).mpr hx
      simpa [map_sub, map_pow] using this
    · have _ : CharP L 0 := hq0 ▸ ringChar.charP L
      have _ : CharZero L := CharP.charP_to_charZero L
      have _ : CharZero K := h.ringElemEquiv.charZero_iff.mpr inferInstance
      refine isDefectless_of_forall_kummer_ext B p (hB_pdiv p hp inferInstance)
        fun F _ _ _ ζ hζ c hc0 ↦ ?_
      obtain ⟨n, hn, a, hirr, ⟨e⟩⟩ := exists_adjoinRoot_algEquiv_monicPolyOver (K := L) F
      have _ : Fact (Irreducible (monicPolyOver a)) := ⟨hirr⟩
      have _ : FiniteDimensional L (AdjoinRoot (monicPolyOver a)) :=
        Module.Finite.of_basis (AdjoinRoot.powerBasis hirr.ne_zero).basis
      have hsentA : @Sentence.Realize _ K (valStructure A) (kummerExtSentence p n hn) := by
        rw [realize_kummerExtSentence A hn]; intro a' _ _ _ ζ' hζ'
        let E' := AdjoinRoot (monicPolyOver a')
        let OE' := A.algebraicExtension E'
        have _ : CharZero E' := charZero_of_injective_algebraMap (algebraMap K E').injective
        have _ : CharP (ResidueField OE') p :=
          (RingHom.charP_iff_charP (residueFieldMap (A.comap_algebraicExtension (L := E'))) p).mp
            inferInstance
        have _ : A.valuation.HasExtension OE'.valuation :=
          (A.hasExtension_valuation_iff OE').mpr
            (mem_extensions_iff.mpr (A.comap_algebraicExtension (L := E')))
        have _ : FiniteDimensional (ResidueField A) (ResidueField OE') :=
          A.finiteDimensional_residueField OE'
        have _ : PerfectField (ResidueField OE') :=
          Algebra.IsAlgebraic.perfectField (ResidueField A)
        exact (ValuationSubring.forall_prime_deg_galois_henselianDefect_eq_one_iff_kummer OE' p
          (ValuationSubring.isPDivisibleValueGroup_algebraicExtension A hp.ne_zero
            (hA.2.2.2 p hp inferInstance)) hζ').mp
          (fun M' _ _ _ _ _ ↦ (isDefectless_iff_henselianDefect_eq_one OE').mp
            (isDefectless_algebraicExtension hA.2.1) M')
      have hKum_adjoin := (realize_kummerExtSentence B hn).mp
        ((valElemEquiv_iff.mp h (kummerExtSentence p n hn)).mp hsentA) a hirr
      obtain ⟨x, hx0, hx⟩ := hKum_adjoin (e.symm ζ) (hζ.map_of_injective e.symm.injective)
        (e.symm c) (by simpa using hc0)
      refine ⟨e x, by simpa using hx0, ?_⟩
      have hcom := comap_algEquiv_algebraicExtension_cross B e
      have : e ((e.symm c * x ^ p - 1) / (e.symm ζ - 1) ^ p) ∈ B.algebraicExtension F :=
        (SetLike.ext_iff.mp hcom _).mpr hx
      simpa [map_div₀, map_sub, map_mul, map_pow, map_one] using this
  · have _ : CharP (ResidueField B) 0 := h0 ▸ ringChar.charP (ResidueField B)
    have _ : CharZero (ResidueField B) := CharP.charP_to_charZero (ResidueField B)
    exact isDefectless_of_charZero_residueField B

/-- Elementary equivalence in `Language.valuedRing` preserves and reflects tameness
(`ValuationSubring.IsTame`). -/
theorem valElemEquiv_isTame_iff {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L} (h : ValElemEquiv A B) :
    A.IsTame ↔ B.IsTame :=
  ⟨valElemEquiv_isTame h, valElemEquiv_isTame h.symm⟩

end FirstOrderTame

end PaperLib.FirstOrder.ValuedField
