/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.DefiniteClassNumber
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.UnitaryCongruenceSubgroups

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Sharp Local and Global Index Bounds for Finite-Adelic Unitary Congruence Subgroups

Establishes sharp local and global polynomial index bounds for $[K(1) : K(N)]$ over imaginary
quadratic CM fields under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
the uniform Lie-algebra step bound $[K(p^k) : K(p^{k+1})] \le p^{n^2}$ (`Y = X J`), prime-power
bounds at every prime $p$, inert residue-field Frobenius identification, and the global bound
$[K(1) : K(N)] \le C_{\mathrm{ram}}(K, J_0) N^{n^2 + 1}$ ($2^{2 n^2} N^{n^2 + 1}$ on
$\mathbb{Q}(i)$, $2^{18} N^{10}$ for $n = 3$). Inert-prime sharpness witnesses and mass/finiteness
corollaries are provided in `UnitaryCongruenceSharpness`.

## References
* G. Shimura, *Arithmetic of Unitary Groups*, Ann. of Math. (2) **79** (1964), 369–409.
* B. H. Gross, *Algebraic modular forms*, Israel J. Math. **113** (1999), 61–93.
* L. C. Grove, *Classical Groups and Geometric Algebra*, GSM **39**, AMS, 2002, Ch. 10–11.
* J.-P. Labesse, *Changement de base CM et séries discrètes*, Astérisque **336** (2011), §1–2.
-/
public noncomputable section
open Complex Function IsDedekindDomain Matrix NumberField Polynomial
open TauCeti TauCeti.GlobalNumberFields
open scoped AdicCompletionExtension BigOperators ComplexConjugate FiniteAdeleExtension
open scoped MatrixGroups NumberField RestrictedProduct
namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
/-! ### 1. Uniform Lie-Algebra Step Bound at Every Prime $p$ -/
section UniformLieStepBound
variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
/-- Stabilization threshold $a_0(p, K, J_0) := v_p(N(\det J_0)) + 1 + \mathbf{1}_{p = 2}$. -/
def lieStepThreshold {n : ℕ} (J₀ : Matrix (Fin n) (Fin n) (𝓞 K)) (p : ℕ) : ℕ :=
  (Ideal.span {J₀.det}).absNorm.factorization p + 1 + if p = 2 then 1 else 0
private lemma mat_map_add {R S : Type*} [Add R] [Add S] {F : Type*} [FunLike F R S]
    [AddHomClass F R S] {n : ℕ} (f : F) (A B : Matrix (Fin n) (Fin n) R) :
    (A + B).map f = A.map f + B.map f := Matrix.ext fun _ _ ↦ map_add f _ _
private lemma mat_map_sub {R S : Type*} [AddGroup R] [AddGroup S] {F : Type*} [FunLike F R S]
    [AddMonoidHomClass F R S] {n : ℕ} (f : F) (A B : Matrix (Fin n) (Fin n) R) :
    (A - B).map f = A.map f - B.map f := Matrix.ext fun _ _ ↦ map_sub f _ _
private lemma mat_map_mul {R S : Type*} [Semiring R] [Semiring S] {F : Type*} [FunLike F R S]
    [RingHomClass F R S] {n : ℕ} (f : F) (A B : Matrix (Fin n) (Fin n) R) :
    (A * B).map f = A.map f * B.map f :=
  Matrix.ext fun _ _ ↦ by simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
private lemma finsupp_sum_apply {α β M : Type*} [AddCommMonoid M] (s : Finset α)
    (f : α → β →₀ M) (b : β) : (∑ a ∈ s, f a) b = ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h _ => simp [Finset.sum_insert h]
private lemma exists_purely_imaginary_int (E : Type*) [Field E] [NumberField E] [IsCMField E] :
    ∃ δ : 𝓞 E, δ ≠ 0 ∧ cmConjInt E δ = -δ := by
  have ⟨x, hx⟩ : ∃ x : E, IsCMField.complexConj E x ≠ x := by
    by_contra h; push Not at h; exact IsCMField.complexConj_ne_one E (AlgEquiv.ext h)
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 E)) x
  have ⟨θ, hθ⟩ : ∃ θ : 𝓞 E, cmConjInt E θ ≠ θ := by
    by_contra h; push Not at h
    have hfix : ∀ y : 𝓞 E, IsCMField.complexConj E (y : E) = (y : E) := fun y ↦
      (cmConjInt_coe E y).symm.trans (congrArg Subtype.val (h y))
    have hmul : IsCMField.complexConj E x * (b.1 : E) = x * (b.1 : E) := by
      calc IsCMField.complexConj E x * (b.1 : E) = IsCMField.complexConj E (x * (b.1 : E)) := by
            rw [map_mul, hfix b.1]
        _ = x * (b.1 : E) := by rw [hab, hfix a]
    exact hx (mul_right_cancel₀ (fun h0 ↦ nonZeroDivisors.ne_zero b.2 (Subtype.ext h0)) hmul)
  exact ⟨θ - cmConjInt E θ, sub_ne_zero.mpr hθ.symm,
    by rw [map_sub, cmConjInt_apply_apply, neg_sub]⟩
private lemma finrank_maximalRealSubfield_eq_one (hdeg : Module.finrank ℚ K = 2) :
    Module.finrank ℚ (maximalRealSubfield K) = 1 := by
  let F := maximalRealSubfield K; have hmul := Module.finrank_mul_finrank ℚ F K; rw [hdeg] at hmul
  have hFK : 1 < Module.finrank F K := by
    by_contra hle; push Not at hle
    have h1 : Module.finrank F K = 1 := by have := Module.finrank_pos (R := F) (M := K); omega
    apply IsCMField.complexConj_ne_one K; refine AlgEquiv.ext fun x ↦ ?_
    have hdep : ¬ LinearIndependent F (![(1 : K), x]) := fun hli ↦ by
      have := hli.fintype_card_le_finrank; rw [Fintype.card_fin, h1] at this; omega
    rw [Fintype.linearIndependent_iff] at hdep; push Not at hdep
    obtain ⟨c, hsum, i₀, hi₀⟩ := hdep
    rw [Fin.sum_univ_two] at hsum; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
    have hc1 : c 1 ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul, add_zero] at hsum
      fin_cases i₀ <;> [exact hi₀ (by simpa [Algebra.smul_def] using hsum); exact hi₀ h0]
    have hc1K : (c 1 : K) ≠ 0 := fun h0 ↦ hc1 (Subtype.ext h0)
    have hsum' : (c 0 : K) + (c 1 : K) * x = 0 := by
      rwa [Algebra.smul_def, Algebra.smul_def, mul_one] at hsum
    have hxF : x = (((-(c 1)⁻¹ * c 0 : F) : K)) := mul_left_cancel₀ hc1K <| by
      simp only [Subfield.coe_mul, Subfield.coe_neg, Subfield.coe_inv]
      rw [eq_neg_of_add_eq_zero_right hsum']; field_simp [hc1K]
    rw [hxF]; exact (IsCMField.complexConj_eq_self_iff K _).mpr (-(c 1)⁻¹ * c 0).2
  have hFpos : 0 < Module.finrank ℚ F := Module.finrank_pos; nlinarith
omit [IsCMField K] in
private lemma coe_algebraMap_adicCompletionIntegers (w : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    ((algebraMap (𝓞 K) (w.adicCompletionIntegers K) x : w.adicCompletionIntegers K) :
      w.adicCompletion K) = algebraMap (𝓞 K) (w.adicCompletion K) x := by
  rw [← ValuationSubring.algebraMap_apply,
    ← w.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers (K := K),
    IsScalarTower.algebraMap_apply (𝓞 K) K (w.adicCompletion K)]
omit [IsCMField K] in
private lemma scaled_inv_integral_at {n : ℕ} (J₀ : Matrix (Fin n) (Fin n) (𝓞 K))
    (hdet : IsUnit (J₀.map (algebraMap (𝓞 K) K)).det) {p : ℕ} (hp : p.Prime)
    {w : HeightOneSpectrum (𝓞 K)} (hw : w ∈ primesDividing K p) :
    ∃ B : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers K),
      B.map (w.adicCompletionIntegers K).subtype =
        (p ^ (Ideal.span {J₀.det}).absNorm.factorization p : w.adicCompletion K) •
          ((J₀.map (algebraMap (𝓞 K) K))⁻¹).map (algebraMap K (w.adicCompletion K)) := by
  let J := J₀.map (algebraMap (𝓞 K) K); let d₁ := (Ideal.span {J₀.det}).absNorm.factorization p
  let Ow := w.adicCompletionIntegers K; let Kw := w.adicCompletion K
  let αi := algebraMap (𝓞 K) Ow; let α := algebraMap (𝓞 K) Kw; let ιK := algebraMap K Kw
  have hdet_map : J.det = algebraMap (𝓞 K) K J₀.det := (RingHom.map_det _ J₀).symm
  have hM_pos : 0 < (Ideal.span {J₀.det}).absNorm := Nat.pos_of_ne_zero fun h0 ↦ hdet.ne_zero
    (by rw [hdet_map, Ideal.span_singleton_eq_bot.mp (Ideal.absNorm_eq_zero_iff.mp h0), map_zero])
  obtain ⟨c_det, hc_det⟩ : ∃ c : 𝓞 K, (Ideal.span {J₀.det}).absNorm = J₀.det * c :=
    Ideal.mem_span_singleton.mp (Ideal.absNorm_mem (Ideal.span {J₀.det}))
  let M' := (Ideal.span {J₀.det}).absNorm / p ^ d₁
  have hM_eq : (Ideal.span {J₀.det}).absNorm = p ^ d₁ * M' :=
    (Nat.mul_div_cancel' (Nat.ordProj_dvd _ p)).symm
  have hp_ndvd_M' : ¬ p ∣ M' := fun ⟨t, ht⟩ ↦ by
    have hpow : p ^ (d₁ + 1) ∣ (Ideal.span {J₀.det}).absNorm :=
      ⟨t, by rw [hM_eq, ht, pow_succ]; ring⟩
    have := (hp.pow_dvd_iff_le_factorization hM_pos.ne').mp hpow; omega
  let uM' := (isUnit_natCast_adicCompletionIntegers_of_coprime K w
    ((mem_primesDividing_iff K hp.pos w).mp hw) (hp.coprime_iff_not_dvd.mpr hp_ndvd_M')).unit
  refine ⟨(((uM'⁻¹ : Owˣ) : Ow) * αi c_det) • J₀.adjugate.map αi, Matrix.ext fun i j ↦ ?_⟩
  have hdet_eq : ιK J.det * α c_det = (p ^ d₁ : Kw) * (M' : Kw) := by
    have h1 := congrArg α hc_det
    rw [map_natCast, hM_eq, Nat.cast_mul, Nat.cast_pow, map_mul] at h1
    rw [hdet_map, ← IsScalarTower.algebraMap_apply (𝓞 K) K Kw]; exact h1.symm
  have hJdet_ne : ιK J.det ≠ 0 := (map_ne_zero ιK).mpr hdet.ne_zero
  have hM'_ne : (M' : Kw) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 ↦ hM_pos.ne' (by rw [hM_eq, h0]; simp)
  have huM'_inv : (((uM'⁻¹ : Owˣ) : Ow) : Kw) = (M' : Kw)⁻¹ := mul_left_cancel₀ hM'_ne <| by
    have h1 := congrArg Ow.subtype (Units.mul_inv uM')
    rw [map_mul, map_one, show (uM' : Ow) = M' from IsUnit.unit_spec _, map_natCast] at h1
    exact h1.trans (mul_inv_cancel₀ hM'_ne).symm
  have hadj : J⁻¹ = J.det⁻¹ • J.adjugate := by rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hcoe_a : ((αi (J₀.adjugate i j) : Ow) : Kw) = ιK (J.adjugate i j) := by
    rw [coe_algebraMap_adicCompletionIntegers, IsScalarTower.algebraMap_apply (𝓞 K) K Kw,
      show J.adjugate = J₀.adjugate.map (algebraMap (𝓞 K) K) from (RingHom.map_adjugate _ J₀).symm,
      Matrix.map_apply]
  change ((((uM'⁻¹ : Owˣ) : Ow) : Kw) * ((αi c_det : Ow) : Kw)) * ((αi (J₀.adjugate i j) : Ow) : Kw)
    = (p ^ d₁ : Kw) * ιK (J⁻¹ i j)
  rw [huM'_inv, coe_algebraMap_adicCompletionIntegers, hcoe_a, hadj, Matrix.smul_apply,
    smul_eq_mul, map_mul, map_inv₀]
  field_simp [hJdet_ne, hM'_ne]; linear_combination (ιK (J.adjugate i j)) * hdet_eq
omit [IsCMField K] in
private def zsmulRange (p : ℕ) {n : ℕ}
    (L : Submodule ℤ (Matrix (Fin n) (Fin n) (𝓞 K))) : AddSubgroup L :=
  (AddMonoidHom.mk' (fun x : L ↦ (p : ℤ) • x) (fun _ _ ↦ smul_add _ _ _)).range
private lemma card_skewLattice_quot_le (hdeg : Module.finrank ℚ K = 2) {n p : ℕ} (hp : p.Prime)
    (L : Submodule ℤ (Matrix (Fin n) (Fin n) (𝓞 K)))
    (hskew : ∀ Y ∈ L, Y + (Y.map (cmConjInt K))ᵀ = 0) :
    Finite (L ⧸ zsmulRange p L) ∧ Nat.card (L ⧸ zsmulRange p L) ≤ p ^ (n ^ 2) := by
  classical
  have _ : Module.Finite ℤ L := inferInstance
  have _ : Module.Free ℤ L := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ L; let ι := Module.Free.ChooseBasisIndex ℤ L
  have _ : Finite ι := Module.Finite.finite_basis b; obtain ⟨_⟩ := nonempty_fintype ι
  have _ : NeZero p := ⟨hp.ne_zero⟩
  let modP : L →+ (ι → ZMod p) :=
    ⟨⟨fun x i ↦ (b.repr x i : ZMod p), by ext; simp⟩, fun _ _ ↦ by ext; simp⟩
  have hker_modP : modP.ker = zsmulRange p L := by
    ext x; rw [AddMonoidHom.mem_ker, zsmulRange, AddMonoidHom.mem_range]
    refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ by ext i; simp [modP, ← hy]⟩
    have hdvd : ∀ i, (p : ℤ) ∣ b.repr x i := fun i ↦
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (congrFun hx i)
    refine ⟨∑ i, (hdvd i).choose • b i, b.repr.injective <| Finsupp.ext fun i ↦ ?_⟩
    rw [AddMonoidHom.mk'_apply, map_zsmul, map_sum, Finsupp.coe_smul, Pi.smul_apply,
      finsupp_sum_apply]
    simp only [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    exact (hdvd i).choose_spec.symm
  have hsurj_modP : Function.Surjective modP := fun v ↦
    ⟨∑ i, ((v i).val : ℤ) • b i, funext fun i ↦ by
      change ((b.repr (∑ x, ((v x).val : ℤ) • b x)) i : ZMod p) = v i
      rw [map_sum, finsupp_sum_apply]
      simp only [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self,
        Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Int.cast_natCast, ZMod.natCast_zmod_val]⟩
  let eQ := (QuotientAddGroup.quotientAddEquivOfEq hker_modP.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective modP hsurj_modP)
  have hcard_eq : Nat.card (L ⧸ zsmulRange p L) = p ^ Fintype.card ι := by
    rw [Nat.card_congr eQ.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
  refine ⟨Finite.of_equiv _ eQ.toEquiv.symm, hcard_eq ▸ Nat.pow_le_pow_right hp.pos ?_⟩
  obtain ⟨δ₀, hδ₀_ne, hδ₀_neg⟩ := exists_purely_imaginary_int K
  let δ : K := (δ₀ : K); have hδ_ne : δ ≠ 0 := fun h0 ↦ hδ₀_ne (Subtype.ext h0)
  have hδ_neg : IsCMField.complexConj K δ = -δ :=
    (cmConjInt_coe K δ₀).symm.trans (congrArg Subtype.val hδ₀_neg)
  let F := maximalRealSubfield K; have hfrF := finrank_maximalRealSubfield_eq_one hdeg
  let Y (t : ι) : Matrix (Fin n) (Fin n) K := (b t).1.map (algebraMap (𝓞 K) K)
  let V := ({u : Fin n × Fin n // u.1 < u.2} → K) × (Fin n → F)
  have hsk_ij : ∀ (t : ι) (i j : Fin n), Y t i j + IsCMField.complexConj K (Y t j i) = 0 :=
    fun t i j ↦ by
      have h0 := congrArg (algebraMap (𝓞 K) K) (congrFun (congrFun (hskew _ (b t).2) i) j)
      simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.map_apply, map_add] at h0
      change Y t i j + ((cmConjInt K ((b t).1 j i) : 𝓞 K) : K) = 0 at h0
      rwa [cmConjInt_coe] at h0
  let emb : ι → V := fun t ↦ (fun u ↦ Y t u.1.1 u.1.2, fun i ↦ ⟨δ⁻¹ * Y t i i,
    (IsCMField.complexConj_eq_self_iff K _).mp <| by
      rw [map_mul, map_inv₀, hδ_neg, eq_neg_of_add_eq_zero_right (hsk_ij t i i), inv_neg,
        neg_mul_neg]⟩)
  have hlin_Q : LinearIndependent ℚ emb := by
    rw [Fintype.linearIndependent_iff]; intro c hsum
    let d : ℕ := ∏ t : ι, (c t).den; have hd_pos : 0 < d := Finset.prod_pos fun t _ ↦ (c t).pos
    let z : ι → ℤ := fun t ↦ (c t).num * (d / (c t).den : ℕ)
    have hz_eq : ∀ t, (z t : ℚ) = (d : ℚ) * c t := fun t ↦ by
      dsimp only [z]; conv_rhs => rw [← Rat.num_div_den (c t)]
      rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ t)) (Nat.cast_ne_zero.mpr (c t).den_nz)]; ring
    have hsum_Z : ∑ t : ι, z t • b t = 0 := by
      apply Subtype.ext; refine Matrix.ext fun i j ↦ IsFractionRing.injective (𝓞 K) K ?_
      have hY : (∑ t : ι, z t • b t).1.map (algebraMap (𝓞 K) K) = ∑ t : ι, (z t : ℚ) • Y t :=
        Matrix.ext fun a b' ↦ by
          simp only [Submodule.coe_sum, SetLike.val_smul, Matrix.map_apply, Matrix.sum_apply,
            Matrix.smul_apply, map_sum, map_zsmul, Y]
          exact Finset.sum_congr rfl fun t _ ↦ by rw [zsmul_eq_mul, Algebra.smul_def, map_intCast]
      change ((∑ t : ι, z t • b t).1.map (algebraMap (𝓞 K) K)) i j = 0; rw [hY]
      have h0_lt : ∀ a b' : Fin n, a < b' → (∑ t : ι, (z t : ℚ) • Y t) a b' = 0 := fun a b' hab ↦ by
        have h1 : ∑ t : ι, c t • (Y t a b') = 0 := by
          have h := congrFun (congrArg Prod.fst hsum) ⟨(a, b'), hab⟩
          rwa [Prod.fst_sum, Finset.sum_apply, Prod.fst_zero, Pi.zero_apply] at h
        have h2 : ∑ t : ι, (z t : ℚ) • (Y t a b') = (d : ℚ) • ∑ t : ι, c t • (Y t a b') := by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by rw [hz_eq, mul_smul]
        rw [Matrix.sum_apply]; simp only [Matrix.smul_apply]; rw [h2, h1, smul_zero]
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact h0_lt i j hij
      · have hcoe_q : ∀ (q : ℚ) (x : F), F.subtype (q • x) = q • (x : K) := fun q x ↦ by
          rw [Algebra.smul_def, Algebra.smul_def, map_mul]; rfl
        have h1 : ∑ t : ι, c t • (δ⁻¹ * Y t i i) = 0 := by
          have h := congrArg F.subtype (congrFun (congrArg Prod.snd hsum) i)
          rw [Prod.snd_sum, Finset.sum_apply, map_sum, Prod.snd_zero, Pi.zero_apply, map_zero] at h
          exact (Finset.sum_congr rfl fun t _ ↦ (hcoe_q (c t) ((emb t).2 i)).symm).trans h
        have h2 : δ⁻¹ * (∑ t : ι, (z t : ℚ) • (Y t i i)) = 0 := by
          rw [Finset.mul_sum, show ∑ t : ι, δ⁻¹ * ((z t : ℚ) • (Y t i i)) =
              (d : ℚ) • ∑ t : ι, c t • (δ⁻¹ * Y t i i) from by
              rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [hz_eq, mul_smul, ← mul_smul_comm, ← mul_smul_comm], h1, smul_zero]
        simpa only [Matrix.sum_apply, Matrix.smul_apply] using
          (mul_eq_zero.mp h2).resolve_left (inv_ne_zero hδ_ne)
      · simp only [Matrix.sum_apply, Matrix.smul_apply]
        have hcalc : (∑ t : ι, (z t : ℚ) • (Y t i j)) =
            -IsCMField.complexConj K (∑ t : ι, (z t : ℚ) • (Y t j i)) := by
          rw [map_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [eq_neg_of_add_eq_zero_left (hsk_ij t i j), Algebra.smul_def, Algebra.smul_def,
            map_mul, show IsCMField.complexConj K (algebraMap ℚ K (z t : ℚ)) =
              algebraMap ℚ K (z t : ℚ) by rw [map_intCast, map_intCast], neg_mul_eq_mul_neg]
        rw [hcalc, show ∑ t : ι, (z t : ℚ) • (Y t j i) = 0 by
          simpa only [Matrix.sum_apply, Matrix.smul_apply] using h0_lt j i hji, map_zero, neg_zero]
    have hz0 := Fintype.linearIndependent_iff.mp b.linearIndependent z hsum_Z
    intro t; have := hz_eq t; rw [hz0 t, Int.cast_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (Nat.cast_ne_zero.mpr hd_pos.ne')
  have hV_fr : Module.finrank ℚ V = n ^ 2 := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, hdeg,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hfrF, mul_one]
    let Slt := Finset.univ.filter fun u : Fin n × Fin n ↦ u.1 < u.2
    let Seq := Finset.univ.filter fun u : Fin n × Fin n ↦ u.1 = u.2
    let Sgt := Finset.univ.filter fun u : Fin n × Fin n ↦ u.2 < u.1
    have hswap : Sgt.card = Slt.card := Finset.card_bij (fun u _ ↦ (u.2, u.1))
      (fun u hu ↦ by simpa [Slt, Sgt] using hu)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun u hu ↦ ⟨(u.2, u.1), by simpa [Slt, Sgt] using hu, rfl⟩)
    have hdiag : Seq.card = n := (Finset.card_bij (fun u _ ↦ u.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb h ↦ Prod.ext h ((Finset.mem_filter.mp ha).2.symm.trans
        (h.trans (Finset.mem_filter.mp hb).2)))
      (fun i _ ↦ ⟨(i, i), by simp [Seq], rfl⟩)).trans (Finset.card_fin n)
    have hpart : (Slt ∪ Seq ∪ Sgt).card = n ^ 2 := by
      rw [show Slt ∪ Seq ∪ Sgt = Finset.univ by
        ext u; simp only [Slt, Seq, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]; rcases lt_trichotomy u.1 u.2 with h | h | h <;> tauto,
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2,
         Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ (ne_of_lt h2) h1.symm⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ (ne_of_lt h1) h2),
      hswap, hdiag] at hpart
    rw [Fintype.card_subtype,
      show Finset.univ.filter (fun u : Fin n × Fin n ↦ u.1 < u.2) = Slt by ext; simp [Slt]]
    exact (by ring : Slt.card * 2 + n = Slt.card + n + Slt.card).trans hpart
  exact hlin_Q.fintype_card_le_finrank.trans_eq hV_fr
/-- **Uniform Lie-Algebra Step Bound (`Y = X J` reduction)**: for any imaginary quadratic field $K$,
any integral CM-Hermitian $J_0 \in M_n(\mathcal{O}_K)$ with $\det J \neq 0$, any prime $p$, and any
$k \ge \mathrm{lieStepThreshold}\,J_0\,p$, we have $[K(p^k) : K(p^{k+1})] \le p^{n^2}$. -/
theorem relIndex_unitaryPrincipalCongruence_step_le (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} (J₀ : Matrix (Fin n) (Fin n) (𝓞 K))
    (hH : IsCMHermitian (J₀.map (algebraMap (𝓞 K) K)))
    (hdet : IsUnit (J₀.map (algebraMap (𝓞 K) K)).det)
    {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : lieStepThreshold J₀ p ≤ k) :
    (unitaryPrincipalCongruence K (J₀.map (algebraMap (𝓞 K) K)) (p ^ (k + 1))).relIndex
        (unitaryPrincipalCongruence K (J₀.map (algebraMap (𝓞 K) K)) (p ^ k)) ≤ p ^ (n ^ 2) := by
  classical
  let J := J₀.map (algebraMap (𝓞 K) K)
  let d₁ := (Ideal.span {J₀.det}).absNorm.factorization p; let a₀ := lieStepThreshold J₀ p
  let α (w : HeightOneSpectrum (𝓞 K)) := algebraMap (𝓞 K) (w.adicCompletion K)
  let αi (w : HeightOneSpectrum (𝓞 K)) := algebraMap (𝓞 K) (w.adicCompletionIntegers K)
  let ιK (w : HeightOneSpectrum (𝓞 K)) := algebraMap K (w.adicCompletion K)
  let sub (w : HeightOneSpectrum (𝓞 K)) := (w.adicCompletionIntegers K).subtype
  have ha₀_pos : 0 < a₀ := by dsimp only [a₀, lieStepThreshold]; omega
  have hJ₀_H : J₀.map (cmConjInt K) = J₀ᵀ := Matrix.ext fun i j ↦
    IsFractionRing.injective (𝓞 K) K <| by
      change ((cmConjInt K (J₀ i j) : 𝓞 K) : K) = (J₀ j i : K)
      rw [cmConjInt_coe]; exact isCMHermitian_iff_apply.mp hH i j
  let L_p : Submodule ℤ (Matrix (Fin n) (Fin n) (𝓞 K)) :=
    { carrier := {Y | Y + (Y.map (cmConjInt K))ᵀ = 0 ∧
        ∀ w ∈ primesDividing K p, ∀ i j, (Y.map (α w) * (J⁻¹).map (ιK w)) i j ∈
          w.adicCompletionIntegers K}
      zero_mem' := ⟨by simp, fun _ _ _ _ ↦ by simp⟩
      add_mem' := fun {A B} hA hB ↦ ⟨by
          rw [mat_map_add (cmConjInt K), Matrix.transpose_add]
          calc A + B + ((A.map (cmConjInt K))ᵀ + (B.map (cmConjInt K))ᵀ)
              = (A + (A.map (cmConjInt K))ᵀ) + (B + (B.map (cmConjInt K))ᵀ) := by abel
            _ = 0 := by rw [hA.1, hB.1, add_zero],
        fun w hw i j ↦ by
          rw [mat_map_add (α w), Matrix.add_mul, Matrix.add_apply]
          exact add_mem (hA.2 w hw i j) (hB.2 w hw i j)⟩
      smul_mem' := fun c {A} hA ↦ ⟨by
          rw [show (c • A).map (cmConjInt K) = c • A.map (cmConjInt K) from
            Matrix.ext fun _ _ ↦ by simp only [Matrix.map_apply, Matrix.smul_apply, map_zsmul],
            Matrix.transpose_smul, ← smul_add, hA.1, smul_zero],
        fun w hw i j ↦ by
          rw [show (c • A).map (α w) = c • A.map (α w) from
              Matrix.ext fun _ _ ↦ by simp only [Matrix.map_apply, Matrix.smul_apply, map_zsmul],
            Matrix.smul_mul, Matrix.smul_apply]
          exact zsmul_mem (hA.2 w hw i j) c⟩ }
  obtain ⟨_, hcard_L⟩ := card_skewLattice_quot_le hdeg hp L_p fun _ h ↦ h.1
  let Kk := unitaryPrincipalCongruence K J (p ^ k)
  let Kk1 := unitaryPrincipalCongruence K J (p ^ (k + 1))
  have hpa₀_pos : 0 < p ^ a₀ := pow_pos hp.pos a₀
  have hprimes_eq : ∀ w, w ∈ primesDividing K (p ^ a₀) ↔ w ∈ primesDividing K p := fun w ↦ by
    rw [mem_primesDividing_iff K hpa₀_pos, mem_primesDividing_iff K hp.pos, Nat.cast_pow]
    exact ⟨fun h ↦ w.isPrime.mem_of_pow_mem a₀ h, fun h ↦ by
      obtain ⟨a', ha'⟩ := Nat.exists_eq_succ_of_ne_zero ha₀_pos.ne'
      rw [ha', pow_succ]; exact Ideal.mul_mem_left _ _ h⟩
  have hJw_sub : ∀ w, (J₀.map (αi w)).map (sub w) = J.map (ιK w) := fun w ↦ Matrix.ext fun i j ↦ by
    dsimp only [J, αi, sub, ιK]; rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply,
      Matrix.map_apply]
    exact (coe_algebraMap_adicCompletionIntegers w (J₀ i j)).trans
      (IsScalarTower.algebraMap_apply (𝓞 K) K (w.adicCompletion K) (J₀ i j))
  have hextract : ∀ g : Kk, ∃ (X : ∀ w : HeightOneSpectrum (𝓞 K),
        Matrix (Fin n) (Fin n) (w.adicCompletionIntegers K)),
      (∀ w i j, (g.1.1.val i j w : w.adicCompletion K) - (1 : Matrix _ _ _) i j =
        (p ^ k : w.adicCompletion K) * (X w i j : w.adicCompletion K)) ∧
      ∃ Y₀ : L_p, ∀ w (_ : w ∈ primesDividing K p) i j,
        ∃ u ∈ Ideal.span {(p : w.adicCompletionIntegers K)},
          (Y₀.1.map (α w) * (J⁻¹).map (ιK w)) i j -
            (if p = 2 then 1 else (2 : w.adicCompletion K)) * (X w i j : w.adicCompletion K) =
          (u : w.adicCompletion K) := fun g ↦ by
    have hg := (mem_unitaryPrincipalCongruence_iff K J (p ^ k) g.1).mp g.2
    let X : ∀ w : HeightOneSpectrum (𝓞 K), Matrix (Fin n) (Fin n) (w.adicCompletionIntegers K) :=
      fun w ↦ Matrix.of fun i j ↦ (hg.2 i j w).choose
    have hX : ∀ w i j, g.1.1.val i j w - (1 : Matrix _ _ _) i j =
        (p ^ k : w.adicCompletion K) * (X w i j : w.adicCompletion K) :=
      fun w i j ↦ by simpa [X] using (hg.2 i j w).choose_spec
    let eCRT := ringOfIntegersQuotientEquivPiLocal K hpa₀_pos
    let Xg : Matrix (Fin n) (Fin n) (𝓞 K) := Matrix.of fun i j ↦
      (Ideal.Quotient.mk_surjective (eCRT.symm fun w ↦ Ideal.Quotient.mk _ (X w.1 i j))).choose
    have hXg_mod : ∀ w (_ : w ∈ primesDividing K p) i j,
        αi w (Xg i j) - X w i j ∈ Ideal.span {((p ^ a₀ : ℕ) : w.adicCompletionIntegers K)} :=
      fun w hw i j ↦ by
        have h1 := congrFun (congrArg eCRT (Ideal.Quotient.mk_surjective
          (eCRT.symm fun u ↦ Ideal.Quotient.mk _ (X u.1 i j))).choose_spec)
            ⟨w, (hprimes_eq w).mpr hw⟩
        rw [RingEquiv.apply_symm_apply, ringOfIntegersQuotientEquivPiLocal_mk] at h1
        exact Ideal.Quotient.eq.mp h1
    let Yg := Xg * J₀; let H := Yg + (Yg.map (cmConjInt K))ᵀ
    have hH_mod : ∀ i j, H i j ∈ Ideal.span {((p ^ a₀ : ℕ) : 𝓞 K)} := fun i j ↦ by
      rw [← Ideal.Quotient.eq_zero_iff_mem]; apply eCRT.injective; rw [map_zero]
      funext ⟨w, hw_pa⟩
      have hw : w ∈ primesDividing K p := (hprimes_eq w).mp hw_pa
      have hwc : conjPrime K w ∈ primesDividing K p := by
        rw [mem_primesDividing_iff K hp.pos] at hw ⊢
        rw [mem_asIdeal_conjPrime_iff, map_natCast]; exact hw
      rw [ringOfIntegersQuotientEquivPiLocal_mk, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
      let q_w := Ideal.Quotient.mk (Ideal.span {((p ^ a₀ : ℕ) : w.adicCompletionIntegers K)})
      rw [← Ideal.Quotient.eq_zero_iff_mem]; change q_w (αi w (H i j)) = 0
      let σ := (cmLocalIntEquiv K w).symm; let Jw := J₀.map (αi w)
      have hgw_eq : ∀ u : HeightOneSpectrum (𝓞 K), (localIntGL K J u ⟨g.1, hg.1⟩).val =
          1 + ((p ^ k : ℕ) : u.adicCompletionIntegers K) • X u := fun u ↦
        Matrix.ext fun a b ↦ Subtype.ext <| by
          have hsub : ∀ z : u.adicCompletionIntegers K, (z : u.adicCompletion K) = sub u z :=
            fun _ ↦ rfl
          have h1 : sub u ((1 : Matrix (Fin n) (Fin n) (u.adicCompletionIntegers K)) a b) =
              (1 : Matrix _ _ _) a b := by
            by_cases h : a = b <;> [ (subst h; simp [sub]); simp [h, sub] ]
          rw [localIntGL_val_apply, eq_add_of_sub_eq (hX u a b), Matrix.add_apply,
            Matrix.smul_apply, smul_eq_mul, hsub ((1 : Matrix _ _ _) a b + _), map_add, map_mul,
            map_natCast, Nat.cast_pow, h1, hsub]; ring
      let pk := ((p ^ k : ℕ) : w.adicCompletionIntegers K)
      let Xw' := ((X (conjPrime K w)).map σ.toRingHom)ᵀ
      have hσ_gwc : ((localIntGL K J (conjPrime K w) ⟨g.1, hg.1⟩).val.map σ.toRingHom)ᵀ =
          1 + pk • Xw' := Matrix.ext fun a b ↦ by
        have := congrFun (congrFun (hgw_eq (conjPrime K w)) b) a
        simp only [Matrix.transpose_apply, Matrix.map_apply, RingEquiv.toRingHom_eq_coe,
          RingHom.coe_coe, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this ⊢
        rw [this, map_add, map_mul, map_natCast]
        by_cases h : a = b <;> [ (subst h; simp [pk, Xw']); simp [h, Ne.symm h, pk, Xw'] ]
      have hcancel : X w * Jw + Jw * Xw' + pk • (X w * Jw * Xw') = 0 := by
        have h1 := localIntGL_unitary_eq K J w Jw (hJw_sub w) ⟨g.1, hg.1⟩
        rw [hgw_eq w] at h1
        change (1 + pk • X w) * Jw *
            ((localIntGL K J (conjPrime K w) ⟨g.1, hg.1⟩).val.map σ.toRingHom)ᵀ = Jw at h1
        rw [hσ_gwc, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_one,
          Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul] at h1
        have h2 : Jw + (pk • (X w * Jw) + pk • (Jw * Xw') + pk • (pk • (X w * Jw * Xw'))) = Jw := by
          simpa only [smul_add, add_assoc, Matrix.mul_assoc] using h1
        have hexp : pk • (X w * Jw + Jw * Xw' + pk • (X w * Jw * Xw')) = 0 := by
          simpa only [smul_add, add_assoc] using add_left_cancel (h2.trans (add_zero Jw).symm)
        exact Matrix.ext fun a b ↦ (mul_eq_zero.mp (congrFun (congrFun hexp a) b)).resolve_left
          (Nat.cast_ne_zero.mpr (pow_ne_zero k hp.ne_zero))
      have hXg_w : (Xg.map (αi w)).map q_w = (X w).map q_w :=
        Matrix.ext fun a b ↦ Ideal.Quotient.eq.mpr (hXg_mod w hw a b)
      have hXg_wc : (((Xg.map (cmConjInt K)).map (αi w))ᵀ).map q_w = Xw'.map q_w :=
        Matrix.ext fun a b ↦ Ideal.Quotient.eq.mpr <| by
          obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (hXg_mod (conjPrime K w) hwc b a)
          refine Ideal.mem_span_singleton.mpr ⟨σ r, ?_⟩
          have h2 := congrArg σ hr
          rw [map_sub, map_mul, map_natCast, cmLocalIntEquiv_symm_algebraMap] at h2
          simpa [Xw', σ, αi, Matrix.map_apply] using h2
      have hpk_mod : q_w pk = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr <|
        Ideal.mem_span_singleton.mpr ⟨((p ^ (k - a₀) : ℕ) : w.adicCompletionIntegers K), by
          dsimp only [pk]; norm_cast; rw [← pow_add, Nat.add_sub_of_le hk]⟩
      have hY1 : (Yg.map (αi w)).map q_w = (X w * Jw).map q_w := by
        rw [mat_map_mul (αi w), mat_map_mul q_w, hXg_w, ← mat_map_mul q_w]
      have hY2 : (((Yg.map (cmConjInt K))ᵀ).map (αi w)).map q_w = (Jw * Xw').map q_w := by
        have htr : (Yg.map (cmConjInt K))ᵀ = J₀ * (Xg.map (cmConjInt K))ᵀ := by
          rw [mat_map_mul (cmConjInt K), Matrix.transpose_mul, hJ₀_H, Matrix.transpose_transpose]
        rw [htr, mat_map_mul (αi w), mat_map_mul q_w,
          show ((Xg.map (cmConjInt K))ᵀ).map (αi w) = ((Xg.map (cmConjInt K)).map (αi w))ᵀ from rfl,
          hXg_wc, ← mat_map_mul q_w]
      have hsum_mod : (H.map (αi w)).map q_w = 0 := by
        rw [mat_map_add (αi w), mat_map_add q_w, hY1, hY2, ← mat_map_add q_w]
        have h0 := congrArg (Matrix.map · q_w) hcancel
        rw [mat_map_add q_w, Matrix.map_zero _ (map_zero _)] at h0
        rwa [show (pk • (X w * Jw * Xw')).map q_w = 0 from
          Matrix.ext fun a b ↦ by simp [Matrix.map_apply, map_mul, hpk_mod], add_zero] at h0
      exact congrFun (congrFun hsum_mod i) j
    let H' : Matrix (Fin n) (Fin n) (𝓞 K) :=
      Matrix.of fun i j ↦ (Ideal.mem_span_singleton.mp (hH_mod i j)).choose
    have hH_eq : H = ((p ^ a₀ : ℕ) : 𝓞 K) • H' :=
      Matrix.ext fun i j ↦ (Ideal.mem_span_singleton.mp (hH_mod i j)).choose_spec
    have hH'_H : (H'.map (cmConjInt K))ᵀ = H' := by
      have hHH : (H.map (cmConjInt K))ᵀ = H := by
        rw [show H = Yg + (Yg.map (cmConjInt K))ᵀ from rfl, mat_map_add (cmConjInt K),
          Matrix.transpose_add, show (Yg.map (cmConjInt K))ᵀ.map (cmConjInt K) = Ygᵀ from
            Matrix.ext fun _ _ ↦ by simp [cmConjInt_apply_apply],
          Matrix.transpose_transpose, add_comm]
      refine Matrix.ext fun i j ↦ mul_left_cancel₀ (Nat.cast_ne_zero.mpr hpa₀_pos.ne') ?_
      have := congrFun (congrFun hHH i) j; rw [hH_eq] at this
      simpa only [Matrix.transpose_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
        map_mul, map_natCast] using this
    let Y₀_mat : Matrix (Fin n) (Fin n) (𝓞 K) :=
      if p = 2 then Yg - ((p ^ (d₁ + 1) : ℕ) : 𝓞 K) • H' else (2 : 𝓞 K) • Yg - H
    have hY₀_skew : Y₀_mat + (Y₀_mat.map (cmConjInt K))ᵀ = 0 := by
      by_cases hp2 : p = 2
      · simp only [Y₀_mat, hp2, ↓reduceIte]
        have ha₀_2 : a₀ = d₁ + 2 := by dsimp only [a₀, lieStepThreshold, d₁]; simp [hp2]
        have hcm : ((((2 ^ (d₁ + 1) : ℕ) : 𝓞 K) • H').map (cmConjInt K))ᵀ =
            ((2 ^ (d₁ + 1) : ℕ) : 𝓞 K) • H' := Matrix.ext fun i j ↦ by
          have := congrArg (((2 ^ (d₁ + 1) : ℕ) : 𝓞 K) * ·) (congrFun (congrFun hH'_H i) j)
          simpa only [Matrix.transpose_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
            map_mul, map_natCast] using this
        have h2H : ((2 ^ (d₁ + 1) : ℕ) : 𝓞 K) • H' + ((2 ^ (d₁ + 1) : ℕ) : 𝓞 K) • H' = H := by
          rw [hH_eq, hp2, ha₀_2]; exact Matrix.ext fun i j ↦ by
            simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast [pow_succ]; ring
        rw [mat_map_sub (cmConjInt K), Matrix.transpose_sub, hcm]
        calc Yg - ((2 ^ (d₁ + 1) : ℕ) : 𝓞 K) • H' +
              ((Yg.map (cmConjInt K))ᵀ - ((2 ^ (d₁ + 1) : ℕ) : 𝓞 K) • H')
            = H - (((2 ^ (d₁ + 1) : ℕ) : 𝓞 K) • H' + ((2 ^ (d₁ + 1) : ℕ) : 𝓞 K) • H') := by
              dsimp only [H]; abel
          _ = 0 := by rw [h2H, sub_self]
      · simp only [Y₀_mat, hp2, ↓reduceIte]
        have h1 : (2 : 𝓞 K) • Yg - H = Yg - (Yg.map (cmConjInt K))ᵀ := Matrix.ext fun i j ↦ by
          dsimp only [H]
          rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            two_mul, add_sub_add_left_eq_sub]
        rw [h1, mat_map_sub (cmConjInt K), Matrix.transpose_sub,
          show ((Yg.map (cmConjInt K))ᵀ.map (cmConjInt K))ᵀ = Yg from
            Matrix.ext fun _ _ ↦ by simp [cmConjInt_apply_apply]]; abel
    have hY₀_loc : ∀ w (_ : w ∈ primesDividing K p),
        (∀ i j, (Y₀_mat.map (α w) * (J⁻¹).map (ιK w)) i j ∈ w.adicCompletionIntegers K) ∧
        (∀ i j, ∃ u ∈ Ideal.span {(p : w.adicCompletionIntegers K)},
          (Y₀_mat.map (α w) * (J⁻¹).map (ιK w)) i j -
            (if p = 2 then 1 else (2 : w.adicCompletion K)) * (X w i j : w.adicCompletion K) =
          (u : w.adicCompletion K)) := fun w hw ↦ by
      obtain ⟨B, hB⟩ := scaled_inv_integral_at J₀ hdet hp hw
      have hYgJ : Yg.map (α w) * (J⁻¹).map (ιK w) = Xg.map (α w) := by
        rw [show Yg.map (α w) = Xg.map (α w) * J.map (ιK w) from by
              rw [mat_map_mul (α w)]; congr 1,
          Matrix.mul_assoc, ← mat_map_mul (ιK w), Matrix.mul_nonsing_inv _ hdet,
          Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
      let H'w := H'.map (αi w)
      have hH'B : (p ^ d₁ : w.adicCompletion K) • (H'.map (α w) * (J⁻¹).map (ιK w)) =
          (H'w * B).map (sub w) := by rw [mat_map_mul (sub w), hB, Matrix.mul_smul]; congr 1
      have hXg_coe : (Xg.map (αi w)).map (sub w) = Xg.map (α w) := Matrix.ext fun i j ↦ by
        rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply]
        exact coe_algebraMap_adicCompletionIntegers w (Xg i j)
      have hpd1_H' : ((((p ^ (d₁ + 1) : ℕ) : 𝓞 K) • H').map (α w) * (J⁻¹).map (ιK w)) =
          ((p : w.adicCompletionIntegers K) • (H'w * B)).map (sub w) := Matrix.ext fun a b ↦ by
        have h1 := congrFun (congrFun hH'B a) b
        simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h1 ⊢
        rw [show (((p ^ (d₁ + 1) : ℕ) : 𝓞 K) • H').map (α w) =
            ((p ^ (d₁ + 1) : ℕ) : w.adicCompletion K) • H'.map (α w) from
            Matrix.ext fun _ _ ↦ by simp [Matrix.map_apply, map_mul, map_natCast],
          Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Nat.cast_pow, pow_succ', mul_assoc, h1,
          map_mul, map_natCast]
      have hY₀_eq : Y₀_mat.map (α w) * (J⁻¹).map (ιK w) =
          ((if p = 2 then (1 : w.adicCompletionIntegers K) else 2) • Xg.map (αi w) -
            (p : w.adicCompletionIntegers K) • (H'w * B)).map (sub w) := by
        by_cases hp2 : p = 2
        · simp only [Y₀_mat, hp2, ↓reduceIte, one_smul]
          rw [mat_map_sub (α w), Matrix.sub_mul, hYgJ, mat_map_sub (sub w), hXg_coe, ← hp2,
            hpd1_H']
        · simp only [Y₀_mat, hp2, ↓reduceIte]
          have ha₀_odd : a₀ = d₁ + 1 := by dsimp only [a₀, lieStepThreshold, d₁]; simp [hp2]
          rw [mat_map_sub (α w), Matrix.sub_mul, mat_map_sub (sub w),
            show ((2 : 𝓞 K) • Yg).map (α w) = (2 : w.adicCompletion K) • Yg.map (α w) from
              Matrix.ext fun _ _ ↦ by simp [Matrix.map_apply, map_mul, map_ofNat],
            Matrix.smul_mul, hYgJ, hH_eq, ha₀_odd, hpd1_H']; congr 1
      refine ⟨fun i j ↦ by rw [hY₀_eq]; exact Subtype.prop _, fun i j ↦ ?_⟩
      rw [hY₀_eq]; obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (hXg_mod w hw i j)
      have hpa₀_p : ((p ^ a₀ : ℕ) : w.adicCompletionIntegers K) =
          (p : w.adicCompletionIntegers K) * ((p ^ (a₀ - 1) : ℕ) : w.adicCompletionIntegers K) := by
        norm_cast; rw [← pow_succ', Nat.sub_add_cancel ha₀_pos]
      let c_int : w.adicCompletionIntegers K := if p = 2 then 1 else 2
      refine ⟨c_int * (αi w (Xg i j) - X w i j) - (p : w.adicCompletionIntegers K) * (H'w * B) i j,
        Ideal.mem_span_singleton.mpr
          ⟨c_int * ((p ^ (a₀ - 1) : ℕ) : w.adicCompletionIntegers K) * r - (H'w * B) i j, ?_⟩, ?_⟩
      · have hsub : c_int * (αi w (Xg i j) - X w i j) =
            (p : w.adicCompletionIntegers K) *
              (c_int * ((p ^ (a₀ - 1) : ℕ) : w.adicCompletionIntegers K) * r) := by
          rw [hr, hpa₀_p]; ring
        linear_combination hsub
      · have hsub : ∀ z : w.adicCompletionIntegers K, (z : w.adicCompletion K) = sub w z :=
          fun _ ↦ rfl
        have hc_coe : sub w c_int = if p = 2 then 1 else (2 : w.adicCompletion K) := by
          by_cases hp2 : p = 2 <;> simp [c_int, hp2, map_ofNat]
        simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hsub,
          map_sub, map_mul, hc_coe]
        by_cases hp2 : p = 2 <;> [ (simp only [hp2, ↓reduceIte, one_mul, map_one]; ring);
          (simp only [hp2, ↓reduceIte, map_ofNat]; ring) ]
    exact ⟨X, hX, ⟨Y₀_mat, hY₀_skew, fun w hw i j ↦ (hY₀_loc w hw).1 i j⟩,
      fun w hw i j ↦ (hY₀_loc w hw).2 i j⟩
  let f : Kk ⧸ Kk1.subgroupOf Kk → L_p ⧸ zsmulRange p L_p :=
    fun q ↦ QuotientAddGroup.mk (hextract (Quotient.out q)).choose_spec.2.choose
  have hf_inj : Function.Injective f := fun q₁ q₂ heq ↦ by
    let g₁ := Quotient.out q₁; let g₂ := Quotient.out q₂
    rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂, QuotientGroup.eq]
    change (g₁⁻¹ * g₂ : Kk).1 ∈ Kk1; rw [mem_unitaryPrincipalCongruence_iff]
    have hg12_K1 := (unitaryPrincipalCongruence_le_levelOne K J (p ^ k)) (g₁⁻¹ * g₂).2
    have hg1_K1 := (unitaryPrincipalCongruence_le_levelOne K J (p ^ k)) g₁.2
    refine ⟨hg12_K1, fun i j w ↦ ?_⟩
    let δ : w.adicCompletionIntegers K := if i = j then 1 else 0
    have hδ : (δ : w.adicCompletion K) = (1 : Matrix _ _ _) i j := by
      by_cases hij : i = j <;> [ (subst hij; simp [δ]); simp [δ, hij] ]
    rw [← hδ]
    apply (exists_natCast_mul_iff_mem_span K w (p ^ (k + 1))
      ⟨(g₁⁻¹ * g₂).1.1.val i j w, ((mem_unitaryLevelOneSubgroup_iff K J _).mp hg12_K1).1 i j w⟩
      δ).mpr
    by_cases hw : w ∈ primesDividing K p
    · let X₁ := (hextract g₁).choose; let X₂ := (hextract g₂).choose
      have hX₁ := (hextract g₁).choose_spec.1; have hX₂ := (hextract g₂).choose_spec.1
      let Y₁ := (hextract g₁).choose_spec.2.choose; let Y₂ := (hextract g₂).choose_spec.2.choose
      have hY₁ := (hextract g₁).choose_spec.2.choose_spec
      have hY₂ := (hextract g₂).choose_spec.2.choose_spec
      obtain ⟨Z, hZ⟩ := AddMonoidHom.mem_range.mp (QuotientAddGroup.eq.mp heq)
      have hX_diff : ∀ a b,
          X₂ w a b - X₁ w a b ∈ Ideal.span {(p : w.adicCompletionIntegers K)} := fun a b ↦ by
        obtain ⟨u₁, hu₁, hu₁_eq⟩ := hY₁ w hw a b; obtain ⟨u₂, hu₂, hu₂_eq⟩ := hY₂ w hw a b
        let c_int : w.adicCompletionIntegers K := if p = 2 then 1 else 2
        have hZJ := Z.2.2 w hw a b
        have hdiff_eq : c_int * (X₂ w a b - X₁ w a b) =
            (p : w.adicCompletionIntegers K) * ⟨_, hZJ⟩ - u₂ + u₁ := Subtype.ext <| by
          have hsub : ∀ z : w.adicCompletionIntegers K, (z : w.adicCompletion K) = sub w z :=
            fun _ ↦ rfl
          have hZY : Y₂.1 - Y₁.1 = (p : ℤ) • Z.1 := by
            have h0 : (-Y₁ + Y₂ : L_p) = (p : ℤ) • Z := hZ.symm
            simpa only [Submodule.coe_add, Submodule.coe_neg, neg_add_eq_sub, Submodule.coe_sub,
              Submodule.coe_smul] using congrArg Subtype.val h0
          have hYdiff : ((Y₂.1 - Y₁.1).map (α w) * (J⁻¹).map (ιK w)) a b =
              (p : w.adicCompletion K) * (Z.1.map (α w) * (J⁻¹).map (ιK w)) a b := by
            rw [hZY, show ((p : ℤ) • Z.1).map (α w) = (p : w.adicCompletion K) • Z.1.map (α w) from
                Matrix.ext fun i' j' ↦ by
                  rw [Matrix.map_apply, Matrix.smul_apply, map_zsmul, zsmul_eq_mul,
                    Int.cast_natCast, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply],
              Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
          rw [mat_map_sub (α w), Matrix.sub_mul, Matrix.sub_apply] at hYdiff
          have hc_coe : sub w c_int = if p = 2 then 1 else (2 : w.adicCompletion K) := by
            by_cases hp2 : p = 2 <;> simp [c_int, hp2, map_ofNat]
          rw [hsub, hsub, map_mul, map_sub, map_add, map_sub, map_mul, map_natCast, hc_coe]
          simp only [← hsub]; linear_combination hYdiff - hu₂_eq + hu₁_eq
        have hmem_c : c_int * (X₂ w a b - X₁ w a b) ∈
            Ideal.span {(p : w.adicCompletionIntegers K)} := by
          rw [hdiff_eq]; exact Ideal.add_mem _ (Ideal.sub_mem _
            (Ideal.mem_span_singleton.mpr ⟨⟨_, hZJ⟩, rfl⟩) hu₂) hu₁
        by_cases hp2 : p = 2
        · simpa [c_int, hp2] using hmem_c
        · obtain ⟨u, hu⟩ := isUnit_natCast_adicCompletionIntegers_of_coprime K w
            ((mem_primesDividing_iff K hp.pos w).mp hw)
            ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)
          have hmem2 : (u : w.adicCompletionIntegers K) * (X₂ w a b - X₁ w a b) ∈
              Ideal.span {(p : w.adicCompletionIntegers K)} := by
            simpa only [c_int, hp2, ↓reduceIte, hu, Nat.cast_ofNat] using hmem_c
          simpa [← mul_assoc] using
            Ideal.mul_mem_left _ ((u⁻¹ : (w.adicCompletionIntegers K)ˣ) :
              w.adicCompletionIntegers K) hmem2
      have hmul_sub : (⟨(g₁⁻¹ * g₂).1.1.val i j w,
          ((mem_unitaryLevelOneSubgroup_iff K J _).mp hg12_K1).1 i j w⟩ :
            w.adicCompletionIntegers K) - δ =
          ∑ l : Fin n, ⟨(g₁.1.1⁻¹).val i l w,
            ((mem_unitaryLevelOneSubgroup_iff K J _).mp hg1_K1).2 i l w⟩ *
            (((p ^ k : ℕ) : w.adicCompletionIntegers K) * (X₂ w l j - X₁ w l j)) := by
        apply Subtype.ext
        have hsub : ∀ z : w.adicCompletionIntegers K, (z : w.adicCompletion K) = sub w z :=
          fun _ ↦ rfl
        have h1 : (g₁⁻¹ * g₂).1.1.val i j w - (1 : Matrix _ _ _) i j =
            ∑ l : Fin n, (g₁.1.1⁻¹).val i l w * (g₂.1.1.val l j w - g₁.1.1.val l j w) := by
          have hg12 : evalFiniteAdele K w (((g₁.1.1⁻¹).val * (g₂.1.1.val - g₁.1.1.val)) i j) =
              (g₁⁻¹ * g₂).1.1.val i j w - (1 : Matrix _ _ _) i j := by
            rw [Matrix.mul_sub, Units.inv_mul, Matrix.sub_apply, map_sub]
            by_cases hij : i = j <;> [ (subst hij; simp [Matrix.one_apply_eq]); simp [hij] ]
          rw [← hg12, Matrix.mul_apply, map_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by
            rw [map_mul, Matrix.sub_apply, map_sub, evalFiniteAdele_apply, evalFiniteAdele_apply,
              evalFiniteAdele_apply]
        rw [hsub (⟨(g₁⁻¹ * g₂).1.1.val i j w, _⟩ - δ), hsub (∑ _, _), map_sub, ← hsub δ, hδ,
          ← hsub ⟨(g₁⁻¹ * g₂).1.1.val i j w, _⟩, h1, map_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hdiff : g₂.1.1.val l j w - g₁.1.1.val l j w =
            (p ^ k : w.adicCompletion K) * ((X₂ w l j : w.adicCompletion K) - X₁ w l j) := by
          linear_combination hX₂ w l j - hX₁ w l j
        rw [map_mul, map_mul, map_sub, map_natCast, Nat.cast_pow, ← hsub, ← hsub, hdiff]; rfl
      rw [hmul_sub]; refine Ideal.sum_mem _ fun l _ ↦ ?_
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (hX_diff l j)
      refine Ideal.mem_span_singleton.mpr ⟨⟨(g₁.1.1⁻¹).val i l w,
        ((mem_unitaryLevelOneSubgroup_iff K J _).mp hg1_K1).2 i l w⟩ * r, ?_⟩
      rw [hr, show ((p ^ (k + 1) : ℕ) : w.adicCompletionIntegers K) =
        ((p ^ k : ℕ) : w.adicCompletionIntegers K) * (p : w.adicCompletionIntegers K) by
          push_cast; rw [pow_succ]]; ring
    · have hu : IsUnit ((p ^ (k + 1) : ℕ) : w.adicCompletionIntegers K) := by
        rw [← map_natCast (αi w)]
        refine (w.isUnit_algebraMap_adicCompletionIntegers_iff (K := K) _).mpr fun hpw ↦ hw ?_
        rw [mem_primesDividing_iff K hp.pos]
        exact w.isPrime.mem_of_pow_mem (k + 1) (by simpa using hpw)
      rw [Ideal.span_singleton_eq_top.mpr hu]; exact Submodule.mem_top
  exact (Nat.card_le_card_of_injective f hf_inj).trans hcard_L
/-- **Uniform Prime-Power Index Bound at EVERY Prime $p$**: for any imaginary quadratic field $K$,
any integral CM-Hermitian $J_0 \in M_n(\mathcal{O}_K)$ with $\det J \neq 0$, any prime $p$, and any
$a \ge 0$, $[K(1) : K(p^a)] \le p^{a_0(p, K, J_0) n^2} \cdot (p^a)^{n^2}$. -/
theorem relIndex_unitaryPrincipalCongruence_primePow_le (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} (J₀ : Matrix (Fin n) (Fin n) (𝓞 K))
    (hH : IsCMHermitian (J₀.map (algebraMap (𝓞 K) K)))
    (hdet : IsUnit (J₀.map (algebraMap (𝓞 K) K)).det)
    {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (unitaryPrincipalCongruence K (J₀.map (algebraMap (𝓞 K) K)) (p ^ a)).relIndex
        (unitaryLevelOneSubgroup K (J₀.map (algebraMap (𝓞 K) K))) ≤
      p ^ (lieStepThreshold J₀ p * n ^ 2) * (p ^ a) ^ (n ^ 2) := by
  let J := J₀.map (algebraMap (𝓞 K) K); let a₀ := lieStepThreshold J₀ p
  by_cases ha : a ≤ a₀
  · calc (unitaryPrincipalCongruence K J (p ^ a)).relIndex (unitaryLevelOneSubgroup K J)
        ≤ (p ^ a) ^ (2 * n ^ 2) :=
          relIndex_unitaryPrincipalCongruence_le_quad K J hdeg (pow_pos hp.pos a)
      _ = p ^ (a * n ^ 2) * (p ^ a) ^ (n ^ 2) := by
          rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ p ^ (a₀ * n ^ 2) * (p ^ a) ^ (n ^ 2) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos (Nat.mul_le_mul_right _ ha))
  · push Not at ha; obtain ⟨m, rfl⟩ : ∃ m, a = a₀ + m := ⟨a - a₀, by omega⟩
    have hstep : ∀ t : ℕ, (unitaryPrincipalCongruence K J (p ^ (a₀ + t))).relIndex
        (unitaryPrincipalCongruence K J (p ^ a₀)) ≤ p ^ (t * n ^ 2) := fun t ↦ by
      induction t with
      | zero => simp [Subgroup.relIndex_self]
      | succ t ih =>
        have h1 := unitaryPrincipalCongruence_anti K J
          (pow_dvd_pow p (show a₀ + t ≤ a₀ + (t + 1) by omega))
        have h2 := unitaryPrincipalCongruence_anti K J (pow_dvd_pow p (show a₀ ≤ a₀ + t by omega))
        rw [← Subgroup.relIndex_mul_relIndex _ _ _ h1 h2, show a₀ + (t + 1) = (a₀ + t) + 1 by omega]
        exact (Nat.mul_le_mul
          (relIndex_unitaryPrincipalCongruence_step_le hdeg J₀ hH hdet hp (by omega)) ih).trans_eq
          (by rw [← pow_add]; congr 1; ring)
    have hle1 := unitaryPrincipalCongruence_anti K J (pow_dvd_pow p (show a₀ ≤ a₀ + m by omega))
    have hle2 := unitaryPrincipalCongruence_le_levelOne K J (p ^ a₀)
    rw [← Subgroup.relIndex_mul_relIndex _ _ _ hle1 hle2]
    exact (Nat.mul_le_mul (hstep m)
      (relIndex_unitaryPrincipalCongruence_le_quad K J hdeg (pow_pos hp.pos a₀))).trans_eq
      (by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring)

end UniformLieStepBound

/-! ### 2. Inert Residue Fields, Global Sharp $d_n = n^2 + 1$ Bound, and $\mathbb{Q}(i)$ -/

section GlobalSharpBoundAndGaussian

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]

omit [IsCMField K] in
private def eqCompEquiv {u w : HeightOneSpectrum (𝓞 K)} (h : u = w) :
    u.adicCompletion K ≃+* w.adicCompletion K := by subst h; exact RingEquiv.refl _
omit [IsCMField K] in
private def eqIntEquiv {u w : HeightOneSpectrum (𝓞 K)} (h : u = w) :
    u.adicCompletionIntegers K ≃+* w.adicCompletionIntegers K := by subst h; exact RingEquiv.refl _
/-- Involutive ring automorphism of $K_w$ induced by CM complex conjugation at a self-conjugate
finite prime $\bar{w} = w$. -/
def inertLocalCompAut {w : HeightOneSpectrum (𝓞 K)} (hwc : conjPrime K w = w) :
    w.adicCompletion K ≃+* w.adicCompletion K :=
  (cmLocalCompEquiv K w).trans (eqCompEquiv hwc)
/-- Evaluation of `cmFiniteAdeleStarRing` at a self-conjugate finite prime $\bar{w} = w$. -/
theorem cmFiniteAdeleStarRing_apply_inert {w : HeightOneSpectrum (𝓞 K)}
    (hwc : conjPrime K w = w) (a : FiniteAdeleRing (𝓞 K) K) :
    ((cmFiniteAdeleStarRing K).star a) w = inertLocalCompAut hwc (a w) := by
  have htr : ∀ (u : HeightOneSpectrum (𝓞 K)) (h : u = w) (b : FiniteAdeleRing (𝓞 K) K),
      eqCompEquiv h (b u) = b w := by rintro u rfl b; rfl
  rw [← htr (conjPrime K w) hwc ((cmFiniteAdeleStarRing K).star a),
    cmFiniteAdeleStarRing_apply_conjPrime]; rfl
private lemma inertLocalCompAut_involutive {w : HeightOneSpectrum (𝓞 K)}
    (hwc : conjPrime K w = w) (x : w.adicCompletion K) :
    inertLocalCompAut hwc (inertLocalCompAut hwc x) = x := by
  classical
  let a : FiniteAdeleRing (𝓞 K) K :=
    RestrictedProduct.mulSingle (fun u : HeightOneSpectrum (𝓞 K) ↦ u.adicCompletionIntegers K) w x
  have haw : a w = x := Pi.mulSingle_eq_same w x
  have h1 := cmFiniteAdeleStarRing_apply_inert hwc a
  have h2 := cmFiniteAdeleStarRing_apply_inert hwc ((cmFiniteAdeleStarRing K).star a)
  rw [(cmFiniteAdeleStarRing K).star_involutive, haw] at h2; rw [haw] at h1; rw [← h1, ← h2]
/-- Involutive ring automorphism of the local integer ring $\mathcal{O}_{K_w}$ at a self-conjugate
finite prime $\bar{w} = w$. -/
def inertLocalIntAut {w : HeightOneSpectrum (𝓞 K)} (hwc : conjPrime K w = w) :
    w.adicCompletionIntegers K ≃+* w.adicCompletionIntegers K :=
  (cmLocalIntEquiv K w).trans (eqIntEquiv hwc)
/-- Coercion compatibility between `inertLocalIntAut` and `inertLocalCompAut`. -/
@[simp]
theorem inertLocalIntAut_coe {w : HeightOneSpectrum (𝓞 K)} (hwc : conjPrime K w = w)
    (y : w.adicCompletionIntegers K) :
    ((inertLocalIntAut hwc y : w.adicCompletionIntegers K) : w.adicCompletion K) =
      inertLocalCompAut hwc y.1 := by
  have h : ∀ (u : HeightOneSpectrum (𝓞 K)) (h : u = w) (z : u.adicCompletionIntegers K),
      ((eqIntEquiv h z : w.adicCompletionIntegers K) : w.adicCompletion K) = eqCompEquiv h z.1 := by
    rintro u rfl z; rfl
  exact (h (conjPrime K w) hwc (cmLocalIntEquiv K w y)).trans (by rw [cmLocalIntEquiv_coe]; rfl)
/-- `inertLocalIntAut` is an involution on $\mathcal{O}_{K_w}$. -/
@[simp]
theorem inertLocalIntAut_involutive {w : HeightOneSpectrum (𝓞 K)}
    (hwc : conjPrime K w = w) (x : w.adicCompletionIntegers K) :
    inertLocalIntAut hwc (inertLocalIntAut hwc x) = x :=
  Subtype.ext (by rw [inertLocalIntAut_coe, inertLocalIntAut_coe, inertLocalCompAut_involutive])
private lemma inertLocalIntAut_algebraMap {w : HeightOneSpectrum (𝓞 K)}
    (hwc : conjPrime K w = w) (x : 𝓞 K) :
    inertLocalIntAut hwc (algebraMap (𝓞 K) (w.adicCompletionIntegers K) x) =
      algebraMap (𝓞 K) (w.adicCompletionIntegers K) (cmConjInt K x) := by
  apply Subtype.ext
  rw [inertLocalIntAut_coe, coe_algebraMap_adicCompletionIntegers,
    coe_algebraMap_adicCompletionIntegers,
    IsScalarTower.algebraMap_apply (𝓞 K) K (w.adicCompletion K),
    IsScalarTower.algebraMap_apply (𝓞 K) K (w.adicCompletion K)]
  dsimp only [inertLocalCompAut]; rw [RingEquiv.trans_apply, cmLocalCompEquiv_algebraMap]
  have htr : ∀ (u : HeightOneSpectrum (𝓞 K)) (h : u = w) (z : K),
      eqCompEquiv h (algebraMap K (u.adicCompletion K) z) =
        algebraMap K (w.adicCompletion K) z := by
    rintro u rfl z; rfl
  simpa only [cmConjInt_coe] using htr (conjPrime K w) hwc (IsCMField.complexConj K x)
private lemma charP_of_prime_eq_zero {R : Type*} [Field R] {p : ℕ} (hp : p.Prime)
    (hp0 : (p : R) = 0) : CharP R p :=
  ⟨fun m ↦ ⟨fun hm ↦ by
    by_contra hnd; obtain ⟨a, b, hab⟩ := (hp.coprime_iff_not_dvd.mpr hnd).isCoprime
    have hc := congrArg (Int.cast (R := R)) hab
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one, hp0, hm,
      mul_zero, add_zero] at hc; exact zero_ne_one hc,
    fun ⟨t, ht⟩ ↦ by rw [ht, Nat.cast_mul, hp0, zero_mul]⟩⟩
private lemma zmod_surj_of_card_eq_prime {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime]
    [CharP k p] (hcard : Fintype.card k = p) (x : k) : ∃ z : ZMod p, (z.val : k) = x := by
  have _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨z, hz⟩ := ((Fintype.bijective_iff_injective_and_card (ZMod.castHom (dvd_refl p) k)).mpr
    ⟨RingHom.injective _, by rw [ZMod.card, hcard]⟩).2 x
  exact ⟨z, by simpa [ZMod.castHom_apply] using hz⟩
private lemma star_eq_pow_of_involutive_card_sq {k : Type*} [Field k] [Fintype k] {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) [CharP k p] (hcard : Fintype.card k = p ^ 2) (σ : k ≃+* k)
    (hσ_inv : ∀ x, σ (σ x) = x) (δbar : k) (hσδ : σ δbar = -δbar) (hδ_ne : δbar ≠ 0) :
    ∀ x : k, σ x = x ^ p := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩; have _ : NeZero p := ⟨hp.ne_zero⟩
  have h2_ne : (2 : k) ≠ 0 := fun h0 ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    ((CharP.cast_eq_zero_iff k p 2).mp (by simpa using h0)))
  let F0 := {x : k // σ x = x}
  let splitEquiv : k ≃ F0 × F0 :=
    ⟨fun x ↦ (⟨(2 : k)⁻¹ * (x + σ x), by
        rw [map_mul, map_inv₀, map_ofNat, map_add, hσ_inv, add_comm]⟩,
      ⟨(2 * δbar)⁻¹ * (x - σ x), by
        rw [map_mul, map_inv₀, map_mul, map_ofNat, hσδ, map_sub, hσ_inv]
        field_simp [h2_ne, hδ_ne]; ring⟩),
     fun p ↦ p.1.1 + p.2.1 * δbar, fun x ↦ by dsimp only; field_simp [h2_ne, hδ_ne]; ring,
     fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ Prod.ext
       (Subtype.ext <| by
         dsimp only; rw [map_add, map_mul, ha, hb, hσδ]; field_simp [h2_ne, hδ_ne]; ring)
       (Subtype.ext <| by
         dsimp only; rw [map_add, map_mul, ha, hb, hσδ]; field_simp [h2_ne, hδ_ne]; ring)⟩
  have hF0_card : Fintype.card F0 = p := by
    have : Fintype.card F0 * Fintype.card F0 = p * p := by
      rw [← Fintype.card_prod, ← Fintype.card_congr splitEquiv, hcard, sq]
    nlinarith
  have hF0_pow : ∀ a : F0, a.1 ^ p = a.1 := fun a ↦ by
    let embZ : ZMod p → F0 := fun z ↦ ⟨ZMod.castHom (dvd_refl p) k z, by
      rw [show ZMod.castHom (dvd_refl p) k z = (z.val : k) by simp [ZMod.castHom_apply],
        map_natCast]⟩
    obtain ⟨z, hz⟩ := ((Fintype.bijective_iff_injective_and_card embZ).mpr
      ⟨fun _ _ h ↦ RingHom.injective _ (Subtype.mk.inj h), by rw [ZMod.card, hF0_card]⟩).2 a
    rw [(congrArg Subtype.val hz).symm, ← map_pow, ZMod.pow_card]
  have hδp : δbar ^ p = -δbar := by
    have hsq_pow : (δbar ^ p) ^ 2 = δbar ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; exact hF0_pow ⟨δbar ^ 2, by rw [map_pow, hσδ]; ring⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_pow with heq | hneg
    · exfalso
      have hall : ∀ x : k, x ^ p = x := fun x ↦ by
        obtain ⟨⟨a, b⟩, rfl⟩ := splitEquiv.symm.surjective x
        change (a.1 + b.1 * δbar) ^ p = a.1 + b.1 * δbar
        rw [add_pow_char, mul_pow, hF0_pow a, hF0_pow b, heq]
      have hle := card_filter_roots_le (k := k) (X ^ p - X)
        (fun h0 ↦ by have hc := congrArg (fun f : k[X] ↦ f.coeff p) h0
                     simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, hp.ne_one.symm] at hc)
        ((Polynomial.natDegree_sub_le _ _).trans
          (max_le (Polynomial.natDegree_X_pow_le p) (Polynomial.natDegree_X_le.trans hp.pos)))
        (p := fun _ : k ↦ True) (fun x _ ↦ by simp [hall x])
      rw [Fintype.card_subtype, Finset.filter_true, Finset.card_univ, hcard] at hle
      nlinarith [hp.two_le]
    · exact hneg
  intro x; obtain ⟨⟨a, b⟩, rfl⟩ := splitEquiv.symm.surjective x
  change σ (a.1 + b.1 * δbar) = (a.1 + b.1 * δbar) ^ p
  rw [map_add, map_mul, a.2, b.2, hσδ, add_pow_char, mul_pow, hF0_pow a, hF0_pow b, hδp]
private lemma card_range_le_two_mul_pow_of_unitary {G k : Type*} [Group G] [Field k] [Fintype k]
    [StarRing k] {q n : ℕ} (hq : 2 ≤ q) (hcard : Fintype.card k = q ^ 2)
    (hstar : ∀ x : k, star x = x ^ q) {Hbar : Matrix (Fin n) (Fin n) k}
    (hH : ∀ i j, star (Hbar j i) = Hbar i j) (hdet : IsUnit Hbar.det) (φ : G →* GL (Fin n) k)
    (hmem : ∀ g, (φ g).val * Hbar * ((φ g).val.map star)ᵀ = Hbar) :
    Nat.card φ.range ≤ 2 * q ^ (n ^ 2) := by
  have hinj : Function.Injective (fun x : φ.range ↦
      (⟨x.1, by obtain ⟨g, hg⟩ := x.2; rw [← hg, UnitarySimilitude.mem_U_iff]; exact hmem g⟩ :
        UnitarySimilitude.U Hbar)) := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  exact (Nat.card_le_card_of_injective _ hinj).trans
    (natCard_unitary_finiteField_le_two_mul_pow hq hcard hstar Hbar (Matrix.ext hH) hdet)
private lemma card_range_le_two_mul_pow_of_quotient {G R : Type*} [Group G] [CommRing R]
    (I : Ideal R) [I.IsMaximal] [Finite (R ⧸ I)] [StarRing (R ⧸ I)] {q n : ℕ} (hq : 2 ≤ q)
    (hcard : Nat.card (R ⧸ I) = q ^ 2) (hstar : ∀ x : R ⧸ I, star x = x ^ q)
    {Hbar : Matrix (Fin n) (Fin n) (R ⧸ I)} (hH : ∀ i j, star (Hbar j i) = Hbar i j)
    (hdet : IsUnit Hbar.det) (φ : G →* GL (Fin n) (R ⧸ I))
    (hmem : ∀ g, (φ g).val * Hbar * ((φ g).val.map star)ᵀ = Hbar) :
    Nat.card φ.range ≤ 2 * q ^ (n ^ 2) := by
  let _ : Field (R ⧸ I) := Ideal.Quotient.field I; obtain ⟨_⟩ := nonempty_fintype (R ⧸ I)
  exact card_range_le_two_mul_pow_of_unitary hq (by rw [← Nat.card_eq_fintype_card, hcard])
    hstar hH hdet φ hmem
/-- Residue-field structure at an unramified odd inert prime $p$ ($\bar{w} = w$,
$p \nmid 2 N(\delta)$) of an imaginary quadratic CM field $K$: $w$ is the unique prime over $p$,
$N(w) = p^2$, $e_w(p) = 1$, and the local CM involution induces Frobenius $x \mapsto x^p$ on
$\mathcal{O}_{K_w} / p\mathcal{O}_{K_w}$. -/
theorem inert_residue_field_data (hdeg : Module.finrank ℚ K = 2)
    {δ : 𝓞 K} (hδ_neg : cmConjInt K δ = -δ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hndvd_δ : ¬ p ∣ (Ideal.span {δ}).absNorm) {w : HeightOneSpectrum (𝓞 K)}
    (hw : w ∈ primesDividing K p) (hwc : conjPrime K w = w) :
    (∀ u, u ∈ primesDividing K p ↔ u = w) ∧
    w.asIdeal.absNorm = p ^ 2 ∧
    multiplicity w.asIdeal (Ideal.span {(p : 𝓞 K)}) = 1 ∧
    (Ideal.span {(p : w.adicCompletionIntegers K)}).IsMaximal ∧
    ∃ (hst : StarRing (localQuotientRing K w p)),
      Nat.card (localQuotientRing K w p) = p ^ 2 ∧
      (∀ x : localQuotientRing K w p, hst.star x = x ^ p) ∧
      ∀ x : w.adicCompletionIntegers K,
        hst.star (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (inertLocalIntAut hwc x) := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩; have hprod := prod_absNorm_primesDividing_prime hdeg hp
  let Ow := w.adicCompletionIntegers K; let R := localQuotientRing K w p
  have h2δ_not : (2 * δ : 𝓞 K) ∉ w.asIdeal := fun hmem ↦ by
    rcases w.isPrime.mem_or_mem hmem with h2w | hδw
    · exact not_mem_asIdeal_of_coprime K w ((mem_primesDividing_iff K hp.pos w).mp hw)
        ((Nat.coprime_primes hp Nat.prime_two).mpr hp2) h2w
    · exact hndvd_δ ((prime_dvd_absNorm_and_mult_pos hdeg hp hw).1.trans
        (Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_singleton_le_iff_mem w.asIdeal |>.mpr hδw)))
  have hwnorm_ne_p : w.asIdeal.absNorm ≠ p := fun hnp ↦ by
    have hcard_w : Nat.card (𝓞 K ⧸ w.asIdeal) = p := by rw [← Ideal.absNorm_eq_natCard, hnp]
    have _ : Finite (𝓞 K ⧸ w.asIdeal) :=
      Nat.finite_of_card_ne_zero (by rw [hcard_w]; exact hp.ne_zero)
    obtain ⟨instFw⟩ := nonempty_fintype (𝓞 K ⧸ w.asIdeal)
    have hcp := @charP_of_prime_eq_zero (𝓞 K ⧸ w.asIdeal) (Ideal.Quotient.field w.asIdeal) p hp
      (by rw [← map_natCast (Ideal.Quotient.mk w.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
          exact (mem_primesDividing_iff K hp.pos w).mp hw)
    obtain ⟨z, hz⟩ := @zmod_surj_of_card_eq_prime (𝓞 K ⧸ w.asIdeal)
      (Ideal.Quotient.field w.asIdeal) instFw p ⟨hp⟩ hcp
      (by rw [← Nat.card_eq_fintype_card, hcard_w]) (Ideal.Quotient.mk w.asIdeal δ)
    have hδ_nat : (δ - (z.val : 𝓞 K)) ∈ w.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_natCast, hz, sub_self]
    have hconj_mem : cmConjInt K (δ - (z.val : 𝓞 K)) ∈ w.asIdeal := by
      rw [← hwc, mem_asIdeal_conjPrime_iff]
      rwa [show IsCMField.ringOfIntegersComplexConj K (cmConjInt K (δ - (z.val : 𝓞 K))) =
        δ - (z.val : 𝓞 K) from NumberField.RingOfIntegers.ext <| by
          rw [IsCMField.coe_ringOfIntegersComplexConj, cmConjInt_coe,
            IsCMField.complexConj_apply_apply]]
    rw [map_sub, hδ_neg, map_natCast] at hconj_mem
    exact h2δ_not (by convert Ideal.sub_mem w.asIdeal hδ_nat hconj_mem using 1; ring)
  have hwnorm : w.asIdeal.absNorm = p ^ 2 := by
    have h1 : w.asIdeal.absNorm ∣ p ^ 2 := by
      have := Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_singleton_le_iff_mem w.asIdeal |>.mpr
        ((mem_primesDividing_iff K hp.pos w).mp hw))
      rwa [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, hdeg] at this
    obtain ⟨r, hr_le, hr_eq⟩ := (Nat.dvd_prime_pow hp).mp h1
    have hgt := NumberField.HeightOneSpectrum.one_lt_absNorm w
    have hr0 : r ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hr_eq; omega
    have hr1 : r ≠ 1 := fun h1 ↦ hwnorm_ne_p (by rw [hr_eq, h1, pow_one])
    rw [hr_eq, show r = 2 by omega]
  have hmult1 : multiplicity w.asIdeal (Ideal.span {(p : 𝓞 K)}) = 1 := by
    have hle1 : (p ^ 2) ^ multiplicity w.asIdeal (Ideal.span {(p : 𝓞 K)}) ≤ p ^ 2 := by
      have hd := Finset.dvd_prod_of_mem (fun u : HeightOneSpectrum (𝓞 K) ↦
        u.asIdeal.absNorm ^ multiplicity u.asIdeal (Ideal.span {(p : 𝓞 K)})) hw
      rw [hprod, hwnorm] at hd; exact Nat.le_of_dvd (pow_pos hp.pos 2) hd
    have hge1 := (prime_dvd_absNorm_and_mult_pos hdeg hp hw).2
    by_contra hne
    have hbig : (p ^ 2) ^ 2 ≤ (p ^ 2) ^ multiplicity w.asIdeal (Ideal.span {(p : 𝓞 K)}) :=
      Nat.pow_le_pow_right (pow_pos hp.pos 2) (by omega)
    have : 4 ≤ p ^ 2 := by nlinarith [hp.two_le]
    nlinarith
  have hunique : ∀ u, u ∈ primesDividing K p ↔ u = w := fun u ↦
    ⟨fun hu ↦ by
      by_contra hne
      have hd := Finset.prod_dvd_prod_of_subset ({u, w} : Finset _) (primesDividing K p)
        (fun x ↦ x.asIdeal.absNorm ^ multiplicity x.asIdeal (Ideal.span {(p : 𝓞 K)}))
        (fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hu
          · exact Finset.mem_singleton.mp hx' ▸ hw)
      rw [Finset.prod_pair hne, hprod, hwnorm, hmult1, pow_one] at hd
      have hle := Nat.le_of_dvd (pow_pos hp.pos 2) hd
      have hpu := prime_dvd_absNorm_and_mult_pos hdeg hp hu
      have hge : 2 ≤ u.asIdeal.absNorm ^ multiplicity u.asIdeal (Ideal.span {(p : 𝓞 K)}) :=
        hp.two_le.trans ((Nat.le_of_dvd (Nat.zero_lt_of_lt
          (NumberField.HeightOneSpectrum.one_lt_absNorm u)) hpu.1).trans
          (Nat.le_self_pow (by have := hpu.2; omega) _))
      nlinarith [hp.two_le], fun h ↦ h ▸ hw⟩
  have hspan_max : Ideal.span {(p : Ow)} = IsLocalRing.maximalIdeal Ow := by
    rw [span_natCast_adicCompletionIntegers_eq_pow K w hp.pos, hmult1, pow_one]
  have hmax : (Ideal.span {(p : Ow)}).IsMaximal := hspan_max ▸ IsLocalRing.maximalIdeal.isMaximal _
  have hcard_loc : Nat.card R = p ^ 2 := by
    let e := (quotientPowEquivAdicCompletionIntegers K w 1).trans
      (Ideal.quotientEquivAlgOfEq ℤ (by rw [pow_one, ← hspan_max])).toRingEquiv
    rw [← Nat.card_congr e.toEquiv, pow_one, ← Ideal.absNorm_eq_natCard, hwnorm]
  have _ : Finite R := Nat.finite_of_card_ne_zero (by rw [hcard_loc]; exact (pow_pos hp.pos 2).ne')
  obtain ⟨instF⟩ := nonempty_fintype R
  let σ_int := inertLocalIntAut hwc
  have hmap_span : Ideal.map σ_int.toRingHom (Ideal.span {(p : Ow)}) = Ideal.span {(p : Ow)} := by
    rw [Ideal.map_span, Set.image_singleton, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      map_natCast]
  let σ : R ≃+* R := Ideal.quotientEquiv _ _ σ_int hmap_span.symm
  have hσ_mk : ∀ x, σ (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (σ_int x) := fun _ ↦ rfl
  have hσ_inv : ∀ x, σ (σ x) = x := fun x ↦ by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hσ_mk, hσ_mk, inertLocalIntAut_involutive]
  let hst : StarRing R :=
    { star := σ, star_involutive := hσ_inv, star_mul := fun _ _ ↦ by rw [map_mul, mul_comm],
      star_add := map_add σ }
  let δbar : R := Ideal.Quotient.mk _ (algebraMap (𝓞 K) Ow δ)
  have hσδ : σ δbar = -δbar := by
    change Ideal.Quotient.mk _ (σ_int (algebraMap (𝓞 K) Ow δ)) = _
    rw [inertLocalIntAut_algebraMap, hδ_neg, map_neg, map_neg]
  have hδ_ne : δbar ≠ 0 := fun h0 ↦ by
    have hmem : algebraMap (𝓞 K) Ow (2 * δ) ∈ IsLocalRing.maximalIdeal Ow := by
      rw [← hspan_max, ← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_ofNat]
      change Ideal.Quotient.mk (Ideal.span {(p : Ow)}) (2 * algebraMap (𝓞 K) Ow δ) = 0
      rw [map_mul]; change (Ideal.Quotient.mk (Ideal.span {(p : Ow)}) 2) * δbar = 0
      rw [h0, mul_zero]
    have h1 := (w.mem_maximalIdeal_pow_iff (K := K) (n := 1)).mp (by rwa [pow_one])
    rw [coe_algebraMap_adicCompletionIntegers] at h1
    exact h2δ_not (by simpa only [pow_one] using
      (w.mem_asIdeal_pow_iff_valued_algebraMap_le (K := K) (n := 1)).mpr h1)
  have hcp := @charP_of_prime_eq_zero R (Ideal.Quotient.field _) p hp <| by
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  exact ⟨hunique, hwnorm, hmult1, hmax, hst, hcard_loc,
    @star_eq_pow_of_involutive_card_sq R (Ideal.Quotient.field _) instF p hp hp2 hcp
      (by rw [← Nat.card_eq_fintype_card, hcard_loc]) σ hσ_inv δbar hσδ hδ_ne, hσ_mk⟩
private lemma relIndex_unitaryPrincipalCongruence_inert_prime_le
    (hdeg : Module.finrank ℚ K = 2) {n : ℕ} (J₀ : Matrix (Fin n) (Fin n) (𝓞 K))
    (hH : IsCMHermitian (J₀.map (algebraMap (𝓞 K) K)))
    {δ : 𝓞 K} (hδ_neg : cmConjInt K δ = -δ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hndvd_δ : ¬ p ∣ (Ideal.span {δ}).absNorm)
    (hndvd_det : ¬ p ∣ (Ideal.span {J₀.det}).absNorm)
    {w : HeightOneSpectrum (𝓞 K)} (hw : w ∈ primesDividing K p) (hwc : conjPrime K w = w) :
    (unitaryPrincipalCongruence K (J₀.map (algebraMap (𝓞 K) K)) p).relIndex
        (unitaryLevelOneSubgroup K (J₀.map (algebraMap (𝓞 K) K))) ≤ 2 * p ^ (n ^ 2) := by
  let J := J₀.map (algebraMap (𝓞 K) K); let Ow := w.adicCompletionIntegers K
  let αi := algebraMap (𝓞 K) Ow; let Jw := J₀.map αi
  have hJw_det : IsUnit Jw.det := by
    rw [show Jw.det = αi J₀.det from (RingHom.map_det αi J₀).symm]
    exact (w.isUnit_algebraMap_adicCompletionIntegers_iff (K := K) J₀.det).mpr fun hmem ↦
      hndvd_det ((prime_dvd_absNorm_and_mult_pos hdeg hp hw).1.trans
        (Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_singleton_le_iff_mem w.asIdeal |>.mpr hmem)))
  have hJw_sub : Jw.map Ow.subtype = J.map (algebraMap K (w.adicCompletion K)) :=
    Matrix.ext fun i j ↦ by
      dsimp only [J, Jw, Ow, αi]
      rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply]
      exact (coe_algebraMap_adicCompletionIntegers w (J₀ i j)).trans
        (IsScalarTower.algebraMap_apply (𝓞 K) K (w.adicCompletion K) (J₀ i j))
  obtain ⟨huniq, _, _, hmax, hst, hcard_loc, hσ_pow, hσ_mk⟩ :=
    inert_residue_field_data hdeg hδ_neg hp hp2 hndvd_δ hw hwc
  have _ : Finite (localQuotientRing K w p) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_loc]; exact (pow_pos hp.pos 2).ne')
  let q_w := Ideal.Quotient.mk (Ideal.span {(p : Ow)}); let Hbar := Jw.map q_w
  have hHbar_H : ∀ i j, hst.star (Hbar j i) = Hbar i j := fun i j ↦ by
    change hst.star (q_w (αi (J₀ j i))) = q_w (αi (J₀ i j))
    rw [hσ_mk, inertLocalIntAut_algebraMap]; congr 1
    exact congrArg αi (IsFractionRing.injective (𝓞 K) K <| by
      change ((cmConjInt K (J₀ j i) : 𝓞 K) : K) = (J₀ i j : K)
      rw [cmConjInt_coe]; exact isCMHermitian_iff_apply.mp hH j i)
  have hHbar_det : IsUnit Hbar.det := by
    rw [show Hbar.det = q_w Jw.det from (RingHom.map_det q_w Jw).symm]; exact hJw_det.map q_w
  have hmem_U : ∀ g : unitaryLevelOneSubgroup K J,
      (localReductionAt K J p w g).val * Hbar *
        ((localReductionAt K J p w g).val.map hst.star)ᵀ = Hbar := fun g ↦ by
    rw [localReductionAt_val]; let gw := localIntGL K J w g
    have hunit_w : gw.val * Jw * (gw.val.map (inertLocalIntAut hwc).toRingHom)ᵀ = Jw :=
      Matrix.ext fun i j ↦ Subtype.ext <| by
        have h1 := congrArg Subtype.val
          (congrFun (congrFun (localIntGL_unitary_eq K J w Jw hJw_sub g) i) j)
        rw [← h1]
        have hsub : ∀ z : Ow, (z : w.adicCompletion K) = Ow.subtype z := fun _ ↦ rfl
        rw [hsub, hsub, Matrix.mul_apply, map_sum, Matrix.mul_apply, map_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [map_mul, map_mul]; congr 1
        rw [← hsub, ← hsub]
        change ((inertLocalIntAut hwc (gw.val j l) : Ow) : w.adicCompletion K) =
          ((cmLocalIntEquiv K w).symm ((localIntGL K J (conjPrime K w) g).val j l) :
            w.adicCompletion K)
        rw [inertLocalIntAut_coe, localIntGL_val_apply,
          ← cmFiniteAdeleStarRing_apply_inert hwc (g.1.1.val j l),
          cmFiniteAdeleStarRing_apply K (g.1.1.val j l) w]
        have hcoe_symm : ∀ y : (conjPrime K w).adicCompletionIntegers K,
            ((cmLocalIntEquiv K w).symm y : w.adicCompletion K) = (cmLocalCompEquiv K w).symm y.1 :=
          fun y ↦ (cmLocalCompEquiv K w).injective <| by
            rw [RingEquiv.apply_symm_apply, ← cmLocalIntEquiv_coe]
            exact congrArg Subtype.val ((cmLocalIntEquiv K w).apply_symm_apply y)
        rw [hcoe_symm, localIntGL_val_apply]
    change gw.val.map q_w * Jw.map q_w * ((gw.val.map q_w).map hst.star)ᵀ = Jw.map q_w
    rw [show ((gw.val.map q_w).map hst.star)ᵀ =
      ((gw.val.map (inertLocalIntAut hwc).toRingHom)ᵀ).map q_w from
        Matrix.ext fun i j ↦ hσ_mk (gw.val j i), ← mat_map_mul q_w, ← mat_map_mul q_w, hunit_w]
  have hrel : (unitaryPrincipalCongruence K J p).relIndex (unitaryLevelOneSubgroup K J) =
      Nat.card (localReductionAt K J p w).range := by
    rw [Subgroup.relIndex, ← ker_localReductionAt_eq_of_unique_prime K J hp.pos hw
      (fun u hu ↦ (huniq u).mp hu)]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange _).toEquiv
  exact hrel ▸ @card_range_le_two_mul_pow_of_quotient _ Ow _ _ (Ideal.span {(p : Ow)}) hmax _ hst
    p n hp.two_le hcard_loc hσ_pow Hbar hHbar_H hHbar_det (localReductionAt K J p w) hmem_U
private lemma relIndex_unitaryPrincipalCongruence_good_primePow_le
    (hdeg : Module.finrank ℚ K = 2) {n : ℕ} (J₀ : Matrix (Fin n) (Fin n) (𝓞 K))
    (hH : IsCMHermitian (J₀.map (algebraMap (𝓞 K) K)))
    (hdet : IsUnit (J₀.map (algebraMap (𝓞 K) K)).det)
    {δ : 𝓞 K} (hδ_neg : cmConjInt K δ = -δ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hndvd_δ : ¬ p ∣ (Ideal.span {δ}).absNorm)
    (hndvd_det : ¬ p ∣ (Ideal.span {J₀.det}).absNorm) (a : ℕ) :
    (unitaryPrincipalCongruence K (J₀.map (algebraMap (𝓞 K) K)) (p ^ a)).relIndex
        (unitaryLevelOneSubgroup K (J₀.map (algebraMap (𝓞 K) K))) ≤ 2 * (p ^ a) ^ (n ^ 2) := by
  let J := J₀.map (algebraMap (𝓞 K) K)
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [Subgroup.relIndex_self]
  obtain ⟨w, hw⟩ : (primesDividing K p).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hprod := prod_absNorm_primesDividing_prime hdeg hp
    rw [hempty, Finset.prod_empty] at hprod; nlinarith [hp.two_le]
  by_cases hsplit : w ≠ conjPrime K w
  · let Jw := J₀.map (algebraMap (𝓞 K) (w.adicCompletionIntegers K))
    have hdet_w : IsUnit Jw.det := by
      rw [show Jw.det = algebraMap (𝓞 K) (w.adicCompletionIntegers K) J₀.det from
        (RingHom.map_det (algebraMap (𝓞 K) (w.adicCompletionIntegers K)) J₀).symm]
      exact (w.isUnit_algebraMap_adicCompletionIntegers_iff (K := K) J₀.det).mpr fun hmem ↦
        hndvd_det ((prime_dvd_absNorm_and_mult_pos hdeg hp hw).1.trans
          (Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_singleton_le_iff_mem w.asIdeal |>.mpr hmem)))
    have hJw_sub : (Matrix.nonsingInvUnit Jw hdet_w).val.map (w.adicCompletionIntegers K).subtype =
        J.map (algebraMap K (w.adicCompletion K)) := Matrix.ext fun i j ↦ by
      change ((algebraMap (𝓞 K) (w.adicCompletionIntegers K) (J₀ i j) :
        w.adicCompletionIntegers K) : w.adicCompletion K) =
        algebraMap K (w.adicCompletion K) (algebraMap (𝓞 K) K (J₀ i j))
      exact (coe_algebraMap_adicCompletionIntegers w (J₀ i j)).trans
        (IsScalarTower.algebraMap_apply (𝓞 K) K (w.adicCompletion K) (J₀ i j))
    have hsp := (relIndex_unitaryPrincipalCongruence_split_primePow_le hdeg J hp hw hsplit
      ⟨Matrix.nonsingInvUnit Jw hdet_w, hJw_sub⟩ a).1
    rw [← pow_mul]; linarith
  · push Not at hsplit
    have hp_bound := relIndex_unitaryPrincipalCongruence_inert_prime_le hdeg J₀ hH hδ_neg hp hp2
      hndvd_δ hndvd_det hw hsplit.symm
    have ha₀_eq : lieStepThreshold J₀ p = 1 := by
      dsimp only [lieStepThreshold]
      rw [Nat.factorization_eq_zero_of_not_dvd hndvd_det]; simp [hp2]
    obtain ⟨m, rfl⟩ : ∃ m, a = 1 + m := ⟨a - 1, by omega⟩
    clear ha0
    have hsteps : (unitaryPrincipalCongruence K J (p ^ (1 + m))).relIndex
        (unitaryPrincipalCongruence K J (p ^ 1)) ≤ p ^ (m * n ^ 2) := by
      induction m with
      | zero => simp [Subgroup.relIndex_self]
      | succ m ih =>
        have h1 := unitaryPrincipalCongruence_anti K J
          (pow_dvd_pow p (show 1 + m ≤ 1 + (m + 1) by omega))
        have h2 := unitaryPrincipalCongruence_anti K J (pow_dvd_pow p (show 1 ≤ 1 + m by omega))
        rw [← Subgroup.relIndex_mul_relIndex _ _ _ h1 h2, show 1 + (m + 1) = (1 + m) + 1 by omega]
        exact (Nat.mul_le_mul
          (relIndex_unitaryPrincipalCongruence_step_le hdeg J₀ hH hdet hp (by omega)) ih).trans_eq
          (by rw [← pow_add]; congr 1; ring)
    have hle1 := unitaryPrincipalCongruence_anti K J (pow_dvd_pow p (show 1 ≤ 1 + m by omega))
    rw [← Subgroup.relIndex_mul_relIndex _ _ _ hle1 (unitaryPrincipalCongruence_le_levelOne K J _)]
    exact (Nat.mul_le_mul hsteps (by simpa using hp_bound)).trans_eq
      (by rw [← pow_mul, mul_left_comm, ← pow_add]; congr 2; ring)
private lemma relIndex_unitaryPrincipalCongruence_le_sharp_of_imag
    (hdeg : Module.finrank ℚ K = 2) {n : ℕ} (J₀ : Matrix (Fin n) (Fin n) (𝓞 K))
    (hH : IsCMHermitian (J₀.map (algebraMap (𝓞 K) K)))
    (hdet : IsUnit (J₀.map (algebraMap (𝓞 K) K)).det)
    {δ : 𝓞 K} (hδ_ne : δ ≠ 0) (hδ_neg : cmConjInt K δ = -δ) {N : ℕ} (hN : 0 < N) :
    (unitaryPrincipalCongruence K (J₀.map (algebraMap (𝓞 K) K)) N).relIndex
        (unitaryLevelOneSubgroup K (J₀.map (algebraMap (𝓞 K) K))) ≤
      (∏ p ∈ insert 2 ((Ideal.span {δ}).absNorm.primeFactors ∪
          (Ideal.span {J₀.det}).absNorm.primeFactors), p ^ (lieStepThreshold J₀ p * n ^ 2)) *
        N ^ (n ^ 2 + 1) := by
  classical
  let J := J₀.map (algebraMap (𝓞 K) K)
  let B := insert 2 ((Ideal.span {δ}).absNorm.primeFactors ∪
    (Ideal.span {J₀.det}).absNorm.primeFactors)
  let f : ℕ → ℕ := fun p ↦ p ^ (lieStepThreshold J₀ p * n ^ 2)
  have hprod_N : ∏ p ∈ N.primeFactors, p ^ N.factorization p = N := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hN.ne'
  have hδ_norm_ne : (Ideal.span {δ}).absNorm ≠ 0 := fun hz ↦
    hδ_ne (Ideal.span_singleton_eq_bot.mp (Ideal.absNorm_eq_zero_iff.mp hz))
  have hdet_norm_ne : (Ideal.span {J₀.det}).absNorm ≠ 0 := fun hz ↦
    hdet.ne_zero (by
      rw [show (J₀.map (algebraMap (𝓞 K) K)).det = algebraMap (𝓞 K) K J₀.det from
        (RingHom.map_det (algebraMap (𝓞 K) K) J₀).symm,
        Ideal.span_singleton_eq_bot.mp (Ideal.absNorm_eq_zero_iff.mp hz), map_zero])
  calc (unitaryPrincipalCongruence K J N).relIndex (unitaryLevelOneSubgroup K J)
      ≤ ∏ p ∈ N.primeFactors, (unitaryPrincipalCongruence K J (p ^ N.factorization p)).relIndex
          (unitaryLevelOneSubgroup K J) :=
        relIndex_unitaryPrincipalCongruence_le_prod_primePowers K J hN
    _ ≤ ∏ p ∈ N.primeFactors, (if p ∈ B then f p else 1) * (p ^ N.factorization p) ^ (n ^ 2 + 1) :=
        Finset.prod_le_prod fun p hp ↦ by
          have hpp := Nat.prime_of_mem_primeFactors hp
          have ha_pos : 1 ≤ N.factorization p := Nat.Prime.factorization_pos_of_dvd hpp hN.ne'
            (Nat.dvd_of_mem_primeFactors hp)
          by_cases hpB : p ∈ B
          · simp only [hpB, ↓reduceIte]
            exact (relIndex_unitaryPrincipalCongruence_primePow_le hdeg J₀ hH hdet hpp _).trans
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (pow_pos hpp.pos _) (Nat.le_succ _)))
          · simp only [hpB, ↓reduceIte, one_mul]
            have hp2 : p ≠ 2 := fun h ↦ hpB (h ▸ Finset.mem_insert_self 2 _)
            have hndvd_δ : ¬ p ∣ (Ideal.span {δ}).absNorm := fun h ↦
              hpB (Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Nat.mem_primeFactors.mpr ⟨hpp, h, hδ_norm_ne⟩)))
            have hndvd_det : ¬ p ∣ (Ideal.span {J₀.det}).absNorm := fun h ↦
              hpB (Finset.mem_insert_of_mem (Finset.mem_union_right _
                (Nat.mem_primeFactors.mpr ⟨hpp, h, hdet_norm_ne⟩)))
            have hgood := relIndex_unitaryPrincipalCongruence_good_primePow_le hdeg J₀ hH hdet
              hδ_neg hpp hp2 hndvd_δ hndvd_det (N.factorization p)
            have h2le : 2 ≤ p ^ N.factorization p :=
              hpp.two_le.trans (Nat.le_self_pow (by omega) p)
            exact (hgood.trans (Nat.mul_le_mul_right _ h2le)).trans_eq
              (pow_succ' (p ^ N.factorization p) (n ^ 2)).symm
    _ = (∏ p ∈ N.primeFactors, if p ∈ B then f p else 1) *
          (∏ p ∈ N.primeFactors, p ^ N.factorization p) ^ (n ^ 2 + 1) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow]
    _ ≤ (∏ p ∈ B, f p) * N ^ (n ^ 2 + 1) := by
        rw [hprod_N]; refine Nat.mul_le_mul_right _ ?_; rw [← Finset.prod_filter]
        exact Finset.prod_le_prod_of_subset_of_one_le (fun p hp ↦ (Finset.mem_filter.mp hp).2)
          fun p hpB _ ↦ Nat.one_le_pow _ _ (by
            rcases Finset.mem_insert.mp hpB with rfl | hmem
            · omega
            · rcases Finset.mem_union.mp hmem with h | h <;>
                exact (Nat.prime_of_mem_primeFactors h).pos)
/-- Explicit nonzero ramification modulus of an imaginary quadratic CM field $K$. -/
def cmRamificationModulus (E : Type*) [Field E] [NumberField E] [IsCMField E] : ℕ :=
  (Ideal.span {(exists_purely_imaginary_int E).choose}).absNorm
/-- Explicit ramification/discriminant constant $C_{\mathrm{ram}}(K, J_0)$ in the global degree
$d_n = n^2 + 1$ congruence index bound. -/
def unitaryCongruenceRamConst {n : ℕ} (J₀ : Matrix (Fin n) (Fin n) (𝓞 K)) : ℕ :=
  ∏ p ∈ insert 2 ((cmRamificationModulus K).primeFactors ∪
      (Ideal.span {J₀.det}).absNorm.primeFactors),
    p ^ (lieStepThreshold J₀ p * n ^ 2)
/-- **Unconditional Global Sharp Index Bound ($d_n = n^2 + 1$)**: over any imaginary quadratic CM
field $K$, for any integral CM-Hermitian $J_0 \in M_n(\mathcal{O}_K)$ with $\det J \neq 0$ and
every $N \ge 1$, $[K(1) : K(N)] \le C_{\mathrm{ram}}(K, J_0) \cdot N^{n^2 + 1}$. -/
theorem relIndex_unitaryPrincipalCongruence_le_sharp (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} (J₀ : Matrix (Fin n) (Fin n) (𝓞 K))
    (hH : IsCMHermitian (J₀.map (algebraMap (𝓞 K) K)))
    (hdet : IsUnit (J₀.map (algebraMap (𝓞 K) K)).det) {N : ℕ} (hN : 0 < N) :
    (unitaryPrincipalCongruence K (J₀.map (algebraMap (𝓞 K) K)) N).relIndex
        (unitaryLevelOneSubgroup K (J₀.map (algebraMap (𝓞 K) K))) ≤
      unitaryCongruenceRamConst J₀ * N ^ (n ^ 2 + 1) :=
  relIndex_unitaryPrincipalCongruence_le_sharp_of_imag hdeg J₀ hH hdet
    (exists_purely_imaginary_int K).choose_spec.1 (exists_purely_imaginary_int K).choose_spec.2 hN
/-- The Gaussian rational field $\mathbb{Q}(i) = \mathrm{CyclotomicField}\,4\,\mathbb{Q}$ has
degree $2$ over $\mathbb{Q}$. -/
theorem finrank_gaussianRat : Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  rw [IsCyclotomicExtension.finrank (n := 4) (CyclotomicField 4 ℚ)
    (Polynomial.cyclotomic.irreducible_rat (by norm_num)),
    show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.totient_prime_pow Nat.prime_two (by norm_num)]; norm_num
/-- Existence of the purely imaginary Gaussian integer unit $\zeta \in \mathcal{O}_{\mathbb{Q}(i)}$
satisfying $\zeta^2 = -1$, $\bar{\zeta} = -\zeta$, and $N(\zeta) = 1$. -/
theorem gaussianRat_zeta_props :
    let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
    ∃ ζ : 𝓞 (CyclotomicField 4 ℚ),
      ζ ^ 2 = -1 ∧ IsUnit ζ ∧ cmConjInt (CyclotomicField 4 ℚ) ζ = -ζ ∧
      (Ideal.span {ζ}).absNorm = 1 := by
  let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
  let K := CyclotomicField 4 ℚ
  have hcyc : IsCyclotomicExtension {4} ℚ K := CyclotomicField.isCyclotomicExtension 4 ℚ
  let ζ₀ : K := IsCyclotomicExtension.zeta 4 ℚ K
  have hprim : IsPrimitiveRoot ζ₀ 4 := IsCyclotomicExtension.zeta_spec 4 ℚ K
  have hsq : ζ₀ ^ 2 = -1 := by
    have hfac : (ζ₀ ^ 2 - 1) * (ζ₀ ^ 2 + 1) = 0 := by linear_combination hprim.pow_eq_one
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact absurd ((hprim.pow_eq_one_iff_dvd 2).mp (sub_eq_zero.mp h1)) (by norm_num)
    · exact eq_neg_of_add_eq_zero_left h2
  let ζ : 𝓞 K := ⟨ζ₀, ⟨X ^ 2 + 1, Polynomial.monic_X_pow_add_C _ (by norm_num), by simp [hsq]⟩⟩
  have hζ_sq : ζ ^ 2 = -1 := Subtype.ext hsq
  have hζ_unit : IsUnit ζ := isUnit_iff_exists_inv.mpr ⟨-ζ, by rw [mul_neg, ← sq, hζ_sq, neg_neg]⟩
  have hconj : cmConjInt K ζ = -ζ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp
      (by rw [← map_pow, hζ_sq, map_neg, map_one] : (cmConjInt K ζ) ^ 2 = ζ ^ 2) with heq | hneg
    · exfalso
      have hfix : IsCMField.complexConj K ζ₀ = ζ₀ :=
        (cmConjInt_coe K ζ).symm.trans (congrArg Subtype.val heq)
      apply IsCMField.complexConj_ne_one K; refine AlgEquiv.ext fun x ↦ ?_
      change IsCMField.complexConj K x = x
      refine Algebra.adjoin_induction (fun b hb ↦ ?_) (fun r ↦ by rw [eq_ratCast, map_ratCast])
        (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb])
        (fun _ _ _ _ ha hb ↦ by rw [map_mul, ha, hb])
        (((IsCyclotomicExtension.iff_singleton (n := 4) (A := ℚ) (B := K)).mp hcyc).2 x)
      have h4 : (b - 1) * (b + 1) * (b - ζ₀) * (b + ζ₀) = 0 := by
        calc (b - 1) * (b + 1) * (b - ζ₀) * (b + ζ₀) = (b ^ 2 - 1) * (b ^ 2 - ζ₀ ^ 2) := by ring
          _ = b ^ 4 - 1 := by rw [hsq]; ring
          _ = 0 := sub_eq_zero.mpr hb
      rcases mul_eq_zero.mp h4 with h123 | h4'
      · rcases mul_eq_zero.mp h123 with h12 | h3'
        · rcases mul_eq_zero.mp h12 with h1' | h2'
          · rw [sub_eq_zero.mp h1', map_one]
          · rw [eq_neg_of_add_eq_zero_left h2', map_neg, map_one]
        · rw [sub_eq_zero.mp h3', hfix]
      · rw [eq_neg_of_add_eq_zero_left h4', map_neg, hfix]
    · exact hneg
  exact ⟨ζ, hζ_sq, hζ_unit, hconj,
    by rw [Ideal.span_singleton_eq_top.mpr hζ_unit, Ideal.absNorm_top]⟩
/-- **Explicit Sharp Bound on $\mathbb{Q}(i)$ for $J = I_n$**: for every $n \in \mathbb{N}$ and
every $N \ge 1$, $[K(1) : K(N)] \le 2^{2 n^2} \cdot N^{n^2 + 1}$. -/
theorem relIndex_unitaryPrincipalCongruence_gaussianRat_one_le {n N : ℕ} (hN : 0 < N) :
    let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
    (unitaryPrincipalCongruence (CyclotomicField 4 ℚ)
        (1 : Matrix (Fin n) (Fin n) (CyclotomicField 4 ℚ)) N).relIndex
      (unitaryLevelOneSubgroup (CyclotomicField 4 ℚ)
        (1 : Matrix (Fin n) (Fin n) (CyclotomicField 4 ℚ))) ≤
      2 ^ (2 * n ^ 2) * N ^ (n ^ 2 + 1) := by
  let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
  let K := CyclotomicField 4 ℚ
  obtain ⟨ζ, _, hζ_unit, hζ_conj, hζ_norm⟩ := gaussianRat_zeta_props
  have h1map : (1 : Matrix (Fin n) (Fin n) (𝓞 K)).map (algebraMap (𝓞 K) K) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  have hH : IsCMHermitian ((1 : Matrix (Fin n) (Fin n) (𝓞 K)).map (algebraMap (𝓞 K) K)) := by
    rw [h1map]; exact isCMHermitian_iff_apply.mpr fun i j ↦ by
      by_cases hij : i = j <;> [ (subst hij; simp); simp [hij, Ne.symm hij] ]
  have hdet : IsUnit ((1 : Matrix (Fin n) (Fin n) (𝓞 K)).map (algebraMap (𝓞 K) K)).det := by
    rw [h1map, Matrix.det_one]; exact isUnit_one
  have h := relIndex_unitaryPrincipalCongruence_le_sharp_of_imag finrank_gaussianRat
    (1 : Matrix (Fin n) (Fin n) (𝓞 K)) hH hdet hζ_unit.ne_zero hζ_conj hN
  rw [h1map, hζ_norm, Matrix.det_one, Ideal.span_singleton_one, Ideal.absNorm_top] at h
  have hth : lieStepThreshold (1 : Matrix (Fin n) (Fin n) (𝓞 K)) 2 = 2 := by
    simp [lieStepThreshold, Matrix.det_one, Ideal.span_singleton_one, Ideal.absNorm_top]
  simpa [hth] using h
/-- **Explicit Sharp Bound on $\mathbb{Q}(i)$ for $J = I_3$ ($n = 3$)**: for every $N \ge 1$,
$[K(1) : K(N)] \le 2^{18} \cdot N^{10}$. -/
theorem relIndex_unitaryPrincipalCongruence_gaussianRat_one_three_le {N : ℕ} (hN : 0 < N) :
    let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
    (unitaryPrincipalCongruence (CyclotomicField 4 ℚ)
        (1 : Matrix (Fin 3) (Fin 3) (CyclotomicField 4 ℚ)) N).relIndex
      (unitaryLevelOneSubgroup (CyclotomicField 4 ℚ)
        (1 : Matrix (Fin 3) (Fin 3) (CyclotomicField 4 ℚ))) ≤
      2 ^ 18 * N ^ 10 := by
  let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
  simpa using relIndex_unitaryPrincipalCongruence_gaussianRat_one_le (n := 3) hN

end GlobalSharpBoundAndGaussian

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
