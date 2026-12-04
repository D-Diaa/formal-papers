module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Prime
public import Mathlib.RingTheory.Noetherian.Defs

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.IntermediateField
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Finset.Max
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Characteristic-0 Triangular Jacobian Reduction

Given an injective ring homomorphism `val : R₀ →+* B` from a characteristic-`0` Noetherian
integral domain `R₀` to an integral domain `B`, and a point `y : Fin n → B`, let
`P = RingHom.ker (MvPolynomial.eval₂Hom val y)`.
By extracting a maximal algebraically independent subset of variables over `FractionRing R₀` and
successively taking minimal polynomials, we produce a lower-triangular system `h : Fin r →
MvPolynomial (Fin n) R₀` inside `P` with nonvanishing diagonal Jacobian entries modulo `P` that
generates `P` up to a single multiplier `s ∉ P`.
-/

@[expose] public section

namespace BigCohenMacaulay

section JacobianReduction

open MvPolynomial
open scoped IntermediateField

private lemma pderiv_rename_eq_zero_of_notMem {R σ τ : Type*} [CommRing R]
    {f : σ → τ} (v : τ) (hv : v ∉ Set.range f) (p : MvPolynomial σ R) :
    MvPolynomial.pderiv v (MvPolynomial.rename f p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.rename_X, Derivation.leibniz, hp, smul_zero, add_zero,
      MvPolynomial.pderiv_X, Pi.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd ⟨i, h⟩ hv),
      smul_zero]

private lemma pderiv_eval₂_poly_of_pderiv_eq_zero {R σ : Type*} [CommRing R]
    (v : σ) (Q : Polynomial (MvPolynomial σ R))
    (hQ : ∀ i : ℕ, MvPolynomial.pderiv v (Q.coeff i) = 0) :
    MvPolynomial.pderiv v (Q.eval₂ (RingHom.id (MvPolynomial σ R)) (MvPolynomial.X v)) =
      Q.derivative.eval₂ (RingHom.id (MvPolynomial σ R)) (MvPolynomial.X v) := by
  classical
  have hQsum : Q = ∑ i ∈ Q.support, Polynomial.C (Q.coeff i) * Polynomial.X ^ i :=
    Q.as_sum_support_C_mul_X_pow
  have hL : MvPolynomial.pderiv v
      (Q.eval₂ (RingHom.id (MvPolynomial σ R)) (MvPolynomial.X v)) =
      ∑ i ∈ Q.support,
        Q.coeff i * ((i : MvPolynomial σ R) * (MvPolynomial.X v) ^ (i - 1)) := by
    conv_lhs =>
      rw [hQsum, ← Polynomial.coe_eval₂RingHom, map_sum, Polynomial.coe_eval₂RingHom]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      RingHom.id_apply, Derivation.leibniz, hQ i, smul_zero, add_zero, smul_eq_mul,
      MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one]
  have hR : Q.derivative.eval₂ (RingHom.id (MvPolynomial σ R)) (MvPolynomial.X v) =
      ∑ i ∈ Q.support,
        Q.coeff i * ((i : MvPolynomial σ R) * (MvPolynomial.X v) ^ (i - 1)) := by
    conv_lhs =>
      rw [hQsum, Polynomial.derivative_sum, ← Polynomial.coe_eval₂RingHom, map_sum,
        Polynomial.coe_eval₂RingHom]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X_pow, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      RingHom.id_apply, map_natCast]
  exact hL.trans hR.symm

private lemma clearDenom_mvPolynomial {A K σ : Type*} [CommRing A]
    [Field K] (ι : A →+* K)
    (hsurj : ∀ c : K, ∃ u v : A, ι v ≠ 0 ∧ c = ι u / ι v)
    (p : MvPolynomial σ K) :
    ∃ (v : A) (q : MvPolynomial σ A),
      ι v ≠ 0 ∧ MvPolynomial.map ι q = MvPolynomial.C (ι v) * p := by
  classical
  have hcoef : ∀ α : p.support, ∃ u v : A, ι v ≠ 0 ∧ p.coeff α.1 = ι u / ι v :=
    fun α ↦ hsurj (p.coeff α.1)
  choose u den hden_ne hcoeff_eq using hcoef
  let V : A := ∏ α : p.support, den α
  have hV_ne : ι V ≠ 0 := by
    dsimp only [V]
    rw [map_prod, Finset.prod_ne_zero_iff]
    intro α _
    exact hden_ne α
  let q : MvPolynomial σ A := ∑ α : p.support,
    MvPolynomial.monomial α.1 (u α * ∏ β ∈ Finset.univ.erase α, den β)
  refine ⟨V, q, hV_ne, ?_⟩
  ext α
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
  by_cases hα : α ∈ p.support
  · let α₀ : p.support := ⟨α, hα⟩
    dsimp only [q]
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single α₀]
    · simp only [MvPolynomial.coeff_monomial, ↓reduceIte, map_mul, map_prod, α₀]
      dsimp only [V]
      rw [map_prod, ← Finset.mul_prod_erase Finset.univ (fun β ↦ ι (den β))
        (Finset.mem_univ ⟨α, hα⟩), hcoeff_eq ⟨α, hα⟩]
      have hd : ι (den ⟨α, hα⟩) ≠ 0 := hden_ne ⟨α, hα⟩
      field_simp [hd]
    · intro β _ hβα
      rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
      exact fun h ↦ False.elim (hβα (Subtype.ext h))
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ α₀))
  · rw [MvPolynomial.notMem_support_iff.mp hα, mul_zero]
    dsimp only [q]
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_zero, map_zero]
    intro β _
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
    exact fun h ↦ False.elim (hα (h ▸ β.2))

private lemma clearDenom_poly_mvPolynomial {A K σ : Type*} [CommRing A]
    [Field K] (ι : A →+* K)
    (hsurj : ∀ c : K, ∃ u v : A, ι v ≠ 0 ∧ c = ι u / ι v)
    (Q : Polynomial (MvPolynomial σ K)) :
    ∃ (v : A) (Q₀ : Polynomial (MvPolynomial σ A)),
      ι v ≠ 0 ∧
      Q₀.map (MvPolynomial.map ι) = Polynomial.C (MvPolynomial.C (ι v)) * Q := by
  classical
  have hterm : ∀ i : Q.support, ∃ (v : A) (q : MvPolynomial σ A),
      ι v ≠ 0 ∧ MvPolynomial.map ι q = MvPolynomial.C (ι v) * Q.coeff i.1 :=
    fun i ↦ clearDenom_mvPolynomial ι hsurj (Q.coeff i.1)
  choose den q_coeff hden_ne hq_eq using hterm
  let V : A := ∏ i : Q.support, den i
  have hV_ne : ι V ≠ 0 := by
    dsimp only [V]
    rw [map_prod, Finset.prod_ne_zero_iff]
    intro i _
    exact hden_ne i
  let Q₀ : Polynomial (MvPolynomial σ A) := ∑ i : Q.support,
    Polynomial.monomial i.1
      (MvPolynomial.C (∏ j ∈ Finset.univ.erase i, den j) * q_coeff i)
  refine ⟨V, Q₀, hV_ne, ?_⟩
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  by_cases hi : i ∈ Q.support
  · let i₀ : Q.support := ⟨i, hi⟩
    dsimp only [Q₀]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i₀]
    · simp only [Polynomial.coeff_monomial, Finsupp.single_apply, ↓reduceIte, map_mul,
        MvPolynomial.map_C, hq_eq i₀, i₀]
      dsimp only [V]
      rw [← mul_assoc, ← MvPolynomial.C_mul, map_prod, map_prod,
        Finset.prod_erase_mul Finset.univ (fun j ↦ ι (den j)) (Finset.mem_univ ⟨i, hi⟩)]
    · intro j _ hji
      rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right_iff]
      exact fun h ↦ False.elim (hji (Subtype.ext h))
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ i₀))
  · rw [Polynomial.notMem_support_iff.mp hi, mul_zero]
    dsimp only [Q₀]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_zero, map_zero]
    intro j _
    rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right_iff]
    exact fun h ↦ False.elim (hi (h ▸ j.2))

private lemma exists_poly_lift_to_fin_mvPolynomial {K L : Type*} [Field K] [Field L]
    [Algebra K L] {r : ℕ} (α : Fin r → L) (hAlg : ∀ j : Fin r, IsAlgebraic K (α j))
    (k : ℕ) (hk : k ≤ r) :
    let F := IntermediateField.adjoin K (Set.image α {a : Fin r | a.1 < k})
    let ev : MvPolynomial (Fin k) K →ₐ[K] L :=
      MvPolynomial.aeval (fun a : Fin k ↦ α ⟨a.1, lt_of_lt_of_le a.isLt hk⟩)
    ∀ x : F, ∃ p : MvPolynomial (Fin k) K, ev p = x.1 := by
  intro F ev x
  have hSub : F.toSubalgebra = Algebra.adjoin K (Set.image α {a : Fin r | a.1 < k}) := by
    refine IntermediateField.adjoin_toSubalgebra_of_isAlgebraic ?_
    rintro _ ⟨a, _, rfl⟩
    exact hAlg a
  have hrange : Set.image α {a : Fin r | a.1 < k} =
      Set.range (fun a : Fin k ↦ α ⟨a.1, lt_of_lt_of_le a.isLt hk⟩) := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a.1, ha⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨⟨a.1, lt_of_lt_of_le a.isLt hk⟩, a.isLt, rfl⟩
  have hx_mem : x.1 ∈ ev.range := by
    rw [← Algebra.adjoin_range_eq_range_aeval, ← hrange, ← hSub]
    exact x.2
  exact hx_mem

private lemma finPoly_eq_range_embed_eval {K : Type*} [CommRing K] (j : ℕ) :
    ∀ p : MvPolynomial (Fin (j + 1)) K,
      ∃ P : Polynomial (MvPolynomial (Fin j) K),
        p = P.eval₂ (MvPolynomial.rename Fin.castSucc).toRingHom
          (MvPolynomial.X (Fin.last j)) := by
  intro p
  let e : MvPolynomial (Fin (j + 1)) K →+* Polynomial (MvPolynomial (Fin j) K) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
      (Fin.lastCases Polynomial.X (fun k ↦ Polynomial.C (MvPolynomial.X k)))
  refine ⟨e p, ?_⟩
  have hcomp :
      (Polynomial.eval₂RingHom (MvPolynomial.rename Fin.castSucc).toRingHom
        (MvPolynomial.X (Fin.last j))).comp e =
      RingHom.id (MvPolynomial (Fin (j + 1)) K) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [e]
    · intro i
      cases i using Fin.lastCases with
      | last => simp [e]
      | cast k => simp [e]
  exact (congrFun (congrArg DFunLike.coe hcomp) p).symm

private lemma extract_max_alg_basis
    {R₀ L : Type*} [CommRing R₀] [IsDomain R₀] [CharZero R₀] [Field L] {n : ℕ}
    (toL : MvPolynomial (Fin n) R₀ →+* L)
    (hC_inj : Function.Injective
      (toL.comp (MvPolynomial.C : R₀ →+* MvPolynomial (Fin n) R₀))) :
    ∃ (S : Finset (Fin n)) (r : ℕ) (μ : Fin r ↪ Fin n) (K_S : Subfield L)
      (ιS : MvPolynomial S R₀ →+* K_S),
      (∀ j : Fin r, μ j ∉ S) ∧
      (∀ u : MvPolynomial S R₀, (ιS u : L) = toL (MvPolynomial.rename Subtype.val u)) ∧
      Function.Injective ιS ∧
      (∀ c : K_S, ∃ u v : MvPolynomial S R₀, ιS v ≠ 0 ∧ c = ιS u / ιS v) ∧
      (∀ j : Fin r, IsAlgebraic K_S (toL (MvPolynomial.X (μ j)))) ∧
      (∀ i : Fin n, i ∉ S → ∃ j : Fin r, μ j = i) := by
  classical
  let K₀ := FractionRing R₀
  let toK : K₀ →+* L := IsFractionRing.lift hC_inj
  have htoK_inj : Function.Injective toK := toK.injective
  let φK (S' : Finset (Fin n)) : MvPolynomial S' K₀ →+* L :=
    MvPolynomial.eval₂Hom toK (fun i ↦ toL (MvPolynomial.X i.1))
  let cands : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Finset (Fin n))).filter (fun S' ↦ Function.Injective (φK S'))
  have h_empty_mem : (∅ : Finset (Fin n)) ∈ cands := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hcomp : φK ∅ =
        toK.comp (MvPolynomial.isEmptyRingEquiv K₀ (∅ : Finset (Fin n))).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [φK, MvPolynomial.isEmptyRingEquiv]
      · intro i; exact (Finset.notMem_empty i.1 i.2).elim
    rw [hcomp]
    exact htoK_inj.comp (RingEquiv.injective _)
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image cands Finset.card ⟨∅, h_empty_mem⟩
  have hS_inj : Function.Injective (φK S) := (Finset.mem_filter.mp hS_mem).2
  let φS : MvPolynomial S R₀ →+* L :=
    toL.comp (MvPolynomial.rename (Subtype.val : S → Fin n)).toRingHom
  have hφS_factor : φS = (φK S).comp (MvPolynomial.map (algebraMap R₀ K₀)) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [φS, φK, toK, IsFractionRing.lift_algebraMap]
    · intro i; simp [φS, φK]
  have hφS_inj : Function.Injective φS := by
    rw [hφS_factor]
    exact hS_inj.comp (MvPolynomial.map_injective _ (IsFractionRing.injective R₀ K₀))
  let K_S : Subfield L :=
    { carrier := {x : L | ∃ u v : MvPolynomial S R₀, φS v ≠ 0 ∧ x = φS u / φS v}
      one_mem' := ⟨1, 1, by simp, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨u₁, v₁, hv₁, rfl⟩ ⟨u₂, v₂, hv₂, rfl⟩
        refine ⟨u₁ * u₂, v₁ * v₂, by rw [map_mul]; exact mul_ne_zero hv₁ hv₂, ?_⟩
        rw [map_mul, map_mul, div_mul_div_comm]
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨u₁, v₁, hv₁, rfl⟩ ⟨u₂, v₂, hv₂, rfl⟩
        refine ⟨u₁ * v₂ + u₂ * v₁, v₁ * v₂,
          by rw [map_mul]; exact mul_ne_zero hv₁ hv₂, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hv₁ hv₂,
          mul_comm (φS v₁) (φS u₂)]
      neg_mem' := by
        rintro _ ⟨u, v, hv, rfl⟩
        exact ⟨-u, v, hv, by rw [map_neg, neg_div]⟩
      inv_mem' := by
        rintro x ⟨u, v, hv, rfl⟩
        by_cases hu : φS u = 0
        · refine ⟨0, 1, by simp, ?_⟩; simp [hu]
        · exact ⟨v, u, hu, by rw [inv_div]⟩ }
  let ιS : MvPolynomial S R₀ →+* K_S :=
    RingHom.codRestrict φS K_S (fun u ↦ ⟨u, 1, by simp, by simp⟩)
  have hιS_inj : Function.Injective ιS := fun x y hxy ↦ hφS_inj (congrArg Subtype.val hxy)
  have hιS_surj :
      ∀ c : K_S, ∃ u v : MvPolynomial S R₀, ιS v ≠ 0 ∧ c = ιS u / ιS v := by
    rintro ⟨x, u, v, hv, rfl⟩
    refine ⟨u, v, fun h0 ↦ hv (congrArg Subtype.val h0), Subtype.ext rfl⟩
  have htoK_mem : ∀ c : K₀, toK c ∈ K_S := fun c ↦ by
    obtain ⟨⟨num, den⟩, hnd⟩ := IsLocalization.surj (nonZeroDivisors R₀) c
    have hd_ne : algebraMap R₀ K₀ (den : R₀) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors den.2
    have hden_L : φS (MvPolynomial.C (den : R₀)) ≠ 0 := by
      rw [hφS_factor, RingHom.comp_apply, MvPolynomial.map_C]
      change φK S (MvPolynomial.C (algebraMap R₀ K₀ (den : R₀))) ≠ 0
      simp only [φK, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
      exact (map_ne_zero_iff toK htoK_inj).mpr hd_ne
    refine ⟨MvPolynomial.C num, MvPolynomial.C (den : R₀), hden_L, ?_⟩
    rw [eq_div_iff hden_L]
    have h1 := congrArg toK hnd
    rw [map_mul] at h1
    simp only [φS, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.rename_C, toK, IsFractionRing.lift_algebraMap] at h1 ⊢
    exact h1
  let toKS : K₀ →+* K_S := RingHom.codRestrict toK K_S htoK_mem
  let φKS : MvPolynomial S K₀ →+* K_S :=
    MvPolynomial.eval₂Hom toKS (fun i ↦ ιS (MvPolynomial.X i))
  have hφKS_sub : K_S.subtype.comp φKS = φK S := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [φKS, toKS, φK]
    · intro i; simp [φKS, ιS, φS, φK]
  have hφKS_inj : Function.Injective φKS := fun a b hab ↦
    hS_inj (by
      have := congrArg K_S.subtype hab
      change (K_S.subtype.comp φKS) a = (K_S.subtype.comp φKS) b at this
      rwa [hφKS_sub] at this)
  let T : Finset (Fin n) := Finset.univ \ S
  let eT : T ≃ Fin T.card := T.equivFin
  let μ : Fin T.card ↪ Fin n :=
    ⟨fun j ↦ (eT.symm j).1, Subtype.coe_injective.comp eT.symm.injective⟩
  have hμ_notMem : ∀ j : Fin T.card, μ j ∉ S :=
    fun j ↦ (Finset.mem_sdiff.mp (eT.symm j).2).2
  refine ⟨S, T.card, μ, K_S, ιS, hμ_notMem, fun u ↦ rfl, hιS_inj, hιS_surj, ?_, ?_⟩
  · intro j
    let S' : Finset (Fin n) := insert (μ j) S
    have hcard : S.card < S'.card := by
      rw [Finset.card_insert_of_notMem (hμ_notMem j)]; exact Nat.lt_succ_self _
    have hnot_inj : ¬ Function.Injective (φK S') := fun hinj ↦ by
      have hle := hS_max S' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj⟩)
      omega
    obtain ⟨p, hp0, hp_eval⟩ : ∃ p : MvPolynomial S' K₀, p ≠ 0 ∧ φK S' p = 0 := by
      by_contra hnone; push Not at hnone
      exact hnot_inj ((injective_iff_map_eq_zero _).mpr fun a ha ↦
        by_contra fun ha0 ↦ hnone a ha0 ha)
    let eOpt : Option S ≃ S' :=
      { toFun := fun o ↦ match o with
          | none => ⟨μ j, Finset.mem_insert_self _ _⟩
          | some i => ⟨i.1, Finset.mem_insert_of_mem i.2⟩
        invFun := fun i ↦ if h : i.1 = μ j then none
          else some ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
        left_inv := fun o ↦ by
          cases o with
          | none => simp
          | some i =>
            have hne : i.1 ≠ μ j := fun h ↦ hμ_notMem j (h ▸ i.2)
            simp [hne]
        right_inv := fun i ↦ by
          by_cases h : i.1 = μ j
          · simp only [h, ↓reduceDIte]; exact Subtype.ext h.symm
          · simp only [h, ↓reduceDIte] }
    let ePoly : MvPolynomial S' K₀ ≃ₐ[K₀] Polynomial (MvPolynomial S K₀) :=
      (MvPolynomial.renameEquiv K₀ eOpt.symm).trans (MvPolynomial.optionEquivLeft K₀ S)
    let q : Polynomial K_S := (ePoly p).map φKS
    have hq0 : q ≠ 0 :=
      (Polynomial.map_ne_zero_iff hφKS_inj).mpr ((ePoly.map_ne_zero_iff).mpr hp0)
    refine ⟨q, hq0, ?_⟩
    have hcomp : (Polynomial.aeval (toL (MvPolynomial.X (μ j)))).toRingHom.comp
        ((Polynomial.mapRingHom φKS).comp ePoly.toRingHom) = φK S' := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.coe_mapRingHom]
        change Polynomial.aeval (toL (MvPolynomial.X (μ j)))
          (Polynomial.map φKS (ePoly (MvPolynomial.C c))) = φK S' (MvPolynomial.C c)
        dsimp only [ePoly]
        rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C,
          MvPolynomial.optionEquivLeft_C, Polynomial.map_C, Polynomial.aeval_C]
        have hc_eq : (K_S.subtype.comp φKS) (MvPolynomial.C c) = φK S (MvPolynomial.C c) :=
          congrFun (congrArg DFunLike.coe hφKS_sub) (MvPolynomial.C c)
        change K_S.subtype (φKS (MvPolynomial.C c)) = φK S' (MvPolynomial.C c)
        exact hc_eq.trans (by simp [φK])
      · intro i
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.coe_mapRingHom]
        change Polynomial.aeval (toL (MvPolynomial.X (μ j)))
          (Polynomial.map φKS (ePoly (MvPolynomial.X i))) = φK S' (MvPolynomial.X i)
        dsimp only [ePoly]
        rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
        by_cases hi : i.1 = μ j
        · have he : eOpt.symm i = none := by dsimp [eOpt]; simp [hi]
          rw [he, MvPolynomial.optionEquivLeft_X_none, Polynomial.map_X, Polynomial.aeval_X]
          simp [φK, hi]
        · have he : eOpt.symm i = some ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hi⟩ := by
            dsimp [eOpt]; simp [hi]
          rw [he, MvPolynomial.optionEquivLeft_X_some, Polynomial.map_C, Polynomial.aeval_C]
          let si : S := ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hi⟩
          have hxi : (K_S.subtype.comp φKS) (MvPolynomial.X si) = φK S (MvPolynomial.X si) :=
            congrFun (congrArg DFunLike.coe hφKS_sub) _
          exact hxi.trans (by simp [φK, si])
    exact (congrFun (congrArg DFunLike.coe hcomp) p).trans hp_eval
  · intro i hi
    have hiT : i ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
    exact ⟨eT ⟨i, hiT⟩, by simp [μ]⟩

private lemma triangular_system_generates_in_field
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {r : ℕ} (α : Fin r → L) (hAlg : ∀ j : Fin r, IsAlgebraic K (α j)) :
    ∃ (q : (j : Fin r) → Polynomial (MvPolynomial (Fin j.1) K)),
      (∀ j : Fin r, (q j).Monic) ∧
      (∀ j : Fin r,
        (q j).map (MvPolynomial.aeval (fun a : Fin j.1 ↦
          α ⟨a.1, lt_of_lt_of_le a.isLt (le_of_lt j.2)⟩)).toRingHom =
          (minpoly (IntermediateField.adjoin K (Set.image α {a : Fin r | a.1 < j.1})) (α j)).map
            (IntermediateField.adjoin K (Set.image α {a : Fin r | a.1 < j.1})).val.toRingHom) ∧
      (∀ (k : ℕ) (hk : k ≤ r) (p : MvPolynomial (Fin k) K),
        MvPolynomial.aeval (fun a : Fin k ↦ α ⟨a.1, lt_of_lt_of_le a.isLt hk⟩) p = 0 →
        p ∈ Ideal.span (Set.range (fun a : Fin k ↦
          let j : Fin r := ⟨a.1, lt_of_lt_of_le a.isLt hk⟩
          let inj : Fin (a.1 + 1) ↪ Fin k :=
            ⟨fun b ↦ ⟨b.1, lt_of_lt_of_le b.isLt (Nat.succ_le_of_lt a.isLt)⟩,
              fun _ _ hb ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) hb)⟩
          MvPolynomial.rename inj
            ((q j).eval₂ (MvPolynomial.rename Fin.castSucc).toRingHom
              (MvPolynomial.X (Fin.last a.1)))))) := by
  classical
  let F : ℕ → IntermediateField K L := fun k ↦
    IntermediateField.adjoin K (Set.image α {a : Fin r | a.1 < k})
  let ev : (k : ℕ) → k ≤ r → MvPolynomial (Fin k) K →ₐ[K] L := fun k hk ↦
    MvPolynomial.aeval (fun a : Fin k ↦ α ⟨a.1, lt_of_lt_of_le a.isLt hk⟩)
  have hev_mem : ∀ (k : ℕ) (hk : k ≤ r) (p : MvPolynomial (Fin k) K), ev k hk p ∈ F k := by
    intro k hk p
    induction p using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.aeval_C]; exact (F k).algebraMap_mem c
    | add p q hp hq => rw [map_add]; exact (F k).add_mem hp hq
    | mul_X p a hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      exact (F k).mul_mem hp (IntermediateField.subset_adjoin _ _
        ⟨⟨a.1, lt_of_lt_of_le a.isLt hk⟩, a.isLt, rfl⟩)
  let evSub (k : ℕ) (hk : k ≤ r) : MvPolynomial (Fin k) K →ₐ[K] (F k).toSubalgebra :=
    (ev k hk).codRestrict (F k).toSubalgebra (hev_mem k hk)
  have hevSub_surj : ∀ (k : ℕ) (hk : k ≤ r), Function.Surjective (evSub k hk) := by
    intro k hk x
    obtain ⟨p, hp⟩ := exists_poly_lift_to_fin_mvPolynomial α hAlg k hk x
    exact ⟨p, Subtype.ext hp⟩
  have hlift_poly : ∀ j : Fin r, ∃ (q : Polynomial (MvPolynomial (Fin j.1) K)),
      q.Monic ∧
      q.map (evSub j.1 (le_of_lt j.2)).toRingHom = minpoly (F j.1) (α j) := by
    intro j
    let m := minpoly (F j.1) (α j)
    have hm_monic : m.Monic := minpoly.monic (hAlg j).isIntegral.tower_top
    choose c hc using fun i : ℕ ↦ hevSub_surj j.1 (le_of_lt j.2) (m.coeff i)
    let d := m.natDegree
    let q : Polynomial (MvPolynomial (Fin j.1) K) :=
      Polynomial.X ^ d + ∑ i ∈ Finset.range d, Polynomial.monomial i (c i)
    have hq_monic : q.Monic := by
      have hdeg_sum : (∑ i ∈ Finset.range d, Polynomial.monomial i (c i)).degree <
          (d : WithBot ℕ) := by
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro i hi
        rw [Polynomial.finsetSum_coeff]
        exact Finset.sum_eq_zero fun t ht ↦
          Polynomial.coeff_monomial_of_ne _ (by have := Finset.mem_range.mp ht; omega)
      exact Polynomial.monic_X_pow_add hdeg_sum
    refine ⟨q, hq_monic, ?_⟩
    rw [AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]
    intro i
    rw [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    dsimp only [q]
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
    by_cases hid : i = d
    · subst hid
      simp only [↓reduceIte, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_zero, add_zero, map_one, ← Polynomial.leadingCoeff, hm_monic.leadingCoeff]
      intro t ht
      simp [(Finset.mem_range.mp ht).ne]
    · have hlt_or : i < d ∨ d < i := lt_or_gt_of_ne hid
      rcases hlt_or with hlt | hgt
      · simp only [hid, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single i]
        · rw [Polynomial.coeff_monomial_same]; exact hc i
        · intro t _ hti; simp [Polynomial.coeff_monomial, hti]
        · intro hi'; exact False.elim (hi' (Finset.mem_range.mpr hlt))
      · simp only [hid, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_zero, map_zero]
        · dsimp only [m, d] at hgt ⊢
          exact (Polynomial.coeff_eq_zero_of_natDegree_lt hgt).symm
        · intro t ht
          have hti : t ≠ i := fun h ↦ by have := Finset.mem_range.mp ht; omega
          simp [Polynomial.coeff_monomial, hti]
  choose q hq_monic hq_map using hlift_poly
  have hq_map' : ∀ j : Fin r, (q j).map (ev j.1 (le_of_lt j.2)).toRingHom =
      (minpoly (F j.1) (α j)).map (F j.1).val.toRingHom := fun j ↦ by
    have hcomp : (ev j.1 (le_of_lt j.2)).toRingHom =
        (F j.1).val.toRingHom.comp (evSub j.1 (le_of_lt j.2)).toRingHom := rfl
    rw [hcomp, ← Polynomial.map_map, hq_map j]
  let H_q (k : ℕ) (hk : k ≤ r) (a : Fin k) : MvPolynomial (Fin k) K :=
    let j : Fin r := ⟨a.1, lt_of_lt_of_le a.isLt hk⟩
    let inj : Fin (a.1 + 1) → Fin k :=
      fun b ↦ ⟨b.1, lt_of_lt_of_le b.isLt (Nat.succ_le_of_lt a.isLt)⟩
    MvPolynomial.rename inj
      ((q j).eval₂ (MvPolynomial.rename Fin.castSucc).toRingHom (MvPolynomial.X (Fin.last a.1)))
  have hH_ideal : ∀ (k : ℕ) (hk : k ≤ r) (p : MvPolynomial (Fin k) K),
      ev k hk p = 0 → p ∈ Ideal.span (Set.range (H_q k hk)) := by
    intro k
    induction k with
    | zero =>
      intro hk p hp
      have hp_const : p = MvPolynomial.C (p.coeff 0) := by
        ext α; have hα : α = 0 := Subsingleton.elim α 0; subst hα; simp
      rw [hp_const, MvPolynomial.aeval_C] at hp
      have hc0 : p.coeff 0 = 0 := (algebraMap K L).injective (by simpa using hp)
      rw [hp_const, hc0, map_zero]
      exact Ideal.zero_mem _
    | succ k ih =>
      intro hk p hp
      let j : Fin r := ⟨k, hk⟩
      let castEmb : MvPolynomial (Fin k) K →+* MvPolynomial (Fin (k + 1)) K :=
        (MvPolynomial.rename Fin.castSucc).toRingHom
      let Xk : MvPolynomial (Fin (k + 1)) K := MvPolynomial.X (Fin.last k)
      obtain ⟨P, hP_eq⟩ := finPoly_eq_range_embed_eval (K := K) k p
      let qk : Polynomial (MvPolynomial (Fin k) K) := q j
      let qm : Polynomial (MvPolynomial (Fin k) K) := P %ₘ qk
      let qq : Polynomial (MvPolynomial (Fin k) K) := P /ₘ qk
      have hdiv := Polynomial.modByMonic_add_div P qk
      have hp_decomp :
          p = qk.eval₂ castEmb Xk * qq.eval₂ castEmb Xk + qm.eval₂ castEmb Xk := by
        have h1 : p = (qm + qk * qq).eval₂ castEmb Xk := by rw [hdiv]; exact hP_eq
        rw [h1, Polynomial.eval₂_add, Polynomial.eval₂_mul, add_comm (qm.eval₂ castEmb Xk)]
      have hqm_deg : qm.degree < (minpoly (F k) (α j)).degree := by
        have h1 : qm.degree < qk.degree := Polynomial.degree_modByMonic_lt P (hq_monic j)
        have h2 : qk.degree = (minpoly (F k) (α j)).degree := by
          change (q j).degree = (minpoly (F j.1) (α j)).degree
          rw [← hq_map j, (hq_monic j).degree_map]
        exact h2 ▸ h1
      let toF : MvPolynomial (Fin k) K →+* F k := (evSub k (Nat.le_of_lt hk)).toRingHom
      have hcomp_eval : (ev (k + 1) hk : MvPolynomial (Fin (k + 1)) K →+* L).comp castEmb =
          (F k).val.toRingHom.comp toF := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [castEmb, toF, ev, evSub]
        · intro a
          rw [RingHom.comp_apply, RingHom.comp_apply]
          change ev (k + 1) hk (MvPolynomial.rename Fin.castSucc (MvPolynomial.X a)) =
            (F k).val (evSub k (Nat.le_of_lt hk) (MvPolynomial.X a))
          rw [MvPolynomial.rename_X]
          have hL : ev (k + 1) hk (MvPolynomial.X a.castSucc) =
              α ⟨a.1, lt_of_lt_of_le a.isLt (Nat.le_of_lt hk)⟩ := by
            dsimp only [ev]; rw [MvPolynomial.aeval_X]; simp
          have hR : (F k).val (evSub k (Nat.le_of_lt hk) (MvPolynomial.X a)) =
              α ⟨a.1, lt_of_lt_of_le a.isLt (Nat.le_of_lt hk)⟩ := by
            change ev k (Nat.le_of_lt hk) (MvPolynomial.X a) = _
            dsimp only [ev]; rw [MvPolynomial.aeval_X]
          exact hL.trans hR.symm
      have heval_poly : ∀ Q : Polynomial (MvPolynomial (Fin k) K),
          ev (k + 1) hk (Q.eval₂ castEmb Xk) =
            Polynomial.eval₂ (F k).val.toRingHom (α j) (Q.map toF) := fun Q ↦ by
        rw [← AlgHom.coe_toRingHom (ev (k + 1) hk), Polynomial.hom_eval₂,
          AlgHom.coe_toRingHom, hcomp_eval, Polynomial.eval₂_map]
        simp [Xk, ev, j]
      have hqm_ev : Polynomial.eval₂ (F k).val.toRingHom (α j) (qm.map toF) = 0 := by
        have hp_ev : ev (k + 1) hk p = 0 := hp
        rw [hp_decomp, map_add, map_mul, heval_poly qk, heval_poly qm] at hp_ev
        have hqk_zero : Polynomial.eval₂ (F k).val.toRingHom (α j) (qk.map toF) = 0 := by
          change Polynomial.eval₂ (algebraMap (↥(F j.1)) L) (α j)
            ((q j).map (evSub j.1 (le_of_lt j.2)).toRingHom) = 0
          rw [hq_map j, ← Polynomial.aeval_def]
          exact minpoly.aeval (F j.1) (α j)
        rw [hqk_zero, zero_mul, zero_add] at hp_ev
        exact hp_ev
      have hqm_zero : qm.map toF = 0 := by
        by_contra hnz
        have hqm_ev' : Polynomial.eval₂ (algebraMap (↥(F k)) L) (α j) (qm.map toF) = 0 :=
          hqm_ev
        have hdvd : minpoly (F k) (α j) ∣ qm.map toF :=
          minpoly.dvd (F k) (α j) (by simpa [Polynomial.aeval_def] using hqm_ev')
        have hle := Polynomial.degree_le_of_dvd hdvd hnz
        have hlt : (qm.map toF).degree < (minpoly (F k) (α j)).degree :=
          (Polynomial.degree_map_le (f := toF) (p := qm)).trans_lt hqm_deg
        exact absurd hle (not_le_of_gt hlt)
      have hqm_coeffs :
          ∀ i : ℕ, qm.coeff i ∈ Ideal.span (Set.range (H_q k (Nat.le_of_lt hk))) :=
        fun i ↦ ih (Nat.le_of_lt hk) (qm.coeff i) (by
          have := congrArg (fun r : Polynomial (F k) ↦ (r.coeff i).1) hqm_zero
          rw [Polynomial.coeff_map, Polynomial.coeff_zero, ZeroMemClass.coe_zero] at this
          exact this)
      have hqm_mem : qm.eval₂ castEmb Xk ∈ Ideal.span (Set.range (H_q (k + 1) hk)) := by
        have hsum : qm = ∑ i ∈ qm.support, Polynomial.C (qm.coeff i) * Polynomial.X ^ i :=
          qm.as_sum_support_C_mul_X_pow
        rw [hsum, ← Polynomial.coe_eval₂RingHom, map_sum]
        refine Ideal.sum_mem _ fun i _ ↦ ?_
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
          Polynomial.eval₂_pow, Polynomial.eval₂_X]
        refine Ideal.mul_mem_right _ _ ?_
        have hsub : Ideal.map castEmb (Ideal.span (Set.range (H_q k (Nat.le_of_lt hk)))) ≤
            Ideal.span (Set.range (H_q (k + 1) hk)) := by
          rw [Ideal.map_span, Ideal.span_le]
          rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
          have ha_eq : castEmb (H_q k (Nat.le_of_lt hk) a) =
              H_q (k + 1) hk ⟨a.1, Nat.lt_succ_of_lt a.2⟩ := by
            dsimp only [castEmb, H_q]
            change MvPolynomial.rename Fin.castSucc (MvPolynomial.rename _ _) =
              MvPolynomial.rename _ _
            rw [MvPolynomial.rename_rename]
            rfl
          rw [ha_eq]
          exact Ideal.subset_span ⟨⟨a.1, Nat.lt_succ_of_lt a.2⟩, rfl⟩
        exact hsub (Ideal.mem_map_of_mem castEmb (hqm_coeffs i))
      have hqk_mem : qk.eval₂ castEmb Xk ∈ Ideal.span (Set.range (H_q (k + 1) hk)) := by
        have hlast : H_q (k + 1) hk ⟨k, Nat.lt_succ_self k⟩ = qk.eval₂ castEmb Xk := by
          dsimp only [H_q]
          have hid : (fun b : Fin (k + 1) ↦ (⟨b.1,
              lt_of_lt_of_le b.isLt (Nat.succ_le_of_lt (Nat.lt_succ_self k))⟩ : Fin (k + 1))) =
              id := funext fun _ ↦ Fin.ext rfl
          rw [hid, MvPolynomial.rename_id]
          rfl
        rw [← hlast]
        exact Ideal.subset_span ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩
      rw [hp_decomp]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hqk_mem) hqm_mem
  exact ⟨q, hq_monic, hq_map', hH_ideal⟩

/-- **Elementary Characteristic-0 Triangular Jacobian Reduction**:
Given an injective homomorphism `val : R₀ →+* B` from a characteristic-`0` Noetherian integral
domain `R₀` into an integral domain `B`, and a point `y : Fin n → B`, let
`P = RingHom.ker (MvPolynomial.eval₂Hom val y)`.
Then there exist `r : ℕ`, an injection `μ : Fin r ↪ Fin n`, a lower-triangular system
`h : Fin r → MvPolynomial (Fin n) R₀`,
and a multiplier `s : MvPolynomial (Fin n) R₀` such that:
* every `h j` belongs to `P`;
* `MvPolynomial.pderiv (μ j') (h j) = 0` whenever `j.1 < j'.1`;
* `MvPolynomial.pderiv (μ j) (h j) ∉ P` for every `j`;
* `s ∉ P`; and
* `s * g ∈ Ideal.span (Set.range h)` for every `g ∈ P`. -/
theorem exists_triangular_jacobian_of_prime
    {R₀ B : Type*} [CommRing R₀] [IsDomain R₀] [IsNoetherianRing R₀] [CharZero R₀]
    [CommRing B] [IsDomain B] (val : R₀ →+* B) (hval : Function.Injective val)
    {n : ℕ} (y : Fin n → B) :
    let P := RingHom.ker (MvPolynomial.eval₂Hom val y)
    ∃ (r : ℕ) (μ : Fin r ↪ Fin n) (h : Fin r → MvPolynomial (Fin n) R₀)
      (s : MvPolynomial (Fin n) R₀),
      (∀ j : Fin r, h j ∈ P) ∧
      (∀ j j' : Fin r, j.1 < j'.1 → MvPolynomial.pderiv (μ j') (h j) = 0) ∧
      (∀ j : Fin r, MvPolynomial.pderiv (μ j) (h j) ∉ P) ∧
      s ∉ P ∧
      ∀ g ∈ P, s * g ∈ Ideal.span (Set.range h) := by
  classical
  intro P
  let Q := MvPolynomial (Fin n) R₀ ⧸ P
  have _ : P.IsPrime := RingHom.ker_isPrime _
  let L := FractionRing Q
  let toL : MvPolynomial (Fin n) R₀ →+* L := (algebraMap Q L).comp (Ideal.Quotient.mk P)
  have htoL_zero : ∀ p, toL p = 0 ↔ p ∈ P := fun p ↦ by
    dsimp only [toL]
    rw [RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective Q L),
      Ideal.Quotient.eq_zero_iff_mem]
  have hC_inj : Function.Injective
      (toL.comp (MvPolynomial.C : R₀ →+* MvPolynomial (Fin n) R₀)) :=
    (injective_iff_map_eq_zero _).mpr fun r hr ↦ by
      rw [RingHom.comp_apply, htoL_zero, RingHom.mem_ker, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_C] at hr
      exact hval (hr.trans (map_zero val).symm)
  obtain ⟨S, r, μ, K_S, ιS, hμ_notMem, hιS_val, hιS_inj, hιS_surj, hAlg, hS_compl⟩ :=
    extract_max_alg_basis toL hC_inj
  have hchar0_L : CharZero L := charZero_of_injective_ringHom hC_inj
  have _ : CharZero K_S := ⟨fun m n h ↦
    @Nat.cast_injective L _ hchar0_L m n (by simpa using congrArg K_S.subtype h)⟩
  let α : Fin r → L := fun j ↦ toL (MvPolynomial.X (μ j))
  obtain ⟨q, hq_monic, hq_map, hH_ideal⟩ :=
    triangular_system_generates_in_field (K := K_S) (L := L) α hAlg
  have hclear : ∀ j : Fin r, ∃ (den : MvPolynomial S R₀)
      (Q₀ : Polynomial (MvPolynomial (Fin j.1) (MvPolynomial S R₀))),
      ιS den ≠ 0 ∧
      Q₀.map (MvPolynomial.map ιS) = Polynomial.C (MvPolynomial.C (ιS den)) * q j := fun j ↦
    clearDenom_poly_mvPolynomial ιS hιS_surj (q j)
  choose denQ Q₀ hdenQ_ne hQ₀_eq using hclear
  let embedStep (k : ℕ) (hk : k ≤ r) :
      MvPolynomial (Fin k) (MvPolynomial S R₀) →+* MvPolynomial (Fin n) R₀ :=
    MvPolynomial.eval₂Hom (MvPolynomial.rename Subtype.val).toRingHom
      (fun a : Fin k ↦ MvPolynomial.X (μ ⟨a.1, lt_of_lt_of_le a.isLt hk⟩))
  let h : Fin r → MvPolynomial (Fin n) R₀ := fun j ↦
    ((Q₀ j).map (embedStep j.1 (le_of_lt j.2))).eval₂
      (RingHom.id (MvPolynomial (Fin n) R₀)) (MvPolynomial.X (μ j))
  have hembed_comp_toL : ∀ (k : ℕ) (hk : k ≤ r),
      toL.comp (embedStep k hk) =
      (MvPolynomial.aeval (fun a : Fin k ↦ α ⟨a.1, lt_of_lt_of_le a.isLt hk⟩)).toRingHom.comp
        (MvPolynomial.map ιS) := by
    intro k hk
    apply MvPolynomial.ringHom_ext
    · intro p
      simp only [embedStep, RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.map_C, MvPolynomial.aeval_C]
      exact (hιS_val p).symm
    · intro a
      simp [embedStep, α]
  have hh_mem : ∀ j : Fin r, h j ∈ P := fun j ↦ by
    rw [← htoL_zero]
    dsimp only [h]
    rw [Polynomial.hom_eval₂, RingHom.comp_id, Polynomial.eval₂_map]
    rw [hembed_comp_toL j.1 (le_of_lt j.2), ← Polynomial.eval₂_map, hQ₀_eq j,
      Polynomial.eval₂_mul, Polynomial.eval₂_eq_eval_map (p := q j),
      show Polynomial.map (MvPolynomial.aeval (fun a : Fin j.1 ↦
          α ⟨a.1, lt_of_lt_of_le a.isLt (le_of_lt j.2)⟩)).toRingHom (q j) =
        Polynomial.map (IntermediateField.adjoin K_S
          (Set.image α {a : Fin r | a.1 < j.1})).val.toRingHom
          (minpoly (IntermediateField.adjoin K_S
            (Set.image α {a : Fin r | a.1 < j.1})) (α j))
        from hq_map j,
      ← Polynomial.eval₂_eq_eval_map]
    change _ * Polynomial.eval₂
      (algebraMap (IntermediateField.adjoin K_S (Set.image α {a : Fin r | a.1 < j.1})) L)
      (α j) (minpoly _ (α j)) = 0
    rw [← Polynomial.aeval_def, minpoly.aeval _ (α j), mul_zero]
  have hembed_notMem_vars : ∀ (k : ℕ) (hk : k ≤ r) (j' : Fin r) (hkj : k ≤ j'.1)
      (p : MvPolynomial (Fin k) (MvPolynomial S R₀)),
      MvPolynomial.pderiv (μ j') (embedStep k hk p) = 0 := by
    intro k hk j' hkj p
    induction p using MvPolynomial.induction_on with
    | C u =>
      simp only [embedStep, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
      refine pderiv_rename_eq_zero_of_notMem (μ j') ?_ u
      rintro ⟨i, hi⟩
      exact hμ_notMem j' (hi ▸ i.2)
    | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, hp₁, hp₂, add_zero]
    | mul_X p₁ a hp₁ =>
      simp only [embedStep, MvPolynomial.coe_eval₂Hom, map_mul,
        MvPolynomial.eval₂_X] at hp₁ ⊢
      rw [Derivation.leibniz, hp₁, smul_zero, add_zero, MvPolynomial.pderiv_X, Pi.single_apply,
        ite_eq_right_iff.mpr (fun heq ↦ by
          have ha : (⟨a.1, lt_of_lt_of_le a.isLt hk⟩ : Fin r) = j' := μ.injective heq
          have hval : a.1 = j'.1 := congrArg Fin.val ha
          omega), smul_zero]
  have hh_pderiv_zero : ∀ j j' : Fin r, j.1 < j'.1 →
      MvPolynomial.pderiv (μ j') (h j) = 0 := fun j j' hjj' ↦ by
    dsimp only [h]
    let Q₁ := (Q₀ j).map (embedStep j.1 (le_of_lt j.2))
    change MvPolynomial.pderiv (μ j')
      (Q₁.eval₂ (RingHom.id (MvPolynomial (Fin n) R₀)) (MvPolynomial.X (μ j))) = 0
    have hQsum : Q₁ = ∑ i ∈ Q₁.support, Polynomial.C (Q₁.coeff i) * Polynomial.X ^ i :=
      Q₁.as_sum_support_C_mul_X_pow
    conv_lhs =>
      rw [hQsum, ← Polynomial.coe_eval₂RingHom, map_sum, Polynomial.coe_eval₂RingHom]
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      RingHom.id_apply, Derivation.leibniz]
    have hc0 : MvPolynomial.pderiv (μ j') (Q₁.coeff i) = 0 := by
      dsimp only [Q₁]; rw [Polynomial.coeff_map]
      exact hembed_notMem_vars j.1 (le_of_lt j.2) j' (le_of_lt hjj') _
    have hX0 : MvPolynomial.pderiv (μ j')
        ((MvPolynomial.X (μ j) : MvPolynomial (Fin n) R₀) ^ i) = 0 := by
      rw [MvPolynomial.pderiv_pow,
        MvPolynomial.pderiv_X_of_ne (μ.injective.ne (Fin.ne_of_lt hjj')), mul_zero]
    rw [hc0, hX0, smul_zero, smul_zero, add_zero]
  have hh_pderiv_diag : ∀ j : Fin r, MvPolynomial.pderiv (μ j) (h j) ∉ P := fun j hmem ↦ by
    rw [← htoL_zero] at hmem
    dsimp only [h] at hmem
    let Q₁ := (Q₀ j).map (embedStep j.1 (le_of_lt j.2))
    have hQ₁_zero : ∀ i : ℕ, MvPolynomial.pderiv (μ j) (Q₁.coeff i) = 0 := fun i ↦ by
      dsimp only [Q₁]; rw [Polynomial.coeff_map]
      exact hembed_notMem_vars j.1 (le_of_lt j.2) j le_rfl _
    rw [pderiv_eval₂_poly_of_pderiv_eq_zero (μ j) Q₁ hQ₁_zero] at hmem
    dsimp only [Q₁] at hmem
    rw [Polynomial.hom_eval₂, RingHom.comp_id, Polynomial.derivative_map, Polynomial.eval₂_map,
      hembed_comp_toL j.1 (le_of_lt j.2), ← Polynomial.eval₂_map, ← Polynomial.derivative_map,
      hQ₀_eq j, Polynomial.derivative_C_mul, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_eq_eval_map (p := (q j).derivative), ← Polynomial.derivative_map,
      show Polynomial.map (MvPolynomial.aeval (fun a : Fin j.1 ↦
          α ⟨a.1, lt_of_lt_of_le a.isLt (le_of_lt j.2)⟩)).toRingHom (q j) =
        Polynomial.map (IntermediateField.adjoin K_S
          (Set.image α {a : Fin r | a.1 < j.1})).val.toRingHom
          (minpoly (IntermediateField.adjoin K_S
            (Set.image α {a : Fin r | a.1 < j.1})) (α j))
        from hq_map j,
      Polynomial.derivative_map, ← Polynomial.eval₂_eq_eval_map] at hmem
    have hden_ne : (K_S.subtype (ιS (denQ j))) ≠ 0 :=
      fun h0 ↦ hdenQ_ne j (K_S.subtype_injective h0)
    have hden_unit : ((MvPolynomial.aeval (fun a : Fin j.1 ↦
        α ⟨a.1, lt_of_lt_of_le a.isLt (le_of_lt j.2)⟩)).toRingHom
          (MvPolynomial.C (ιS (denQ j)))) ≠ 0 := by
      simpa using hden_ne
    let F_j := IntermediateField.adjoin K_S (Set.image α {a : Fin r | a.1 < j.1})
    have hderiv_ne : Polynomial.eval₂ (algebraMap F_j L) (α j)
        (minpoly F_j (α j)).derivative ≠ 0 := by
      have hsep : (minpoly F_j (α j)).Separable :=
        (minpoly.irreducible (hAlg j).isIntegral.tower_top).separable
      simpa only [Polynomial.aeval_def] using
        hsep.aeval_derivative_ne_zero (minpoly.aeval F_j (α j))
    exact mul_ne_zero hden_unit hderiv_ne hmem
  let splitEquiv : Fin n ≃ S ⊕ Fin r :=
    { toFun := fun i ↦ if hi : i ∈ S then Sum.inl ⟨i, hi⟩
        else Sum.inr (Classical.choose (hS_compl i hi))
      invFun := fun s ↦ match s with
        | Sum.inl i => i.1
        | Sum.inr j => μ j
      left_inv := fun i ↦ by
        by_cases hi : i ∈ S
        · simp [hi]
        · simp [hi, Classical.choose_spec (hS_compl i hi)]
      right_inv := fun s ↦ by
        rcases s with i | j
        · simp [i.2]
        · simp only [hμ_notMem j, ↓reduceDIte]
          exact congrArg Sum.inr
            (μ.injective (Classical.choose_spec (hS_compl (μ j) (hμ_notMem j)))) }
  let embedR : MvPolynomial (Fin r) (MvPolynomial S R₀) →+* MvPolynomial (Fin n) R₀ :=
    embedStep r le_rfl
  let projR : MvPolynomial (Fin n) R₀ →+* MvPolynomial (Fin r) (MvPolynomial S R₀) :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
      (fun i ↦ match splitEquiv i with
        | Sum.inl s => MvPolynomial.C (MvPolynomial.X s)
        | Sum.inr j => MvPolynomial.X j)
  have hembed_proj : embedR.comp projR = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [embedR, projR, embedStep]
    · intro i
      simp only [RingHom.comp_apply]
      cases hsp : splitEquiv i with
      | inl s =>
        have hi : i = s.1 := (splitEquiv.left_inv i).symm.trans (congrArg splitEquiv.symm hsp)
        dsimp only [projR]
        simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
        rw [hsp, hi]
        simp [embedR, embedStep]
      | inr j =>
        have hi : i = μ j := (splitEquiv.left_inv i).symm.trans (congrArg splitEquiv.symm hsp)
        dsimp only [projR]
        simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
        rw [hsp, hi]
        simp [embedR, embedStep]
  let H_in (a : Fin r) : MvPolynomial (Fin r) K_S :=
    let inj : Fin (a.1 + 1) → Fin r :=
      fun b ↦ ⟨b.1, lt_of_lt_of_le b.isLt (Nat.succ_le_of_lt a.isLt)⟩
    MvPolynomial.rename inj
      ((q a).eval₂ (MvPolynomial.rename Fin.castSucc).toRingHom (MvPolynomial.X (Fin.last a.1)))
  have hH_in_proj : ∀ a : Fin r,
      MvPolynomial.map ιS (projR (h a)) = MvPolynomial.C (ιS (denQ a)) * H_in a := fun a ↦ by
    have hcomp_inj : projR.comp (embedStep a.1 (le_of_lt a.2)) = (MvPolynomial.rename
        (fun b : Fin a.1 ↦ (⟨b.1, lt_trans b.isLt a.2⟩ : Fin r))).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro u
        simp only [RingHom.comp_apply, embedStep, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_C]
        induction u using MvPolynomial.induction_on with
        | C c => simp [projR]
        | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
        | mul_X p s hp =>
          rw [map_mul, map_mul, MvPolynomial.rename_X, hp]
          simp only [projR, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
          have hsp : splitEquiv s.1 = Sum.inl s := by simp [splitEquiv, s.2]
          rw [hsp]
          exact (map_mul MvPolynomial.C p (MvPolynomial.X s)).symm
      · intro b
        simp only [RingHom.comp_apply, embedStep, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.rename_X, projR]
        have hsp : splitEquiv (μ ⟨b.1, lt_of_lt_of_le b.isLt (le_of_lt a.2)⟩) =
            Sum.inr ⟨b.1, lt_trans b.isLt a.2⟩ :=
          splitEquiv.apply_symm_apply (Sum.inr ⟨b.1, lt_trans b.isLt a.2⟩)
        rw [hsp]
    have hproj_X : projR (MvPolynomial.X (μ a)) = MvPolynomial.X a := by
      have hsp : splitEquiv (μ a) = Sum.inr a :=
        splitEquiv.apply_symm_apply (Sum.inr a)
      simp [projR, hsp]
    dsimp only [h, H_in]
    rw [Polynomial.hom_eval₂, RingHom.comp_id, Polynomial.eval₂_map, hcomp_inj, hproj_X,
      Polynomial.hom_eval₂, MvPolynomial.map_X]
    let renA : MvPolynomial (Fin a.1) (MvPolynomial S R₀) →+*
        MvPolynomial (Fin r) (MvPolynomial S R₀) :=
      (MvPolynomial.rename (fun b : Fin a.1 ↦ (⟨b.1, lt_trans b.isLt a.2⟩ : Fin r))).toRingHom
    let renB : MvPolynomial (Fin (a.1 + 1)) K_S →+* MvPolynomial (Fin r) K_S :=
      (MvPolynomial.rename (fun b : Fin (a.1 + 1) ↦
        (⟨b.1, lt_of_lt_of_le b.isLt (Nat.succ_le_of_lt a.isLt)⟩ : Fin r))).toRingHom
    have hcomm : (MvPolynomial.map ιS).comp renA =
        (renB.comp (MvPolynomial.rename Fin.castSucc).toRingHom).comp
          (MvPolynomial.map ιS) := by
      apply MvPolynomial.ringHom_ext
      · intro u; simp [renA, renB]
      · intro b; simp [renA, renB, Fin.castSucc]
    rw [show (Q₀ a).eval₂ ((MvPolynomial.map ιS).comp renA) (MvPolynomial.X a) =
        ((Q₀ a).map (MvPolynomial.map ιS)).eval₂
          (renB.comp (MvPolynomial.rename Fin.castSucc).toRingHom)
          (renB (MvPolynomial.X (Fin.last a.1))) from by
        rw [hcomm, ← Polynomial.eval₂_map]; congr 1; simp [renB, Fin.last],
      ← Polynomial.hom_eval₂, hQ₀_eq a, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    simp only [map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_C, renB]
  have hgen_mul : ∀ g ∈ P, ∃ s_g : MvPolynomial S R₀,
      ιS s_g ≠ 0 ∧ (MvPolynomial.rename Subtype.val s_g) * g ∈ Ideal.span (Set.range h) := by
    intro g hg
    have hev_g : (MvPolynomial.aeval fun a : Fin r ↦ α ⟨a.1, lt_of_lt_of_le a.isLt le_rfl⟩)
        (MvPolynomial.map ιS (projR g)) = 0 := by
      change (MvPolynomial.aeval
          fun a : Fin r ↦ α ⟨a.1, lt_of_lt_of_le a.isLt le_rfl⟩).toRingHom
        (MvPolynomial.map ιS (projR g)) = 0
      rw [← RingHom.comp_apply, ← hembed_comp_toL r le_rfl, RingHom.comp_apply,
        show embedStep r le_rfl (projR g) = g from by
          change (embedR.comp projR) g = g; rw [hembed_proj]; rfl,
        htoL_zero]
      exact hg
    have hmem_span := hH_ideal r le_rfl (MvPolynomial.map ιS (projR g)) hev_g
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hmem_span
    choose v_c c₀ hv_c hc₀ using fun a : Fin r ↦
      clearDenom_mvPolynomial ιS hιS_surj (c a)
    let V : MvPolynomial S R₀ := (∏ a : Fin r, v_c a) * (∏ a : Fin r, denQ a)
    have hV_ne : ιS V ≠ 0 := by
      dsimp only [V]
      rw [map_mul, map_prod, map_prod]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ ↦ hv_c a)
        (Finset.prod_ne_zero_iff.mpr fun a _ ↦ hdenQ_ne a)
    let c₁ : Fin r → MvPolynomial (Fin r) (MvPolynomial S R₀) := fun a ↦
      MvPolynomial.C ((∏ b ∈ Finset.univ.erase a, v_c b) *
        (∏ b ∈ Finset.univ.erase a, denQ b)) * c₀ a
    have hmap_eq : MvPolynomial.map ιS (MvPolynomial.C V * projR g) =
        MvPolynomial.map ιS (∑ a : Fin r, c₁ a * projR (h a)) := by
      rw [map_mul, MvPolynomial.map_C, ← hc, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [smul_eq_mul]
      change MvPolynomial.C (ιS V) * (c a * H_in a) =
        (MvPolynomial.map ιS) (c₁ a * projR (h a))
      rw [map_mul (MvPolynomial.map ιS), hH_in_proj a]
      dsimp only [c₁]
      rw [map_mul (MvPolynomial.map ιS), MvPolynomial.map_C, hc₀ a]
      dsimp only [V]
      simp only [map_mul, map_prod]
      rw [← Finset.mul_prod_erase Finset.univ (fun b ↦ MvPolynomial.C (ιS (v_c b)))
          (Finset.mem_univ a),
        ← Finset.mul_prod_erase Finset.univ (fun b ↦ MvPolynomial.C (ιS (denQ b)))
          (Finset.mem_univ a)]
      ring
    have hproj_eq : MvPolynomial.C V * projR g = ∑ a : Fin r, c₁ a * projR (h a) :=
      (MvPolynomial.map_injective ιS hιS_inj) hmap_eq
    have happly := congrArg embedR hproj_eq
    rw [map_mul,
      show embedR (MvPolynomial.C V) = MvPolynomial.rename Subtype.val V from
        MvPolynomial.eval₂_C _ _ V,
      show embedR (projR g) = g from by
        change (embedR.comp projR) g = g; rw [hembed_proj]; rfl,
      map_sum] at happly
    refine ⟨V, hV_ne, ?_⟩
    rw [happly]
    refine Ideal.sum_mem _ fun a _ ↦ ?_
    rw [map_mul, show embedR (projR (h a)) = h a from by
      change (embedR.comp projR) (h a) = h a; rw [hembed_proj]; rfl]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a, rfl⟩)
  have hP_fg : P.FG := IsNoetherian.noetherian P
  obtain ⟨G, hG⟩ := hP_fg
  choose s_g hs_g_ne hs_g_mem using fun g : G ↦ hgen_mul g.1 (hG ▸ Ideal.subset_span g.2)
  let s_S : MvPolynomial S R₀ := ∏ g : G, s_g g
  have hs_S_ne : ιS s_S ≠ 0 := by
    dsimp only [s_S]; rw [map_prod, Finset.prod_ne_zero_iff]; exact fun g _ ↦ hs_g_ne g
  let s : MvPolynomial (Fin n) R₀ := MvPolynomial.rename Subtype.val s_S
  refine ⟨r, μ, h, s, hh_mem, hh_pderiv_zero, hh_pderiv_diag, ?_, ?_⟩
  · rw [← htoL_zero]
    intro h0
    exact hs_S_ne (Subtype.ext ((hιS_val s_S).trans h0))
  · intro g hg
    rw [← hG] at hg
    refine Submodule.span_induction ?_ (by rw [mul_zero]; exact Ideal.zero_mem _)
      (fun a b _ _ ha hb ↦ by rw [mul_add]; exact Ideal.add_mem _ ha hb)
      (fun c a _ ha ↦ by rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ ha) hg
    intro g₀ hg₀
    let g_idx : G := ⟨g₀, hg₀⟩
    have hs_dvd : MvPolynomial.rename Subtype.val (s_g g_idx) ∣ s :=
      map_dvd (MvPolynomial.rename Subtype.val)
        (Finset.dvd_prod_of_mem s_g (Finset.mem_univ g_idx))
    obtain ⟨q_s, hqs⟩ := hs_dvd
    rw [hqs, mul_assoc, mul_left_comm]
    exact Ideal.mul_mem_left _ q_s (hs_g_mem g_idx)

end JacobianReduction

end BigCohenMacaulay

