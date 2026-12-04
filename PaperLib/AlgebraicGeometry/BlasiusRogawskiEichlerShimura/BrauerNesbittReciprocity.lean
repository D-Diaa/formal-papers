module

public import PaperLib.AlgebraicGeometry.BlasiusRogawskiEichlerShimura.EichlerShimuraCongruence
public import TauCeti.LinearAlgebra.Charpoly.Dual
public import TauCeti.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.Continuous.Character
public import TauCeti.RepresentationTheory.Continuous.Intertwining
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Character.Charpoly

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.FieldTheory.Minpoly.Field
import TauCeti.RepresentationTheory.Character.Pow

/-!
# Dual Eichler–Shimura Reciprocity and Topological Brauer–Nesbitt Reconstruction

Building on `EichlerShimuraCongruence`, this module proves contragredient / conjugate-twist
reciprocity and dense-locus topological Brauer–Nesbitt reconstruction for representations
satisfying Eichler–Shimura congruence relations:

1. **Dual / conjugate operator reciprocity**: contragredient characteristic polynomial reciprocity
   (`charpoly_smul_dualMap_symm_eq_dualEichlerShimuraPoly`) and Galois-conjugate character-twist
   reciprocity (`charpoly_equiv_dual_charTwist_eq_dualEichlerShimuraPoly`).
2. **Topological Brauer–Nesbitt reconstruction on dense subsets**: trace, rank, and characteristic
   polynomial recovery from reversed characteristic polynomials
   (`trace_eq_of_projectiveCharpolyRev_eq`, `finrank_eq_of_projectiveCharpolyRev_eq`,
   `charpoly_eq_of_projectiveCharpolyRev_eq`), and dense-locus Brauer–Nesbitt reconstruction for
   continuous semisimple representations (`nonempty_equiv_of_projectiveCharpolyRev_eqOn_dense`,
   `nonempty_equiv_of_eichlerShimura_eqOn_dense`).
3. **Non-vacuity & sharpness witnesses**: explicit `GL_2`-type rational witnesses for Kottwitz
   equivalence, dual reciprocity, and Brauer–Nesbitt equivalence
   (`exists_eichlerShimura_brauerNesbitt_witness`), and a non-semisimple shear obstruction
   (`exists_nonSemisimple_eichlerShimura_obstruction_witness`).

All declarations are proved unconditionally from standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Finset Polynomial

namespace AlgebraicGeometry.EichlerShimura

section DualReciprocity

private lemma matrix_charpoly_smul_of_ne_zero {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] {c : K} (hc : c ≠ 0) (A : Matrix ι ι K) :
    (c • A).charpoly =
      Polynomial.C c ^ Fintype.card ι * A.charpoly.comp (Polynomial.C c⁻¹ * Polynomial.X) := by
  let σ : K[X] →+* K[X] := Polynomial.compRingHom (Polynomial.C c⁻¹ * Polynomial.X)
  have hmat : (c • A).charmatrix = Polynomial.C c • (A.charmatrix.map σ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.smul_apply, Matrix.charmatrix_apply_eq, Matrix.smul_apply, smul_eq_mul,
        Matrix.map_apply, Matrix.charmatrix_apply_eq]
      simp only [σ, Polynomial.coe_compRingHom, Polynomial.sub_comp, Polynomial.X_comp,
        Polynomial.C_comp, smul_eq_mul, mul_sub]
      rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hc, map_one, one_mul,
        ← Polynomial.C_mul]
    · simp [σ, Matrix.charmatrix_apply_ne _ _ _ hij, mul_neg]
  rw [Matrix.charpoly, hmat, Matrix.det_smul,
    show (A.charmatrix.map ⇑σ).det = σ A.charmatrix.det from (RingHom.map_det σ A.charmatrix).symm]
  rfl

private lemma matrix_eval_zero_charpoly {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) :
    A.charpoly.eval 0 = (-1 : R) ^ Fintype.card ι * A.det := by
  have hev : A.charpoly.eval 0 = (A.charmatrix.map (Polynomial.evalRingHom 0)).det := by
    rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    rfl
  have hmat : A.charmatrix.map (Polynomial.evalRingHom 0) = -A := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hev, hmat, Matrix.det_neg]

private lemma eval_zero_prod_X_sub_C {R : Type*} [CommRing R] (s : Multiset R) :
    (s.map fun r : R ↦ Polynomial.X - Polynomial.C r).prod.eval 0 =
      (s.map fun r : R ↦ -r).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons r t ih => simp [Polynomial.eval_mul, ih]

private lemma reverse_prod_X_sub_C {K : Type*} [Field K] (s : Multiset K)
    (hs : ∀ r ∈ s, r ≠ 0) :
    (s.map fun r ↦ Polynomial.X - Polynomial.C r).prod.reverse =
      Polynomial.C (s.map fun r ↦ -r).prod *
        (s.map fun r ↦ Polynomial.X - Polynomial.C r⁻¹).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [Polynomial.reverse]
  | @cons r t ih =>
    have hr : r ≠ 0 := hs r (Multiset.mem_cons_self r t)
    have ht : ∀ y ∈ t, y ≠ 0 := fun y hy ↦ hs y (Multiset.mem_cons_of_mem hy)
    have h1 : (Polynomial.X - Polynomial.C r).reverse =
        Polynomial.C (-r) * (Polynomial.X - Polynomial.C r⁻¹) := by
      rw [Polynomial.reverse, Polynomial.natDegree_X_sub_C]
      simp only [Polynomial.reflect_sub, Polynomial.reflect_one_X, Polynomial.reflect_C, pow_one,
        Polynomial.C_neg, neg_mul, mul_sub]
      rw [sub_neg_eq_add, ← Polynomial.C_mul, mul_inv_cancel₀ hr, map_one]
      ring
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.reverse_mul_of_domain, h1, ih ht,
      Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      Polynomial.C_mul]
    ring

private lemma prod_X_sub_C_comp_inv_smul {K : Type*} [Field K] {c : K} (hc : c ≠ 0)
    (s : Multiset K) :
    Polynomial.C c ^ s.card *
        (s.map fun r ↦ Polynomial.X - Polynomial.C r).prod.comp
          (Polynomial.C c⁻¹ * Polynomial.X) =
      (s.map fun r ↦ Polynomial.X - Polynomial.C (c * r)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons r t ih =>
    have h1 : Polynomial.C c *
        (Polynomial.X - Polynomial.C r).comp (Polynomial.C c⁻¹ * Polynomial.X) =
        Polynomial.X - Polynomial.C (c * r) := by
      simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, mul_sub, ← mul_assoc,
        ← Polynomial.C_mul, mul_inv_cancel₀ hc, map_one, one_mul]
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, Polynomial.mul_comp,
      Multiset.map_cons, Multiset.prod_cons]
    calc Polynomial.C c * Polynomial.C c ^ t.card *
          ((Polynomial.X - Polynomial.C r).comp (Polynomial.C c⁻¹ * Polynomial.X) *
            (t.map fun y ↦ Polynomial.X - Polynomial.C y).prod.comp
              (Polynomial.C c⁻¹ * Polynomial.X))
        = (Polynomial.C c *
            (Polynomial.X - Polynomial.C r).comp (Polynomial.C c⁻¹ * Polynomial.X)) *
          (Polynomial.C c ^ t.card *
            (t.map fun y ↦ Polynomial.X - Polynomial.C y).prod.comp
              (Polynomial.C c⁻¹ * Polynomial.X)) := by ring
      _ = (Polynomial.X - Polynomial.C (c * r)) *
            (t.map fun y ↦ Polynomial.X - Polynomial.C (c * y)).prod := by rw [h1, ih]

private lemma dualMap_smul_eq {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (c : K) (f : Module.End K V) : c • f.dualMap = (c • f).dualMap := by
  ext ψ v; simp [LinearMap.dualMap_apply]

private lemma trace_dualMap_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V) :
    LinearMap.trace K (Module.Dual K V) f.dualMap = LinearMap.trace K V f := by
  have hrev : f.dualMap.projectiveCharpolyRev = f.projectiveCharpolyRev := by
    rw [LinearMap.projectiveCharpolyRev_eq_reverse_charpoly,
      LinearMap.projectiveCharpolyRev_eq_reverse_charpoly, LinearMap.charpoly_dualMap]
  have hc := congrArg (fun p : K[X] ↦ p.coeff 1) hrev
  simp only [LinearMap.coeff_projectiveCharpolyRev_one, LinearMap.projectiveTrace_eq_trace] at hc
  exact neg_inj.mp hc

private lemma satake_root_ne_zero_of_linearEquiv {A K V : Type*} [CommRing A] [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (φ : A →+* K) (n m : ℕ)
    (hm : m ≠ 0) (sqrtQ : A) (x : Fin n → Aˣ) (T : ℕ → A)
    (hT : ∀ j ≤ n, T j = sqrtQ ^ (j * (n - j)) *
      (Finset.univ.val.map fun i : Fin n ↦ (x i : A)).esymm j)
    (F : V ≃ₗ[K] V)
    (hF : F.toLinearMap.charpoly = ((eichlerShimuraPoly n (sqrtQ ^ 2) T).map φ) ^ m)
    (i : Fin n) : φ (sqrtQ ^ (n - 1) * (x i : A)) ≠ 0 := by
  intro hi
  have hdvd : Polynomial.X - Polynomial.C (0 : K) ∣ F.toLinearMap.charpoly := by
    rw [hF, map_evalSatake_eichlerShimuraPoly φ n sqrtQ (fun j ↦ (x j : A)) T hT]
    have h1 : Polynomial.X - Polynomial.C (0 : K) ∣
        ∏ j : Fin n, (Polynomial.X - Polynomial.C (φ (sqrtQ ^ (n - 1) * (x j : A)))) := by
      have hdiv := Finset.dvd_prod_of_mem
        (fun j : Fin n ↦ Polynomial.X - Polynomial.C (φ (sqrtQ ^ (n - 1) * (x j : A))))
        (Finset.mem_univ i)
      rwa [hi] at hdiv
    exact h1.trans (dvd_pow_self _ hm)
  have heig0 : Module.End.HasEigenvalue F.toLinearMap 0 :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly F.toLinearMap 0).mpr
      (Polynomial.dvd_iff_isRoot.mp hdvd)
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff] at heig0
  obtain ⟨v, hv_mem, hv_ne⟩ := heig0
  exact hv_ne (F.injective (by simpa using Module.End.mem_eigenspace_iff.mp hv_mem))

private lemma satake_dual_root_eq {A K : Type*} [CommRing A] [Field K] (φ : A →+* K) (n : ℕ)
    (sqrtQ : A) (x : Fin n → Aˣ) {qK : K} (hqK : qK = φ (sqrtQ ^ 2)) (i : Fin n)
    (hne : φ (sqrtQ ^ (n - 1) * (x i : A)) ≠ 0) :
    φ (sqrtQ ^ (n - 1)) ≠ 0 ∧ qK ^ (n - 1) = φ (sqrtQ ^ (n - 1)) ^ 2 ∧
      qK ^ (n - 1) * (φ (sqrtQ ^ (n - 1) * (x i : A)))⁻¹ =
        φ (sqrtQ ^ (n - 1) * (((x i)⁻¹ : Aˣ) : A)) := by
  have hsqrt_ne : φ (sqrtQ ^ (n - 1)) ≠ 0 := by
    rw [map_mul] at hne; exact left_ne_zero_of_mul hne
  have hc_eq : qK ^ (n - 1) = φ (sqrtQ ^ (n - 1)) ^ 2 := by
    rw [hqK, map_pow, ← pow_mul, mul_comm 2 (n - 1), pow_mul, ← map_pow]
  have hxi_inv : (φ (x i : A))⁻¹ = φ (((x i)⁻¹ : Aˣ) : A) :=
    inv_eq_of_mul_eq_one_right (by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one])
  refine ⟨hsqrt_ne, hc_eq, ?_⟩
  rw [hc_eq, map_mul, map_mul, mul_inv, ← hxi_inv, pow_two]
  calc (φ (sqrtQ ^ (n - 1)) * φ (sqrtQ ^ (n - 1))) *
        ((φ (sqrtQ ^ (n - 1)))⁻¹ * (φ (x i : A))⁻¹)
      = (φ (sqrtQ ^ (n - 1)) * (φ (sqrtQ ^ (n - 1)))⁻¹) *
          (φ (sqrtQ ^ (n - 1)) * (φ (x i : A))⁻¹) := by ring
    _ = φ (sqrtQ ^ (n - 1)) * (φ (x i : A))⁻¹ := by
          rw [mul_inv_cancel₀ hsqrt_ne, one_mul]

/-- **Contragredient / Tate-twist reciprocity for Eichler–Shimura characteristic polynomials**:
if `F : V ≃ₗ[K] V` has characteristic polynomial `((eichlerShimuraPoly n (sqrtQ ^ 2) T).map φ) ^ m`,
then `qK ^ (n - 1) • F.symm.toLinearMap.dualMap` (with `qK = φ (sqrtQ ^ 2)`) has characteristic
polynomial `((dualEichlerShimuraPoly n (sqrtQ ^ 2) TtopInv T).map φ) ^ m`, and every eigenvalue of
`qK ^ (n - 1) • F.symm.toLinearMap.dualMap` is `qK ^ (n - 1) * β⁻¹` for an eigenvalue `β` of
`F.toLinearMap`. -/
theorem charpoly_smul_dualMap_symm_eq_dualEichlerShimuraPoly {A K V : Type*} [CommRing A] [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (φ : A →+* K) (n m : ℕ)
    (sqrtQ : A) (x : Fin n → Aˣ) (T : ℕ → A) (TtopInv : A)
    (hTop : TtopInv = ∏ i : Fin n, (((x i)⁻¹ : Aˣ) : A))
    (hT : ∀ j ≤ n, T j = sqrtQ ^ (j * (n - j)) *
      (Finset.univ.val.map fun i : Fin n ↦ (x i : A)).esymm j)
    (F : V ≃ₗ[K] V) (qK : K) (hqK : qK = φ (sqrtQ ^ 2))
    (hF : F.toLinearMap.charpoly = ((eichlerShimuraPoly n (sqrtQ ^ 2) T).map φ) ^ m) :
    (qK ^ (n - 1) • F.symm.toLinearMap.dualMap).charpoly =
        ((dualEichlerShimuraPoly n (sqrtQ ^ 2) TtopInv T).map φ) ^ m ∧
      ∀ μ : K, Module.End.HasEigenvalue (qK ^ (n - 1) • F.symm.toLinearMap.dualMap) μ →
        ∃ β : K, Module.End.HasEigenvalue F.toLinearMap β ∧ μ = qK ^ (n - 1) * β⁻¹ := by
  let β : Fin n → K := fun i ↦ φ (sqrtQ ^ (n - 1) * (x i : A))
  let γ : Fin n → K := fun i ↦ φ (sqrtQ ^ (n - 1) * (((x i)⁻¹ : Aˣ) : A))
  let H : K[X] := (eichlerShimuraPoly n (sqrtQ ^ 2) T).map φ
  let Hdual : K[X] := (dualEichlerShimuraPoly n (sqrtQ ^ 2) TtopInv T).map φ
  have hH_prod : H = ∏ i : Fin n, (Polynomial.X - Polynomial.C (β i)) :=
    map_evalSatake_eichlerShimuraPoly φ n sqrtQ (fun i ↦ (x i : A)) T hT
  have hHdual_prod : Hdual = ∏ i : Fin n, (Polynomial.X - Polynomial.C (γ i)) := by
    dsimp only [Hdual]
    rw [evalSatake_dualEichlerShimuraPoly_of_units n sqrtQ x TtopInv T hTop hT,
      Polynomial.map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [γ]
  have hH_monic : H.Monic := by
    rw [hH_prod]
    exact Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hH_deg : H.natDegree = n := by
    rw [hH_prod, Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    simp
  have hfin : Module.finrank K V = m * n := by
    rw [← LinearMap.charpoly_natDegree F.toLinearMap, hF, hH_monic.natDegree_pow, hH_deg]
  have hchar : (qK ^ (n - 1) • F.symm.toLinearMap.dualMap).charpoly = Hdual ^ m := by
    by_cases hmn : m = 0 ∨ n = 0
    · have hfin0 : Module.finrank K V = 0 := by rcases hmn with rfl | rfl <;> simp [hfin]
      have hdegL : (qK ^ (n - 1) • F.symm.toLinearMap.dualMap).charpoly.natDegree = 0 := by
        rw [LinearMap.charpoly_natDegree, Subspace.dual_finrank_eq, hfin0]
      have hRHS : Hdual ^ m = 1 := by rcases hmn with rfl | rfl <;> simp [hHdual_prod]
      exact (Polynomial.eq_one_of_monic_natDegree_zero
        (LinearMap.charpoly_monic _) hdegL).trans hRHS.symm
    · push Not at hmn
      rcases hmn with ⟨hm_ne, hn_ne⟩
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hn_ne
      have hβ_ne : ∀ i : Fin n, β i ≠ 0 :=
        satake_root_ne_zero_of_linearEquiv φ n m hm_ne sqrtQ x T hT F hF
      obtain ⟨hsqrt_ne, hc_eq, _⟩ := satake_dual_root_eq φ n sqrtQ x hqK ⟨0, hn_pos⟩
        (hβ_ne ⟨0, hn_pos⟩)
      have hc_ne : qK ^ (n - 1) ≠ 0 := hc_eq ▸ pow_ne_zero 2 hsqrt_ne
      have hγ_eq : ∀ i : Fin n, qK ^ (n - 1) * (β i)⁻¹ = γ i := fun i ↦
        (satake_dual_root_eq φ n sqrtQ x hqK i (hβ_ne i)).2.2
      rw [dualMap_smul_eq, LinearMap.charpoly_dualMap]
      let b := Module.Free.chooseBasis K V
      let M := LinearMap.toMatrix b b F.toLinearMap
      let M' := LinearMap.toMatrix b b F.symm.toLinearMap
      have hMM' : M * M' = 1 := by
        rw [← LinearMap.toMatrix_comp b b b F.toLinearMap F.symm.toLinearMap,
          show F.toLinearMap ∘ₗ F.symm.toLinearMap = LinearMap.id from by ext v; simp,
          LinearMap.toMatrix_id]
      have hM'M : M' * M = 1 := by
        rw [← LinearMap.toMatrix_comp b b b F.symm.toLinearMap F.toLinearMap,
          show F.symm.toLinearMap ∘ₗ F.toLinearMap = LinearMap.id from by ext v; simp,
          LinearMap.toMatrix_id]
      have hM_unit : IsUnit M := ⟨⟨M, M', hMM', hM'M⟩, rfl⟩
      have hcard : Fintype.card (Module.Free.ChooseBasisIndex K V) = m * n := by
        rw [← Module.finrank_eq_card_chooseBasisIndex, hfin]
      let s : Multiset K := m • (Finset.univ.val.map β)
      have hs_card : s.card = Fintype.card (Module.Free.ChooseBasisIndex K V) := by simp [s, hcard]
      have hs_ne : ∀ r ∈ s, r ≠ 0 := fun r hr ↦ by
        obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_nsmul.mp hr).2
        exact hβ_ne i
      have hM_char : M.charpoly = (s.map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
        rw [LinearMap.charpoly_toMatrix, hF]
        change H ^ m = _
        rw [hH_prod, Finset.prod_eq_multiset_prod]
        simp [s, Multiset.map_nsmul, Multiset.prod_nsmul, Function.comp_def]
      have hM_det :
          (-1 : K) ^ Fintype.card (Module.Free.ChooseBasisIndex K V) * M.det =
            (s.map fun r ↦ -r).prod := by
        rw [← matrix_eval_zero_charpoly M, hM_char, eval_zero_prod_X_sub_C]
      have hM_det_ne :
          (-1 : K) ^ Fintype.card (Module.Free.ChooseBasisIndex K V) * M.det ≠ 0 := by
        rw [hM_det]
        exact Multiset.prod_ne_zero fun h0 ↦ by
          obtain ⟨r, hr, hr0⟩ := Multiset.mem_map.mp h0
          exact hs_ne r hr (neg_eq_zero.mp hr0)
      have hMinv_char : M⁻¹.charpoly = (s.map fun r ↦ Polynomial.X - Polynomial.C r⁻¹).prod := by
        rw [Matrix.charpoly_inv M hM_unit, Ring.inverse_eq_inv, ← Matrix.reverse_charpoly,
          hM_char, reverse_prod_X_sub_C s hs_ne, ← mul_assoc]
        have hC :
            ((-1 : K[X]) ^ Fintype.card (Module.Free.ChooseBasisIndex K V) * Polynomial.C M.det⁻¹) *
              Polynomial.C (s.map fun r ↦ -r).prod = 1 := by
          rw [show (-1 : K[X]) ^ Fintype.card (Module.Free.ChooseBasisIndex K V) =
              Polynomial.C ((-1 : K) ^ Fintype.card (Module.Free.ChooseBasisIndex K V)) by simp,
            ← Polynomial.C_mul, ← Polynomial.C_mul, ← hM_det]
          have hdet_ne : M.det ≠ 0 := fun h ↦ by simp [h] at hM_det_ne
          have hsq :
              (-1 : K) ^ Fintype.card (Module.Free.ChooseBasisIndex K V) *
                (-1 : K) ^ Fintype.card (Module.Free.ChooseBasisIndex K V) = 1 := by
            rw [← pow_add, ← two_mul, (even_two.mul_right _).neg_one_pow]
          rw [show (-1 : K) ^ Fintype.card (Module.Free.ChooseBasisIndex K V) * M.det⁻¹ *
              ((-1 : K) ^ Fintype.card (Module.Free.ChooseBasisIndex K V) * M.det) =
            ((-1 : K) ^ Fintype.card (Module.Free.ChooseBasisIndex K V) *
              (-1 : K) ^ Fintype.card (Module.Free.ChooseBasisIndex K V)) *
              (M.det⁻¹ * M.det) by ring,
            hsq, inv_mul_cancel₀ hdet_ne, mul_one, map_one]
        rw [hC, one_mul]
      rw [← LinearMap.charpoly_toMatrix _ b, map_smul]
      change (qK ^ (n - 1) • M').charpoly = Hdual ^ m
      have hMinv_map : (s.map fun r ↦ Polynomial.X - Polynomial.C r⁻¹) =
          (s.map Inv.inv).map fun r ↦ Polynomial.X - Polynomial.C r := by
        rw [Multiset.map_map]; rfl
      rw [← Matrix.inv_eq_right_inv hMM', matrix_charpoly_smul_of_ne_zero hc_ne M⁻¹,
        hMinv_char, hMinv_map, ← hs_card, ← Multiset.card_map Inv.inv s,
        prod_X_sub_C_comp_inv_smul hc_ne, Multiset.map_map]
      have hmap_s :
          s.map ((fun r ↦ Polynomial.X - Polynomial.C (qK ^ (n - 1) * r)) ∘ Inv.inv) =
            m • (Finset.univ.val.map fun i : Fin n ↦ Polynomial.X - Polynomial.C (γ i)) := by
        simp only [Function.comp_def, s, Multiset.map_nsmul, Multiset.map_map, hγ_eq]
      rw [hmap_s, Multiset.prod_nsmul, hHdual_prod, Finset.prod_eq_multiset_prod]
  refine ⟨hchar, fun μ hμ ↦ ?_⟩
  have hm_ne : m ≠ 0 := by
    intro hm0; subst hm0
    have hfin0 : Module.finrank K V = 0 := by simp [hfin]
    have hfin_dual : Module.finrank K (Module.Dual K V) = 0 := by
      rw [Subspace.dual_finrank_eq, hfin0]
    have _ : Subsingleton (Module.Dual K V) := Module.finrank_zero_iff.mp hfin_dual
    exact Module.End.hasEigenvalue_iff.mp hμ (Subsingleton.elim _ ⊥)
  have hroot : (Hdual ^ m).IsRoot μ :=
    hchar ▸ (Module.End.hasEigenvalue_iff_isRoot_charpoly _ μ).mp hμ
  have hroot_H : Hdual.eval μ = 0 :=
    (pow_eq_zero_iff hm_ne).mp (by simpa [Polynomial.IsRoot.def] using hroot)
  rw [hHdual_prod, Polynomial.eval_prod] at hroot_H
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hroot_H
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
  have hβ_ne := satake_root_ne_zero_of_linearEquiv φ n m hm_ne sqrtQ x T hT F hF i
  have hγ_eq := (satake_dual_root_eq φ n sqrtQ x hqK i hβ_ne).2.2
  refine ⟨β i, (Module.End.hasEigenvalue_iff_isRoot_charpoly F.toLinearMap (β i)).mpr ?_,
    hi.trans hγ_eq.symm⟩
  rw [hF]
  change (H ^ m).IsRoot (β i)
  rw [hH_prod, Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_prod]
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp)]
  exact zero_pow hm_ne

private lemma equiv_charpoly_eq {K G V W : Type*} [Field K] [Monoid G] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {ρ : Representation K G V} {σ : Representation K G W} (e : ρ.Equiv σ) (g : G) :
    (ρ g).charpoly = (σ g).charpoly := by
  have hconj : e.toLinearEquiv.conj (ρ g) = σ g := by
    apply LinearMap.ext
    intro x
    rw [LinearEquiv.conj_apply_apply]
    change e.toLinearEquiv ((ρ g) (e.toLinearEquiv.symm x)) = (σ g) x
    exact (LinearMap.congr_fun (e.isIntertwining' g) (e.toLinearEquiv.symm x)).trans
      (congrArg (σ g) (e.toLinearEquiv.apply_symm_apply x))
  rw [← hconj, LinearEquiv.charpoly_conj]

/-- **Conjugate character-twist reciprocity**: if `ρ_c` is equivalent to `ρ.dual.charTwist ψ`,
then at every group element `g` we have `(ρ_c g).charpoly = ((ψ g : K) • (ρ g⁻¹).dualMap).charpoly`,
`ρ_c.character g = (ψ g : K) * ρ.character g⁻¹`, and whenever `(ρ g).charpoly` matches the
Eichler–Shimura polynomial with `(ψ g : K) = (φ (sqrtQ ^ 2)) ^ (n - 1)`, `(ρ_c g).charpoly`
matches the dual Eichler–Shimura polynomial. -/
theorem charpoly_equiv_dual_charTwist_eq_dualEichlerShimuraPoly {A K G V W : Type*} [CommRing A]
    [Field K] [Group G] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] (ρ : Representation K G V)
    (ρ_c : Representation K G W) (ψ : G →* Kˣ)
    (heq : Nonempty (ρ_c.Equiv (ρ.dual.charTwist ψ))) :
    (∀ g : G, (ρ_c g).charpoly = ((ψ g : K) • (ρ g⁻¹).dualMap).charpoly) ∧
      (∀ g : G, ρ_c.character g = (ψ g : K) * ρ.character g⁻¹) ∧
      (∀ (g : G) (φ : A →+* K) (n m : ℕ) (sqrtQ : A) (x : Fin n → Aˣ) (T : ℕ → A)
        (TtopInv : A), TtopInv = ∏ i : Fin n, (((x i)⁻¹ : Aˣ) : A) →
        (∀ j ≤ n, T j = sqrtQ ^ (j * (n - j)) *
          (Finset.univ.val.map fun i : Fin n ↦ (x i : A)).esymm j) →
        (ρ g).charpoly = ((eichlerShimuraPoly n (sqrtQ ^ 2) T).map φ) ^ m →
        (ψ g : K) = (φ (sqrtQ ^ 2)) ^ (n - 1) →
        (ρ_c g).charpoly = ((dualEichlerShimuraPoly n (sqrtQ ^ 2) TtopInv T).map φ) ^ m) := by
  obtain ⟨e⟩ := heq
  have hcharpoly : ∀ g : G, (ρ_c g).charpoly = ((ψ g : K) • (ρ g⁻¹).dualMap).charpoly := by
    intro g
    rw [equiv_charpoly_eq e g, Representation.charTwist_apply, Representation.dual_apply]
    rfl
  have htrace : ∀ g : G, ρ_c.character g = (ψ g : K) * ρ.character g⁻¹ := by
    intro g
    have hconj : e.toLinearEquiv.conj (ρ_c g) = (ρ.dual.charTwist ψ) g := by
      apply LinearMap.ext
      intro x
      rw [LinearEquiv.conj_apply_apply]
      change e.toLinearEquiv ((ρ_c g) (e.toLinearEquiv.symm x)) = ((ρ.dual.charTwist ψ) g) x
      exact (LinearMap.congr_fun (e.isIntertwining' g) (e.toLinearEquiv.symm x)).trans
        (congrArg ((ρ.dual.charTwist ψ) g) (e.toLinearEquiv.apply_symm_apply x))
    have hch : ρ_c.character g = (ρ.dual.charTwist ψ).character g := by
      change LinearMap.trace K W (ρ_c g) = LinearMap.trace K _ ((ρ.dual.charTwist ψ) g)
      rw [← hconj, LinearMap.trace_conj']
    rw [hch, Representation.char_charTwist]
    congr 1
    change LinearMap.trace K (Module.Dual K V) (ρ.dual g) = LinearMap.trace K V (ρ g⁻¹)
    rw [Representation.dual_apply]
    exact trace_dualMap_eq (ρ g⁻¹)
  refine ⟨hcharpoly, htrace, fun g φ n m sqrtQ x T TtopInv hTop hT hρg hψ ↦ ?_⟩
  let F : V ≃ₗ[K] V :=
    { toLinearMap := ρ g
      invFun := ρ g⁻¹
      left_inv v := by
        change (ρ g⁻¹ * ρ g) v = v
        rw [← map_mul, inv_mul_cancel, map_one]; simp
      right_inv v := by
        change (ρ g * ρ g⁻¹) v = v
        rw [← map_mul, mul_inv_cancel, map_one]; simp }
  rw [hcharpoly g, hψ]
  exact (charpoly_smul_dualMap_symm_eq_dualEichlerShimuraPoly φ n m sqrtQ x T TtopInv hTop hT F
    (φ (sqrtQ ^ 2)) rfl hρg).1

end DualReciprocity

section TopologicalBrauerNesbitt

/-- Equal reversed characteristic polynomials imply equal traces on finite free modules. -/
theorem trace_eq_of_projectiveCharpolyRev_eq {R V₁ V₂ : Type*} [CommRing R] [AddCommGroup V₁]
    [Module R V₁] [Module.Finite R V₁] [Module.Free R V₁] [AddCommGroup V₂] [Module R V₂]
    [Module.Finite R V₂] [Module.Free R V₂] {f₁ : Module.End R V₁} {f₂ : Module.End R V₂}
    (h : f₁.projectiveCharpolyRev = f₂.projectiveCharpolyRev) :
    LinearMap.trace R V₁ f₁ = LinearMap.trace R V₂ f₂ := by
  have hc := congrArg (fun p : R[X] ↦ p.coeff 1) h
  simp only [LinearMap.coeff_projectiveCharpolyRev_one, LinearMap.projectiveTrace_eq_trace] at hc
  exact neg_inj.mp hc

/-- Equal reversed characteristic polynomials of invertible endomorphisms imply equal ranks. -/
theorem finrank_eq_of_projectiveCharpolyRev_eq {R V₁ V₂ : Type*} [CommRing R] [Nontrivial R]
    [AddCommGroup V₁] [Module R V₁] [Module.Finite R V₁] [Module.Free R V₁] [AddCommGroup V₂]
    [Module R V₂] [Module.Finite R V₂] [Module.Free R V₂] {f₁ : Module.End R V₁}
    {f₂ : Module.End R V₂} (hf₁ : IsUnit f₁) (hf₂ : IsUnit f₂)
    (h : f₁.projectiveCharpolyRev = f₂.projectiveCharpolyRev) :
    Module.finrank R V₁ = Module.finrank R V₂ := by
  rw [← LinearMap.natDegree_projectiveCharpolyRev_eq_finrank_of_isUnit hf₁,
    ← LinearMap.natDegree_projectiveCharpolyRev_eq_finrank_of_isUnit hf₂, h]

private lemma reverse_reverse_charpoly_of_isUnit {R V : Type*} [CommRing R] [Nontrivial R]
    [AddCommGroup V] [Module R V] [Module.Finite R V] [Module.Free R V]
    {f : Module.End R V} (hf : IsUnit f) :
    f.charpoly.reverse.reverse = f.charpoly := by
  let b := Module.Free.chooseBasis R V
  have hdet_unit : IsUnit f.det := (LinearMap.isUnit_iff_isUnit_det f).mp hf
  have hc0_unit : IsUnit (f.charpoly.coeff 0) := by
    rw [Polynomial.coeff_zero_eq_eval_zero, ← LinearMap.charpoly_toMatrix f b,
      matrix_eval_zero_charpoly, LinearMap.det_toMatrix]
    exact (isUnit_neg_one.pow _).mul hdet_unit
  have htrail : f.charpoly.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hc0_unit.ne_zero)
  have hdeg : f.charpoly.reverse.natDegree = f.charpoly.natDegree := by
    have h := f.charpoly.natDegree_eq_reverse_natDegree_add_natTrailingDegree
    omega
  conv_lhs => rw [Polynomial.reverse, hdeg]
  rw [Polynomial.reverse, Polynomial.reflect_reflect]

/-- Equal reversed characteristic polynomials of invertible endomorphisms imply equal
characteristic polynomials. -/
theorem charpoly_eq_of_projectiveCharpolyRev_eq {R V₁ V₂ : Type*} [CommRing R] [Nontrivial R]
    [AddCommGroup V₁] [Module R V₁] [Module.Finite R V₁] [Module.Free R V₁] [AddCommGroup V₂]
    [Module R V₂] [Module.Finite R V₂] [Module.Free R V₂] {f₁ : Module.End R V₁}
    {f₂ : Module.End R V₂} (hf₁ : IsUnit f₁) (hf₂ : IsUnit f₂)
    (h : f₁.projectiveCharpolyRev = f₂.projectiveCharpolyRev) :
    f₁.charpoly = f₂.charpoly := by
  rw [← reverse_reverse_charpoly_of_isUnit hf₁, ← reverse_reverse_charpoly_of_isUnit hf₂,
    ← LinearMap.projectiveCharpolyRev_eq_reverse_charpoly f₁,
    ← LinearMap.projectiveCharpolyRev_eq_reverse_charpoly f₂, h]

private lemma continuous_character_of_contRep {E G V : Type*} [NontriviallyNormedField E]
    [CompleteSpace E] [Monoid G] [TopologicalSpace G] [AddCommGroup V] [Module E V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul E V] [T2Space V]
    [FiniteDimensional E V] (π : ContRepresentation E G V) (hπ : Continuous π) :
    Continuous π.toRepresentation.character := by
  let b := Module.Free.chooseBasis E V
  have hfn : π.toRepresentation.character =
      fun g : G ↦ ∑ i, (b.equivFun.toContinuousLinearEquiv (π g (b i))) i := by
    funext g
    change LinearMap.trace E V (π g : V →ₗ[E] V) = _
    rw [LinearMap.trace_eq_matrix_trace E b, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    rfl
  rw [hfn]
  have hsum : ∀ s : Finset (Module.Free.ChooseBasisIndex E V),
      Continuous fun g : G ↦ ∑ i ∈ s, (b.equivFun.toContinuousLinearEquiv (π g (b i))) i := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have hcoord : Continuous fun g : G ↦ (π g) (b i) :=
        (continuous_eval_const (b i)).comp hπ
      exact ((continuous_apply i).comp
        (b.equivFun.toContinuousLinearEquiv.continuous.comp hcoord)).add ih
  exact hsum Finset.univ

/-- **Topological Brauer–Nesbitt reconstruction from reversed characteristic polynomials on a
dense subset**: two finite-dimensional Hausdorff continuous semisimple representations over a
complete nontrivially normed field of characteristic zero whose reversed characteristic polynomials
agree on a dense subset `D ⊆ G` are both algebraically and continuously equivalent. -/
theorem nonempty_equiv_of_projectiveCharpolyRev_eqOn_dense {E G V₁ V₂ : Type*}
    [NontriviallyNormedField E] [CompleteSpace E] [CharZero E] [Group G] [TopologicalSpace G]
    [AddCommGroup V₁] [Module E V₁] [TopologicalSpace V₁] [IsTopologicalAddGroup V₁]
    [ContinuousSMul E V₁] [T2Space V₁] [FiniteDimensional E V₁]
    [AddCommGroup V₂] [Module E V₂] [TopologicalSpace V₂] [IsTopologicalAddGroup V₂]
    [ContinuousSMul E V₂] [T2Space V₂] [FiniteDimensional E V₂]
    (π₁ : ContRepresentation E G V₁) (π₂ : ContRepresentation E G V₂)
    (hπ₁ : Continuous π₁) (hπ₂ : Continuous π₂)
    [π₁.toRepresentation.IsSemisimpleRepresentation]
    [π₂.toRepresentation.IsSemisimpleRepresentation]
    {D : Set G} (hD : Dense D)
    (heq : ∀ g ∈ D, (π₁ g : V₁ →ₗ[E] V₁).projectiveCharpolyRev =
      (π₂ g : V₂ →ₗ[E] V₂).projectiveCharpolyRev) :
    Nonempty (π₁.toRepresentation.Equiv π₂.toRepresentation) ∧ Nonempty (π₁.Equiv π₂) := by
  have hχ_eqOn : Set.EqOn π₁.toRepresentation.character π₂.toRepresentation.character D :=
    fun g hg ↦ trace_eq_of_projectiveCharpolyRev_eq (heq g hg)
  have hchar : π₁.toRepresentation.character = π₂.toRepresentation.character :=
    Continuous.ext_on hD (continuous_character_of_contRep π₁ hπ₁)
      (continuous_character_of_contRep π₂ hπ₂) hχ_eqOn
  have halg : Nonempty (π₁.toRepresentation.Equiv π₂.toRepresentation) :=
    Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation
      π₁.toRepresentation π₂.toRepresentation hchar
  exact ⟨halg, ContRepresentation.nonempty_equiv_iff.mpr halg⟩

/-- **Topological Brauer–Nesbitt reconstruction from Eichler–Shimura congruence polynomials on a
dense subset**: if two finite-dimensional Hausdorff continuous semisimple representations over a
complete nontrivially normed field of characteristic zero match the same Eichler–Shimura
characteristic polynomial power `((eichlerShimuraPoly (n g) (q g) (T g)).map φ) ^ (m g)` on a
dense subset `D ⊆ G`, they are both algebraically and continuously equivalent. -/
theorem nonempty_equiv_of_eichlerShimura_eqOn_dense {A E G V₁ V₂ : Type*} [Ring A]
    [NontriviallyNormedField E] [CompleteSpace E] [CharZero E] [Group G] [TopologicalSpace G]
    [AddCommGroup V₁] [Module E V₁] [TopologicalSpace V₁] [IsTopologicalAddGroup V₁]
    [ContinuousSMul E V₁] [T2Space V₁] [FiniteDimensional E V₁]
    [AddCommGroup V₂] [Module E V₂] [TopologicalSpace V₂] [IsTopologicalAddGroup V₂]
    [ContinuousSMul E V₂] [T2Space V₂] [FiniteDimensional E V₂]
    (π₁ : ContRepresentation E G V₁) (π₂ : ContRepresentation E G V₂)
    (hπ₁ : Continuous π₁) (hπ₂ : Continuous π₂)
    [π₁.toRepresentation.IsSemisimpleRepresentation]
    [π₂.toRepresentation.IsSemisimpleRepresentation]
    {D : Set G} (hD : Dense D) (φ : A →+* E) (n m : G → ℕ) (q : G → A) (T : G → ℕ → A)
    (h₁ : ∀ g ∈ D, (π₁ g : V₁ →ₗ[E] V₁).charpoly =
      ((eichlerShimuraPoly (n g) (q g) (T g)).map φ) ^ (m g))
    (h₂ : ∀ g ∈ D, (π₂ g : V₂ →ₗ[E] V₂).charpoly =
      ((eichlerShimuraPoly (n g) (q g) (T g)).map φ) ^ (m g)) :
    Nonempty (π₁.toRepresentation.Equiv π₂.toRepresentation) ∧ Nonempty (π₁.Equiv π₂) := by
  refine nonempty_equiv_of_projectiveCharpolyRev_eqOn_dense π₁ π₂ hπ₁ hπ₂ hD fun g hg ↦ ?_
  rw [LinearMap.projectiveCharpolyRev_eq_reverse_charpoly,
    LinearMap.projectiveCharpolyRev_eq_reverse_charpoly, h₁ g hg, h₂ g hg]

end TopologicalBrauerNesbitt

section Witnesses

private def diag2Rep (a b : ℚˣ) : Representation ℚ (Multiplicative ℤ) (Fin 2 → ℚ) where
  toFun g :=
    { toFun v := ![(a ^ Multiplicative.toAdd g : ℚˣ) * v 0, (b ^ Multiplicative.toAdd g : ℚˣ) * v 1]
      map_add' _ _ := by ext i; fin_cases i <;> simp [mul_add]
      map_smul' _ _ := by ext i; fin_cases i <;> simp [mul_left_comm] }
  map_one' := by ext v i; fin_cases i <;> simp
  map_mul' _ _ := by ext v i; fin_cases i <;> simp [zpow_add, mul_assoc]

private lemma diag2Rep_isSemisimple {a b : ℚˣ} (hab : a ≠ b) :
    (diag2Rep a b).IsSemisimpleRepresentation := by
  change ComplementedLattice (_root_.Subrepresentation (diag2Rep a b))
  refine ⟨fun W ↦ ?_⟩
  let e0 : Fin 2 → ℚ := ![1, 0]
  let e1 : Fin 2 → ℚ := ![0, 1]
  let W0 : _root_.Subrepresentation (diag2Rep a b) := ⟨Submodule.span ℚ {e0}, fun g v hv ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    exact Submodule.mem_span_singleton.mpr ⟨(a ^ Multiplicative.toAdd g : ℚˣ) * c, by
      ext i; fin_cases i <;> simp [diag2Rep, e0]⟩⟩
  let W1 : _root_.Subrepresentation (diag2Rep a b) := ⟨Submodule.span ℚ {e1}, fun g v hv ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    exact Submodule.mem_span_singleton.mpr ⟨(b ^ Multiplicative.toAdd g : ℚˣ) * c, by
      ext i; fin_cases i <;> simp [diag2Rep, e1]⟩⟩
  have hab_diff : (a : ℚ) - (b : ℚ) ≠ 0 := sub_ne_zero.mpr (Units.val_injective.ne hab)
  have hproj0 : ∀ v ∈ W.toSubmodule, v 0 • e0 ∈ W.toSubmodule := fun v hv ↦ by
    have hc := W.toSubmodule.sub_mem (W.apply_mem_toSubmodule (Multiplicative.ofAdd 1) hv)
      (W.toSubmodule.smul_mem (b : ℚ) hv)
    have heq : diag2Rep a b (Multiplicative.ofAdd 1) v - (b : ℚ) • v =
        (((a : ℚ) - (b : ℚ)) * v 0) • e0 := by
      ext i; fin_cases i <;> simp [diag2Rep, e0]; ring
    have hsm := W.toSubmodule.smul_mem ((a : ℚ) - (b : ℚ))⁻¹ (heq ▸ hc)
    rwa [smul_smul, ← mul_assoc, inv_mul_cancel₀ hab_diff, one_mul] at hsm
  have hproj1 : ∀ v ∈ W.toSubmodule, v 1 • e1 ∈ W.toSubmodule := fun v hv ↦ by
    have hc := W.toSubmodule.sub_mem (W.toSubmodule.smul_mem (a : ℚ) hv)
      (W.apply_mem_toSubmodule (Multiplicative.ofAdd 1) hv)
    have heq : (a : ℚ) • v - diag2Rep a b (Multiplicative.ofAdd 1) v =
        (((a : ℚ) - (b : ℚ)) * v 1) • e1 := by
      ext i; fin_cases i <;> simp [diag2Rep, e1]; ring
    have hsm := W.toSubmodule.smul_mem ((a : ℚ) - (b : ℚ))⁻¹ (heq ▸ hc)
    rwa [smul_smul, ← mul_assoc, inv_mul_cancel₀ hab_diff, one_mul] at hsm
  have hW01 : IsCompl W0 W1 := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff, eq_bot_iff, eq_top_iff]
    refine ⟨fun v ⟨hv0, hv1⟩ ↦ ?_, fun v _ ↦ Submodule.mem_sup.mpr
      ⟨v 0 • e0, Submodule.mem_span_singleton.mpr ⟨v 0, rfl⟩,
        v 1 • e1, Submodule.mem_span_singleton.mpr ⟨v 1, rfl⟩, by
        ext i; fin_cases i <;> simp [e0, e1]⟩⟩
    obtain ⟨c0, rfl⟩ := Submodule.mem_span_singleton.mp hv0
    obtain ⟨c1, hc1⟩ := Submodule.mem_span_singleton.mp hv1
    have h0 : c0 = 0 := by simpa [e0, e1] using (congrFun hc1 0).symm
    subst h0
    change (0 : ℚ) • e0 ∈ (⊥ : _root_.Subrepresentation (diag2Rep a b))
    rw [zero_smul]
    exact Submodule.zero_mem _
  by_cases h0 : e0 ∈ W.toSubmodule <;> by_cases h1 : e1 ∈ W.toSubmodule
  · refine ⟨⊥, ?_⟩
    rw [show W = ⊤ from eq_top_iff.mpr fun v _ ↦ by
      rw [show v = v 0 • e0 + v 1 • e1 from by ext i; fin_cases i <;> simp [e0, e1]]
      exact W.toSubmodule.add_mem (W.toSubmodule.smul_mem _ h0) (W.toSubmodule.smul_mem _ h1)]
    exact isCompl_top_bot
  · have hW : W = W0 := by
      ext v
      refine ⟨fun hv ↦ Submodule.mem_span_singleton.mpr ⟨v 0, ?_⟩, fun hv ↦ ?_⟩
      · have hv1z : v 1 = 0 := by
          by_contra hv1
          have hsm := W.toSubmodule.smul_mem (v 1)⁻¹ (hproj1 v hv)
          rw [smul_smul, inv_mul_cancel₀ hv1, one_smul] at hsm
          exact h1 hsm
        ext i; fin_cases i <;> simp [e0, hv1z]
      · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv; exact W.toSubmodule.smul_mem c h0
    exact ⟨W1, hW ▸ hW01⟩
  · have hW : W = W1 := by
      ext v
      refine ⟨fun hv ↦ Submodule.mem_span_singleton.mpr ⟨v 1, ?_⟩, fun hv ↦ ?_⟩
      · have hv0z : v 0 = 0 := by
          by_contra hv0
          have hsm := W.toSubmodule.smul_mem (v 0)⁻¹ (hproj0 v hv)
          rw [smul_smul, inv_mul_cancel₀ hv0, one_smul] at hsm
          exact h0 hsm
        ext i; fin_cases i <;> simp [e1, hv0z]
      · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv; exact W.toSubmodule.smul_mem c h1
    exact ⟨W0, hW ▸ hW01.symm⟩
  · refine ⟨⊤, ?_⟩
    rw [show W = ⊥ from eq_bot_iff.mpr fun v hv ↦ by
      have hv0 : v 0 = 0 := by
        by_contra hne
        have hsm := W.toSubmodule.smul_mem (v 0)⁻¹ (hproj0 v hv)
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsm; exact h0 hsm
      have hv1 : v 1 = 0 := by
        by_contra hne
        have hsm := W.toSubmodule.smul_mem (v 1)⁻¹ (hproj1 v hv)
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsm; exact h1 hsm
      change v = 0; ext i; fin_cases i <;> simp [hv0, hv1]]
    exact isCompl_bot_top

private def unipotentShearRep : Representation ℚ (Multiplicative ℤ) (Fin 2 → ℚ) where
  toFun g :=
    { toFun v := ![v 0 + ((Multiplicative.toAdd g : ℤ) : ℚ) * v 1, v 1]
      map_add' _ _ := by ext i; fin_cases i <;> simp; ring
      map_smul' _ _ := by ext i; fin_cases i <;> simp; ring }
  map_one' := by ext v i; fin_cases i <;> simp
  map_mul' _ _ := by ext v i; fin_cases i <;> simp; ring

/-- **Non-vacuity witness**: diagonal `GL_2`-type rational representations `diag(6, 15)` and
`diag(15, 6)` instantiate Kottwitz equivalence (`kottwitz_eichlerShimura_distinct_tfae`),
dual/Tate-twist reciprocity (`3^2 / 6 = 3/2`, `3^2 / 15 = 3/5`), and Brauer–Nesbitt equivalence. -/
theorem exists_eichlerShimura_brauerNesbitt_witness :
    ∃ (ρ₁ ρ₂ : Representation ℚ (Multiplicative ℤ) (Fin 2 → ℚ)) (ψ : Multiplicative ℤ →* ℚˣ),
      let x : Fin 2 → ℚˣ := ![⟨2, 2⁻¹, by norm_num, by norm_num⟩,
        ⟨5, 5⁻¹, by norm_num, by norm_num⟩]
      let T : ℕ → ℚ := fun j ↦ (3 : ℚ) ^ (j * (2 - j)) *
        (Finset.univ.val.map fun i : Fin 2 ↦ (x i : ℚ)).esymm j
      let TtopInv : ℚ := ∏ i : Fin 2, (((x i)⁻¹ : ℚˣ) : ℚ)
      let g : Multiplicative ℤ := Multiplicative.ofAdd 1
      let H : ℚ[X] := eichlerShimuraPoly 2 (3 ^ 2) T
      let Hdual : ℚ[X] := dualEichlerShimuraPoly 2 (3 ^ 2) TtopInv T
      ρ₁.IsSemisimpleRepresentation ∧ ρ₂.IsSemisimpleRepresentation ∧
        (ρ₁ g).charpoly = H ∧ (ρ₂ g).charpoly = H ∧
        H = (Polynomial.X - Polynomial.C 6) * (Polynomial.X - Polynomial.C 15) ∧
        Hdual = (Polynomial.X - Polynomial.C (3 / 2 : ℚ)) *
          (Polynomial.X - Polynomial.C (3 / 5 : ℚ)) ∧
        (ρ₁.dual.charTwist ψ g).charpoly = Hdual ∧
        Nonempty (ρ₁.Equiv ρ₂) := by
  let u6 : ℚˣ := ⟨6, 6⁻¹, by norm_num, by norm_num⟩
  let u15 : ℚˣ := ⟨15, 15⁻¹, by norm_num, by norm_num⟩
  let u9 : ℚˣ := ⟨9, 9⁻¹, by norm_num, by norm_num⟩
  let ψ : Multiplicative ℤ →* ℚˣ :=
    { toFun g := u9 ^ Multiplicative.toAdd g
      map_one' := by simp
      map_mul' _ _ := by simp [zpow_add] }
  let ρ₁ := diag2Rep u6 u15
  let ρ₂ := diag2Rep u15 u6
  let sw : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun v := ![v 1, v 0]
      invFun v := ![v 1, v 0]
      left_inv v := by ext i; fin_cases i <;> rfl
      right_inv v := by ext i; fin_cases i <;> rfl
      map_add' _ _ := by ext i; fin_cases i <;> rfl
      map_smul' _ _ := by ext i; fin_cases i <;> rfl }
  have heq : ρ₁.Equiv ρ₂ := Representation.Equiv.mk sw fun g ↦ by
    ext v i; fin_cases i <;> simp [ρ₁, ρ₂, diag2Rep, sw]
  refine ⟨ρ₁, ρ₂, ψ, ?_⟩
  intro x T TtopInv g H Hdual
  have hT : ∀ j ≤ 2, T j = (3 : ℚ) ^ (j * (2 - j)) *
      (Finset.univ.val.map fun i : Fin 2 ↦ (x i : ℚ)).esymm j := fun _ _ ↦ rfl
  have hH_prod : H = (Polynomial.X - Polynomial.C 6) * (Polynomial.X - Polynomial.C 15) := by
    dsimp only [H]
    rw [evalSatake_eichlerShimuraPoly 2 3 (fun i ↦ (x i : ℚ)) T hT, Fin.prod_univ_two]
    norm_num [x]
  have hHdual_prod : Hdual = (Polynomial.X - Polynomial.C (3 / 2 : ℚ)) *
      (Polynomial.X - Polynomial.C (3 / 5 : ℚ)) := by
    dsimp only [Hdual]
    rw [evalSatake_dualEichlerShimuraPoly_of_units 2 3 x TtopInv T rfl hT, Fin.prod_univ_two]
    norm_num [x]
  have hchar1 : (ρ₁ g).charpoly = H := by
    let b := Pi.basisFun ℚ (Fin 2)
    rw [← LinearMap.charpoly_toMatrix _ b]
    have hmat : LinearMap.toMatrix b b (ρ₁ g) = Matrix.diagonal ![6, 15] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [b, ρ₁, diag2Rep, g, u6, u15]
    rw [hmat, Matrix.charpoly_diagonal, Fin.prod_univ_two, hH_prod]; rfl
  have hchar2 : (ρ₂ g).charpoly = H := (equiv_charpoly_eq heq g).symm.trans hchar1
  have hdual_char : (ρ₁.dual.charTwist ψ g).charpoly = Hdual := by
    have h := (charpoly_equiv_dual_charTwist_eq_dualEichlerShimuraPoly ρ₁ (ρ₁.dual.charTwist ψ) ψ
      ⟨Representation.Equiv.refl _⟩).2.2 g (RingHom.id ℚ) 2 1 3 x T TtopInv rfl hT
      (by simpa using hchar1) (by simp [ψ, g, u9]; norm_num)
    simpa [Hdual] using h
  exact ⟨diag2Rep_isSemisimple (by decide), diag2Rep_isSemisimple (by decide),
    hchar1, hchar2, hH_prod, hHdual_prod, hdual_char, ⟨heq⟩⟩

/-- **Sharpness / semisimplicity obstruction witness**: a unipotent shear representation `ρ₁`
and the trivial representation `ρ₂` over `ℚ` have identical characteristic polynomials `(X - 1)^2`
annihilating every element, yet `ρ₁` is not semisimple and `IsEmpty (ρ₁.Equiv ρ₂)`. -/
theorem exists_nonSemisimple_eichlerShimura_obstruction_witness :
    ∃ ρ₁ ρ₂ : Representation ℚ (Multiplicative ℤ) (Fin 2 → ℚ),
      (∀ g : Multiplicative ℤ, (ρ₁ g).charpoly = (Polynomial.X - 1 : ℚ[X]) ^ 2 ∧
        (ρ₂ g).charpoly = (Polynomial.X - 1 : ℚ[X]) ^ 2) ∧
      (∀ g : Multiplicative ℤ, Polynomial.aeval (ρ₁ g) ((Polynomial.X - 1 : ℚ[X]) ^ 2) = 0) ∧
      ¬ ρ₁.IsSemisimpleRepresentation ∧
      IsEmpty (ρ₁.Equiv ρ₂) := by
  let ρ₁ := unipotentShearRep
  let ρ₂ := Representation.trivial ℚ (Multiplicative ℤ) (Fin 2 → ℚ)
  refine ⟨ρ₁, ρ₂, ?_, ?_, ?_, ?_⟩
  · intro g
    let b := Pi.basisFun ℚ (Fin 2)
    have hchar1 : (ρ₁ g).charpoly = (Polynomial.X - 1 : ℚ[X]) ^ 2 := by
      rw [← LinearMap.charpoly_toMatrix _ b, Matrix.charpoly_fin_two]
      have htr : (LinearMap.toMatrix b b (ρ₁ g)).trace = 2 := by
        simp [Matrix.trace, b, ρ₁, unipotentShearRep]; ring
      have hdet : (LinearMap.toMatrix b b (ρ₁ g)).det = 1 := by
        rw [Matrix.det_fin_two]; simp [b, ρ₁, unipotentShearRep]
      rw [htr, hdet]; simp only [pow_two, map_ofNat, map_one]; ring
    have hchar2 : (ρ₂ g).charpoly = (Polynomial.X - 1 : ℚ[X]) ^ 2 := by
      rw [← LinearMap.charpoly_toMatrix _ b,
        show LinearMap.toMatrix b b (ρ₂ g) = Matrix.diagonal ![1, 1] from by
          ext i j; fin_cases i <;> fin_cases j <;> simp [b, ρ₂],
        Matrix.charpoly_diagonal, Fin.prod_univ_two, pow_two]; simp
    exact ⟨hchar1, hchar2⟩
  · intro g
    rw [map_pow, map_sub, Polynomial.aeval_X, map_one, pow_two]
    apply LinearMap.ext
    intro v
    have h1 : ∀ w : Fin 2 → ℚ,
        (ρ₁ g - 1) w = ![((Multiplicative.toAdd g : ℤ) : ℚ) * w 1, 0] := fun w ↦ by
      ext i; fin_cases i <;> simp [ρ₁, unipotentShearRep]
    change (ρ₁ g - 1) ((ρ₁ g - 1) v) = 0
    rw [h1 v, h1]
    ext i; fin_cases i <;> simp
  · intro hss
    let e0 : Fin 2 → ℚ := ![1, 0]
    let W : _root_.Subrepresentation ρ₁ := ⟨Submodule.span ℚ {e0}, fun g v hv ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
      exact Submodule.mem_span_singleton.mpr ⟨c, by
        ext i; fin_cases i <;> simp [ρ₁, unipotentShearRep, e0]⟩⟩
    obtain ⟨U, hcompl⟩ := hss.exists_isCompl W
    have hmem_sup : (![0, 1] : Fin 2 → ℚ) ∈ (W ⊔ U).toSubmodule :=
      hcompl.sup_eq_top ▸ Submodule.mem_top
    rw [_root_.Subrepresentation.toSubmodule_sup, Submodule.mem_sup] at hmem_sup
    obtain ⟨w, hw, u, hu, hsum⟩ := hmem_sup
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hu_eq : u = ![-c, 1] := by
      ext i; have hi := congrFun hsum i; fin_cases i <;> simp [e0] at hi ⊢ <;> linarith
    have he0_in_U : e0 ∈ U.toSubmodule := by
      have hdiff := U.toSubmodule.sub_mem (U.apply_mem_toSubmodule (Multiplicative.ofAdd 1) hu) hu
      have heq : ρ₁ (Multiplicative.ofAdd 1) u - u = e0 := by
        rw [hu_eq]; ext i; fin_cases i <;> simp [ρ₁, unipotentShearRep, e0]
      exact heq ▸ hdiff
    have he0_bot : e0 ∈ (W ⊓ U).toSubmodule := ⟨Submodule.mem_span_singleton_self e0, he0_in_U⟩
    rw [hcompl.disjoint.eq_bot] at he0_bot
    simpa [e0] using congrFun ((Submodule.mem_bot ℚ).mp he0_bot) 0
  · refine ⟨fun e ↦ ?_⟩
    let v : Fin 2 → ℚ := ![0, 1]
    have hinter := LinearMap.congr_fun (e.isIntertwining' (Multiplicative.ofAdd 1)) v
    have hL : ρ₁ (Multiplicative.ofAdd 1) v - v = ![1, 0] := by
      ext i; fin_cases i <;> simp [ρ₁, unipotentShearRep, v]
    have he0 : e ![1, 0] = 0 := by
      calc e ![1, 0] = e (ρ₁ (Multiplicative.ofAdd 1) v - v) := by rw [hL]
        _ = e (ρ₁ (Multiplicative.ofAdd 1) v) - e v := map_sub e.toLinearEquiv _ _
        _ = ρ₂ (Multiplicative.ofAdd 1) (e v) - e v := by
              change ((e.toLinearEquiv.toLinearMap ∘ₗ ρ₁ (Multiplicative.ofAdd 1)) v) - e v = _
              rw [hinter]; rfl
        _ = 0 := sub_self _
    have h10_0 : (![1, 0] : Fin 2 → ℚ) = 0 :=
      e.toLinearEquiv.injective (he0.trans (map_zero e.toLinearEquiv).symm)
    simpa using congrFun h10_0 0

end Witnesses

end AlgebraicGeometry.EichlerShimura
