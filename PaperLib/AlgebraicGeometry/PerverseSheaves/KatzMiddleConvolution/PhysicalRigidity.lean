module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.KatzMiddleConvolution.RankReduction

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-!
# Katz's Physical Rigidity Theorem via Middle-Convolution Induction

This module completes the Dettweiler–Reiter–Völklein linear-algebraic proof of Katz's
physical rigidity theorem (`katz_physical_rigidity`) and combined rank-reduction / physical
rigidity theorem (`katz_rank_reduction_and_rigidity`) by strong induction on the rank `r`:

* For `r = 1`, pairwise conjugacy in `GL₁(E)` is equality;
* For `r ≥ 2`, `exists_rank_reducing_twist` produces a scalar twist `(δ, μ)` with `μ ≠ 1` and
  `1 ≤ r' < r`, `mc_step_construct` constructs rank-`r'` tuples `A', B'` with pairwise conjugate
  local monodromies (via `range_shift_jordan_invariants` and `endConjugate_of_kerPowDim_eq`),
  the induction hypothesis conjugates `A'` to `B'`, and exact middle-convolution inversion
  `mc_inversion_equiv` (`MC_{μ⁻¹}(MC_μ(g)) ≃ g`) lifts the global conjugator back to rank `r`.

All theorems in this module are proved unconditionally under standard Lean axioms.

## References

* N. M. Katz (1996), *Rigid Local Systems*, Annals of Mathematics Studies 139, Princeton
  University Press, Theorem 1.1.2 & Main Theorem 5.2.1.
* M. Dettweiler and S. Reiter (2000), *An algorithm of Katz and its application to the inverse
  Galois problem*, J. Symbolic Comput. 30 (6), 761–798, Theorem 3.5 & Corollary 3.6,
  DOI `10.1006/jsco.2000.0382`.
* H. Völklein (2001), *The braid group and linear rigidity*, Geom. Dedicata 84, 135–150,
  DOI `10.1023/A:1010394025558`.
-/

public noncomputable section

open Finset Matrix

namespace PaperLib.AlgebraicGeometry.PerverseSheaves

private lemma mcQuotientConjEquiv_comm {E : Type*} [Field E] {n r' : ℕ}
    (g₁ g₂ : Fin n → GL (Fin r') E) (ν : Eˣ)
    (Q : GL (Fin r') E) (hQ : ∀ k : Fin n, g₂ k = Q * g₁ k * Q⁻¹) :
    ∃ e : ((Fin n → Fin r' → E) ⧸ mcReducedSubspace g₁ ν) ≃ₗ[E]
        ((Fin n → Fin r' → E) ⧸ mcReducedSubspace g₂ ν),
      ∀ (k : Fin n) (q : (Fin n → Fin r' → E) ⧸ mcReducedSubspace g₁ ν),
        e (mcQuotientEnd g₁ ν k q) = mcQuotientEnd g₂ ν k (e q) := by
  let eQ : (Fin n → Fin r' → E) ≃ₗ[E] (Fin n → Fin r' → E) :=
    LinearEquiv.piCongrRight (fun _ : Fin n ↦ linearEquivOfGL Q)
  have hcomm : ∀ (k : Fin n) (v : Fin n → Fin r' → E),
      eQ (mcConvEnd g₁ ν k v) = mcConvEnd g₂ ν k (eQ v) := by
    intro k v
    ext i p
    have hQmul : ∀ (j : Fin n) (u : Fin r' → E),
        (Q : Matrix (Fin r') (Fin r') E).mulVec ((g₁ j : Matrix (Fin r') (Fin r') E).mulVec u) =
          (g₂ j : Matrix (Fin r') (Fin r') E).mulVec
            ((Q : Matrix (Fin r') (Fin r') E).mulVec u) := by
      intro j u
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      have h1 : Q * g₁ j = g₂ j * Q := by rw [hQ j]; group
      rw [← Units.val_mul, h1, Units.val_mul]
    by_cases hik : i = k
    · subst hik
      simp only [eQ, LinearEquiv.piCongrRight_apply, linearEquivOfGL_apply, mcConvEnd_apply,
        ↓reduceIte, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sum, Matrix.mulVec_sub,
        hQmul]
    · simp [eQ, mcConvEnd_apply, hik]
  have hmap_K : (mcKernelSubspace g₁).map eQ.toLinearMap = mcKernelSubspace g₂ := by
    ext w
    simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨v, hv, rfl⟩ j
      simp only [eQ, LinearEquiv.piCongrRight_apply, linearEquivOfGL_apply]
      have h1 : (g₂ j : Matrix (Fin r') (Fin r') E).mulVec
            ((Q : Matrix (Fin r') (Fin r') E).mulVec (v j)) =
          (Q : Matrix (Fin r') (Fin r') E).mulVec
            ((g₁ j : Matrix (Fin r') (Fin r') E).mulVec (v j)) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        have h : g₂ j * Q = Q * g₁ j := by rw [hQ j]; group
        rw [← Units.val_mul, h, Units.val_mul]
      rw [h1, hv j]
    · intro hw
      refine ⟨eQ.symm w, fun j ↦ ?_, eQ.apply_symm_apply w⟩
      have h1 := hw j
      have heQ : eQ.symm w j =
          ((Q⁻¹ : GL (Fin r') E) : Matrix (Fin r') (Fin r') E).mulVec (w j) :=
        linearEquivOfGL_symm_apply Q (w j)
      rw [heQ, Matrix.mulVec_mulVec]
      have h : g₁ j * Q⁻¹ = Q⁻¹ * g₂ j := by rw [hQ j]; group
      rw [← Units.val_mul, h, Units.val_mul, ← Matrix.mulVec_mulVec, h1]
  have hmap_L : (mcInftySubspace g₁ ν).map eQ.toLinearMap = mcInftySubspace g₂ ν := by
    ext w
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_mcInftySubspace_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩ k
      rw [← hcomm k v, hv k]
    · intro hw
      refine ⟨eQ.symm w, fun k ↦ ?_, eQ.apply_symm_apply w⟩
      apply eQ.injective
      rw [hcomm k, eQ.apply_symm_apply, hw k]
  have hmap_R : (mcReducedSubspace g₁ ν).map eQ.toLinearMap = mcReducedSubspace g₂ ν := by
    rw [mcReducedSubspace_eq_sup, mcReducedSubspace_eq_sup, Submodule.map_sup, hmap_K, hmap_L]
  let eFwd := Submodule.mapQ (mcReducedSubspace g₁ ν) (mcReducedSubspace g₂ ν) eQ.toLinearMap
    (fun v hv ↦ hmap_R ▸ Submodule.mem_map_of_mem hv)
  let eInv := Submodule.mapQ (mcReducedSubspace g₂ ν) (mcReducedSubspace g₁ ν) eQ.symm.toLinearMap
    (fun w hw ↦ by
      have hw' : w ∈ (mcReducedSubspace g₁ ν).map eQ.toLinearMap := hmap_R.symm ▸ hw
      obtain ⟨v, hv, rfl⟩ := hw'
      simpa using hv)
  let e : ((Fin n → Fin r' → E) ⧸ mcReducedSubspace g₁ ν) ≃ₗ[E]
      ((Fin n → Fin r' → E) ⧸ mcReducedSubspace g₂ ν) :=
    { toFun := eFwd
      invFun := eInv
      map_add' := map_add eFwd
      map_smul' := map_smul eFwd
      left_inv := fun q ↦ by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        simp [eFwd, eInv]
      right_inv := fun q ↦ by
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        simp [eFwd, eInv] }
  refine ⟨e, fun k q ↦ ?_⟩
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  change Submodule.Quotient.mk (eQ (mcConvEnd g₁ ν k v)) =
    Submodule.Quotient.mk (mcConvEnd g₂ ν k (eQ v))
  rw [hcomm k v]

/-- **Physical Rigidity by Strong Induction on Rank**: any two irreducible rigid tuples
`A, B : Fin (n + 1) → GL (Fin r) E` with product `1` and pairwise conjugate local monodromies are
globally simultaneously conjugate in `GL (Fin r) E`. -/
theorem katz_physical_rigidity {E : Type*} [Field E] [IsAlgClosed E] {n : ℕ} :
    ∀ r : ℕ, ∀ (A B : Fin (n + 1) → GL (Fin r) E),
      (List.ofFn A).prod = 1 →
      IsIrreducibleGLTuple A →
      rigIndexGL A = 2 →
      (List.ofFn B).prod = 1 →
      IsIrreducibleGLTuple B →
      (∀ i : Fin (n + 1), IsConj (A i) (B i)) →
      ∃ Q : GL (Fin r) E, ∀ i : Fin (n + 1), B i = Q * A i * Q⁻¹ := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro A B hprodA hirrA hrigA hprodB hirrB hconj
    by_cases hr2 : 2 ≤ r
    · -- Inductive step `r ≥ 2`
      have hn2 : 2 ≤ n := two_le_of_irreducible_of_two_le_rank hprodA hirrA hr2
      have hn1 : 1 ≤ n := by omega
      obtain ⟨δ, μ, hμ, hr'_ge1, hr'_lt⟩ := exists_rank_reducing_twist A hprodA hirrA hrigA hr2
      let gA : Fin n → GL (Fin r) E := fun k ↦ δ k • A k.castSucc
      let gB : Fin n → GL (Fin r) E := fun k ↦ δ k • B k.castSucc
      let r' := Module.finrank E ((Fin n → Fin r → E) ⧸ mcReducedSubspace gA μ)
      -- Show `B`'s quotient has the exact same dimension `r'`
      have hconj_g : ∀ k : Fin n, IsConj (gA k) (gB k) := by
        intro k
        obtain ⟨Q, hQ⟩ := isConj_iff.mp (hconj k.castSucc)
        rw [isConj_iff]
        refine ⟨Q, ?_⟩
        apply Units.ext
        have hQm : (Q : Matrix (Fin r) (Fin r) E) * (A k.castSucc : Matrix (Fin r) (Fin r) E) *
            ((Q⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) =
            (B k.castSucc : Matrix (Fin r) (Fin r) E) :=
          congrArg (fun M : GL (Fin r) E ↦ (M : Matrix (Fin r) (Fin r) E)) hQ
        change (Q : Matrix (Fin r) (Fin r) E) *
            ((δ k : E) • (A k.castSucc : Matrix (Fin r) (Fin r) E)) *
            ((Q⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) =
            (δ k : E) • (B k.castSucc : Matrix (Fin r) (Fin r) E)
        rw [Matrix.mul_smul, Matrix.smul_mul, hQm]
      have hconj_Pg : IsConj ((List.ofFn gA).prod) ((List.ofFn gB).prod) := by
        have h1A := list_ofFn_prod_smul δ (fun k : Fin n ↦ A k.castSucc)
        have h1B := list_ofFn_prod_smul δ (fun k : Fin n ↦ B k.castSucc)
        have hA_last : (List.ofFn (fun k : Fin n ↦ A k.castSucc)).prod = (A (Fin.last n))⁻¹ := by
          rw [last_eq_prod_init_inv hprodA, inv_inv]
        have hB_last : (List.ofFn (fun k : Fin n ↦ B k.castSucc)).prod = (B (Fin.last n))⁻¹ := by
          rw [last_eq_prod_init_inv hprodB, inv_inv]
        obtain ⟨Q, hQ⟩ := isConj_iff.mp (hconj (Fin.last n))
        have hQinv : Q * (A (Fin.last n))⁻¹ * Q⁻¹ = (B (Fin.last n))⁻¹ := by
          rw [← hQ]; group
        rw [isConj_iff]
        refine ⟨Q, ?_⟩
        change Q * (List.ofFn (fun k : Fin n ↦ δ k • A k.castSucc)).prod * Q⁻¹ =
          (List.ofFn (fun k : Fin n ↦ δ k • B k.castSucc)).prod
        rw [h1A, h1B, hA_last, hB_last]
        apply Units.ext
        have hQm : (Q : Matrix (Fin r) (Fin r) E) *
            (((A (Fin.last n))⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) *
            ((Q⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) =
            (((B (Fin.last n))⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) :=
          congrArg (fun M : GL (Fin r) E ↦ (M : Matrix (Fin r) (Fin r) E)) hQinv
        change (Q : Matrix (Fin r) (Fin r) E) * (((List.ofFn δ).prod : E) •
            (((A (Fin.last n))⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E)) *
            ((Q⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) =
            ((List.ofFn δ).prod : E) •
              (((B (Fin.last n))⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E)
        rw [Matrix.mul_smul, Matrix.smul_mul, hQm]
      have hr'B_eq : Module.finrank E ((Fin n → Fin r → E) ⧸ mcReducedSubspace gB μ) = r' := by
        have hdimA := finrank_quotient_mcReduced gA hμ hn1
        have hdimB := finrank_quotient_mcReduced gB hμ hn1
        have hk_eq : ∀ k : Fin n,
            kerPowDim ((gA k : Matrix (Fin r) (Fin r) E).toLin' - 1) 1 =
            kerPowDim ((gB k : Matrix (Fin r) (Fin r) E).toLin' - 1) 1 := fun k ↦ by
          simpa [one_smul] using
            (((isConj_gl_iff_endConjugate _ _).mp (hconj_g k)).shift 1).kerPowDim_eq 1
        have hP_eq :
            kerPowDim ((μ : E) • ((List.ofFn gA).prod : Matrix (Fin r) (Fin r) E).toLin' - 1) 1 =
            kerPowDim
              ((μ : E) • ((List.ofFn gB).prod : Matrix (Fin r) (Fin r) E).toLin' - 1) 1 := by
          have hEc : EndConjugate
              ((μ : E) • ((List.ofFn gA).prod : Matrix (Fin r) (Fin r) E).toLin')
              ((μ : E) • ((List.ofFn gB).prod : Matrix (Fin r) (Fin r) E).toLin') := by
            obtain ⟨e, he⟩ := (isConj_gl_iff_endConjugate _ _).mp hconj_Pg
            refine ⟨e, ?_⟩
            apply LinearMap.ext; intro v
            have h1 := congrArg (fun T ↦ T v) he
            simpa [map_smul] using congrArg ((μ : E) • ·) h1
          simpa [one_smul] using (hEc.shift 1).kerPowDim_eq 1
        have hsum_eq :
            ∑ k : Fin n, kerPowDim ((gA k : Matrix (Fin r) (Fin r) E).toLin' - 1) 1 =
            ∑ k : Fin n, kerPowDim ((gB k : Matrix (Fin r) (Fin r) E).toLin' - 1) 1 :=
          Finset.sum_congr rfl fun k _ ↦ hk_eq k
        rw [← hsum_eq, ← hP_eq] at hdimB
        change r' + _ + _ = n * r at hdimA
        omega
      let ΦA : ((Fin n → Fin r → E) ⧸ mcReducedSubspace gA μ) ≃ₗ[E] (Fin r' → E) :=
        (Module.finBasis E _).equivFun
      let ΦB : ((Fin n → Fin r → E) ⧸ mcReducedSubspace gB μ) ≃ₗ[E] (Fin r' → E) :=
        (Module.finBasis E _).equivFun.trans
          (LinearEquiv.funCongrLeft E E (finCongr hr'B_eq.symm))
      obtain ⟨A', hprodA', hirrA', hrigA', hΦA, hrangeA_k, hrangeA_last⟩ :=
        mc_step_construct A hprodA hirrA hr2 δ hμ hr'_ge1 ΦA
      obtain ⟨B', hprodB', hirrB', _, hΦB, hrangeB_k, hrangeB_last⟩ :=
        mc_step_construct B hprodB hirrB hr2 δ hμ hr'_ge1 ΦB
      -- Show `∀ i, IsConj (A' i) (B' i)` via `range_shift_jordan_invariants`
      have hconj' : ∀ i : Fin (n + 1), IsConj (A' i) (B' i) := by
        have h1μ : (1 : E) ≠ (μ : E) := fun h ↦ hμ (Units.ext h.symm)
        intro i
        refine Fin.lastCases ?_ (fun k ↦ ?_) i
        · -- `i = Fin.last n`: compare `(A' (Fin.last n))⁻¹` and `(B' (Fin.last n))⁻¹`
          have hA := range_shift_jordan_invariants h1μ.symm hrangeA_last
          have hB := range_shift_jordan_invariants h1μ.symm hrangeB_last
          have hPg_conj : EndConjugate
              ((μ : E) • ((List.ofFn gA).prod : Matrix (Fin r) (Fin r) E).toLin')
              ((μ : E) • ((List.ofFn gB).prod : Matrix (Fin r) (Fin r) E).toLin') := by
            obtain ⟨e, he⟩ := (isConj_gl_iff_endConjugate _ _).mp hconj_Pg
            refine ⟨e, ?_⟩
            apply LinearMap.ext; intro v
            have h1 := congrArg (fun T ↦ T v) he
            simpa [map_smul] using congrArg ((μ : E) • ·) h1
          have hb_Pg : ∀ (c : E) (m : ℕ),
              jordanBlockCount
                ((μ : E) • ((List.ofFn gA).prod : Matrix (Fin r) (Fin r) E).toLin' - c • 1) m =
              jordanBlockCount
                ((μ : E) • ((List.ofFn gB).prod : Matrix (Fin r) (Fin r) E).toLin' - c • 1) m :=
            fun c m ↦ by simp only [jordanBlockCount_eq_sub, (hPg_conj.shift c).kerPowDim_eq]
          have hb_inv : ∀ (c : E) (m : ℕ),
              jordanBlockCount
                ((((A' (Fin.last n))⁻¹ : GL (Fin r') E) :
                  Matrix (Fin r') (Fin r') E).toLin' - c • 1) m =
              jordanBlockCount
                ((((B' (Fin.last n))⁻¹ : GL (Fin r') E) :
                  Matrix (Fin r') (Fin r') E).toLin' - c • 1) m := by
            intro c m
            by_cases hcμ : c = (μ : E)
            · subst hcμ
              cases m with
              | zero =>
                have h1 := hA.2.2.2.1
                have h2 := hB.2.2.2.1
                have h0 := hb_Pg 1 0
                dsimp only [gA, gB] at h0
                omega
              | succ m =>
                rw [hA.2.2.1 m, hB.2.2.1 m, hb_Pg (μ : E) m]
            · by_cases hc1 : c = 1
              · subst hc1
                rw [hA.2.1 m, hB.2.1 m]
                exact hb_Pg 1 (m + 1)
              · rw [hA.1 c hcμ hc1 m, hB.1 c hcμ hc1 m, hb_Pg c m]
          have hEc_inv : EndConjugate
              ((((A' (Fin.last n))⁻¹ : GL (Fin r') E) : Matrix (Fin r') (Fin r') E).toLin')
              ((((B' (Fin.last n))⁻¹ : GL (Fin r') E) : Matrix (Fin r') (Fin r') E).toLin') :=
            endConjugate_of_kerPowDim_eq fun c m ↦
              kerPowDim_eq_of_jordanBlockCount_eq (hb_inv c) m
          have hconj_inv : IsConj (A' (Fin.last n))⁻¹ (B' (Fin.last n))⁻¹ :=
            (isConj_gl_iff_endConjugate _ _).mpr hEc_inv
          obtain ⟨Q, hQ⟩ := isConj_iff.mp hconj_inv
          rw [isConj_iff]
          refine ⟨Q, ?_⟩
          have h1 := congrArg Inv.inv hQ
          simpa [mul_assoc] using h1
        · -- `k < n`: compare `A' k.castSucc` and `B' k.castSucc`
          have hA := range_shift_jordan_invariants h1μ (hrangeA_k k)
          have hB := range_shift_jordan_invariants h1μ (hrangeB_k k)
          have hgk_conj : EndConjugate
              ((μ : E) • (gA k : Matrix (Fin r) (Fin r) E).toLin')
              ((μ : E) • (gB k : Matrix (Fin r) (Fin r) E).toLin') := by
            obtain ⟨e, he⟩ := (isConj_gl_iff_endConjugate _ _).mp (hconj_g k)
            refine ⟨e, ?_⟩
            apply LinearMap.ext; intro v
            have h1 := congrArg (fun T ↦ T v) he
            simpa [map_smul] using congrArg ((μ : E) • ·) h1
          have hb_gk : ∀ (c : E) (m : ℕ),
              jordanBlockCount ((μ : E) • (gA k : Matrix (Fin r) (Fin r) E).toLin' - c • 1) m =
              jordanBlockCount ((μ : E) • (gB k : Matrix (Fin r) (Fin r) E).toLin' - c • 1) m :=
            fun c m ↦ by simp only [jordanBlockCount_eq_sub, (hgk_conj.shift c).kerPowDim_eq]
          have hb_k : ∀ (c : E) (m : ℕ),
              jordanBlockCount ((A' k.castSucc : Matrix (Fin r') (Fin r') E).toLin' - c • 1) m =
              jordanBlockCount ((B' k.castSucc : Matrix (Fin r') (Fin r') E).toLin' - c • 1) m := by
            intro c m
            by_cases hc1 : c = 1
            · subst hc1
              cases m with
              | zero =>
                have h1 := hA.2.2.2.1
                have h2 := hB.2.2.2.1
                have h0 := hb_gk (μ : E) 0
                dsimp only [gA, gB] at h0
                omega
              | succ m =>
                rw [hA.2.2.1 m, hB.2.2.1 m]
                exact hb_gk 1 m
            · by_cases hcμ : c = (μ : E)
              · subst hcμ
                rw [hA.2.1 m, hB.2.1 m, hb_gk (μ : E) (m + 1)]
              · rw [hA.1 c hc1 hcμ m, hB.1 c hc1 hcμ m, hb_gk c m]
          exact (isConj_gl_iff_endConjugate _ _).mpr
            (endConjugate_of_kerPowDim_eq fun c m ↦
              kerPowDim_eq_of_jordanBlockCount_eq (hb_k c) m)
      -- Apply IH to `A'` and `B'` of rank `r' < r`
      obtain ⟨Q', hQ'⟩ := ih r' hr'_lt A' B' hprodA' hirrA' (hrigA'.trans hrigA)
        hprodB' hirrB' hconj'
      -- Invert middle convolution via `mc_inversion_equiv` and `mcQuotientConjEquiv_comm`
      have hirr_gA : IsIrreducibleGLTuple gA :=
        (isIrreducibleGLTuple_iff_init_twist A hprodA δ).mp hirrA
      have hirr_gB : IsIrreducibleGLTuple gB :=
        (isIrreducibleGLTuple_iff_init_twist B hprodB δ).mp hirrB
      have hirr_gA' : IsIrreducibleGLTuple (fun k : Fin n ↦ A' k.castSucc) := by
        simpa using (isIrreducibleGLTuple_iff_init_twist A' hprodA' (fun _ ↦ 1)).mp hirrA'
      have hirr_gB' : IsIrreducibleGLTuple (fun k : Fin n ↦ B' k.castSucc) := by
        simpa using (isIrreducibleGLTuple_iff_init_twist B' hprodB' (fun _ ↦ 1)).mp hirrB'
      obtain ⟨ΨA, hΨA⟩ := mc_inversion_equiv gA hirr_gA hr2 hμ hn1
        (fun k ↦ A' k.castSucc) hirr_gA' ΦA hΦA
      obtain ⟨ΨB, hΨB⟩ := mc_inversion_equiv gB hirr_gB hr2 hμ hn1
        (fun k ↦ B' k.castSucc) hirr_gB' ΦB hΦB
      obtain ⟨eMC, heMC⟩ := mcQuotientConjEquiv_comm
        (fun k : Fin n ↦ A' k.castSucc) (fun k : Fin n ↦ B' k.castSucc) μ⁻¹ Q'
        (fun k ↦ hQ' k.castSucc)
      let eTot : (Fin r → E) ≃ₗ[E] (Fin r → E) := ΨA.symm.trans (eMC.trans ΨB)
      have heTot : ∀ (k : Fin n) (v : Fin r → E),
          eTot ((gA k : Matrix (Fin r) (Fin r) E).mulVec v) =
            (gB k : Matrix (Fin r) (Fin r) E).mulVec (eTot v) := by
        intro k v
        obtain ⟨q, rfl⟩ := ΨA.surjective v
        simp only [eTot, LinearEquiv.trans_apply, ← hΨA k q, ΨA.symm_apply_apply, heMC k q, hΨB k]
      obtain ⟨Q, hQ_g⟩ := exists_conj_of_equiv eTot heTot
      refine ⟨Q, fun i ↦ ?_⟩
      have hQ_cast : ∀ k : Fin n, B k.castSucc = Q * A k.castSucc * Q⁻¹ := by
        intro k
        have h1 := hQ_g k
        apply Units.ext
        have h2 : (δ k : E) • (B k.castSucc : Matrix (Fin r) (Fin r) E) =
            (δ k : E) • ((Q : Matrix (Fin r) (Fin r) E) *
              (A k.castSucc : Matrix (Fin r) (Fin r) E) *
              ((Q⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E)) := by
          have h1m := congrArg (fun M : GL (Fin r) E ↦ (M : Matrix (Fin r) (Fin r) E)) h1
          simpa [gA, gB, Matrix.mul_smul, Matrix.smul_mul] using h1m
        exact smul_right_inj (δ k).ne_zero |>.mp h2
      refine Fin.lastCases ?_ hQ_cast i
      rw [last_eq_prod_init_inv hprodA, last_eq_prod_init_inv hprodB]
      have hprod_conj :
          (List.ofFn (fun k : Fin n ↦ B k.castSucc)).prod =
          Q * (List.ofFn (fun k : Fin n ↦ A k.castSucc)).prod * Q⁻¹ := by
        have hgen : ∀ (m : ℕ) (f₁ f₂ : Fin m → GL (Fin r) E),
            (∀ k, f₂ k = Q * f₁ k * Q⁻¹) →
            (List.ofFn f₂).prod = Q * (List.ofFn f₁).prod * Q⁻¹ := by
          intro m
          induction m with
          | zero => intro _ _ _; simp
          | succ m ihm =>
            intro f₁ f₂ hf
            rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, hf 0,
              ihm (fun k ↦ f₁ k.succ) (fun k ↦ f₂ k.succ) (fun k ↦ hf k.succ)]
            group
        exact hgen n (fun k ↦ A k.castSucc) (fun k ↦ B k.castSucc) hQ_cast
      rw [hprod_conj]
      group
    · -- Base case `r = 1` (since `0 < r` from `hirrA.1`)
      have hr1 : r = 1 := by have := hirrA.1; omega
      subst hr1
      refine ⟨1, fun i ↦ ?_⟩
      obtain ⟨Q, hQ⟩ := isConj_iff.mp (hconj i)
      have hcomm : Q * A i * Q⁻¹ = A i := by
        apply Units.ext
        ext a b
        fin_cases a; fin_cases b
        have hinv : ((Q⁻¹ : GL (Fin 1) E) : Matrix (Fin 1) (Fin 1) E) 0 0 *
            (Q : Matrix (Fin 1) (Fin 1) E) 0 0 = 1 := by
          have := congrFun (congrFun (Units.inv_mul Q) 0) 0
          simpa [Matrix.mul_apply] using this
        change ((Q : Matrix (Fin 1) (Fin 1) E) * (A i : Matrix (Fin 1) (Fin 1) E) *
            ((Q⁻¹ : GL (Fin 1) E) : Matrix (Fin 1) (Fin 1) E)) 0 0 =
            (A i : Matrix (Fin 1) (Fin 1) E) 0 0
        simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        calc (Q : Matrix (Fin 1) (Fin 1) E) 0 0 * (A i : Matrix (Fin 1) (Fin 1) E) 0 0 *
              ((Q⁻¹ : GL (Fin 1) E) : Matrix (Fin 1) (Fin 1) E) 0 0
            = (((Q⁻¹ : GL (Fin 1) E) : Matrix (Fin 1) (Fin 1) E) 0 0 *
                (Q : Matrix (Fin 1) (Fin 1) E) 0 0) *
              (A i : Matrix (Fin 1) (Fin 1) E) 0 0 := by ring
          _ = (A i : Matrix (Fin 1) (Fin 1) E) 0 0 := by rw [hinv, one_mul]
      rw [← hQ, hcomm]
      group

/-- **Combined Katz Rank-Reduction Existence and Physical Rigidity Theorem**
(proved unconditionally under standard Lean axioms). -/
theorem katz_rank_reduction_and_rigidity {E : Type*} [Field E] [IsAlgClosed E] {n r : ℕ}
    (A : Fin (n + 1) → GL (Fin r) E)
    (hprod : (List.ofFn A).prod = 1)
    (hirr : IsIrreducibleGLTuple A)
    (hrig : rigIndexGL A = 2) :
    (2 ≤ r →
      ∃ (δ : Fin n → Eˣ) (μ : Eˣ) (_ : μ ≠ 1) (r' : ℕ)
        (A' : Fin (n + 1) → GL (Fin r') E)
        (Φ : ((Fin n → Fin r → E) ⧸
            mcReducedSubspace (fun k ↦ δ k • A k.castSucc) μ) ≃ₗ[E] (Fin r' → E)),
        1 ≤ r' ∧ r' < r ∧
        (List.ofFn A').prod = 1 ∧
        IsIrreducibleGLTuple A' ∧
        rigIndexGL A' = 2 ∧
        (∀ k : Fin n, ∀ q,
          Φ (mcQuotientEnd (fun j ↦ δ j • A j.castSucc) μ k q) =
            (A' k.castSucc : Matrix (Fin r') (Fin r') E).mulVec (Φ q))) ∧
    (∀ B : Fin (n + 1) → GL (Fin r) E,
      (List.ofFn B).prod = 1 →
      IsIrreducibleGLTuple B →
      (∀ i : Fin (n + 1), IsConj (A i) (B i)) →
      ∃ Q : GL (Fin r) E, ∀ i : Fin (n + 1), B i = Q * A i * Q⁻¹) := by
  refine ⟨fun hr2 ↦ ?_, fun B hprodB hirrB hconj ↦
    katz_physical_rigidity r A B hprod hirr hrig hprodB hirrB hconj⟩
  obtain ⟨δ, μ, hμ, hr'_ge1, hr'_lt⟩ := exists_rank_reducing_twist A hprod hirr hrig hr2
  let r' := Module.finrank E
    ((Fin n → Fin r → E) ⧸ mcReducedSubspace (fun k ↦ δ k • A k.castSucc) μ)
  let Φ : ((Fin n → Fin r → E) ⧸ mcReducedSubspace (fun k ↦ δ k • A k.castSucc) μ) ≃ₗ[E]
      (Fin r' → E) := (Module.finBasis E _).equivFun
  obtain ⟨A', hprod', hirr', hrig', hΦ, _, _⟩ :=
    mc_step_construct A hprod hirr hr2 δ hμ hr'_ge1 Φ
  exact ⟨δ, μ, hμ, r', A', Φ, hr'_ge1, hr'_lt, hprod', hirr', hrig'.trans hrig, hΦ⟩

end PaperLib.AlgebraicGeometry.PerverseSheaves
