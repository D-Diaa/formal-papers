module

public import PaperLib.RingTheory.FormalGroup.GroupRing.Multiplication
public import Mathlib.Algebra.DualNumber
public import TauCeti.Algebra.HopfAlgebra.Antipode

import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Formal Group Ring Hopf Algebra Structure, Commutativity, and Witnesses

This module establishes the `Bialgebra R` and `HopfAlgebra R` instances on `F.GroupRing` for an
arbitrary (not necessarily commutative) one-dimensional formal group law `F`, proves the exact
commutativity criterion `x * y = y * x ↔ F.IsComm` and unconditional antipode involutivity
`S_F ∘ S_F = id` (upgrading to an involutive `R`-bialgebra automorphism `antipodeBialgEquiv` when
`[F.IsComm]`), and constructs concrete commutative (`𝔾ₐ`, `𝔾ₘ` over `ℤ`) and noncommutative
(`X + Y + ε X Y^2` over `DualNumber (ZMod 2)`) witnesses.

## Main declarations

- `FormalGroup.GroupRing.instBialgebra`, `FormalGroup.GroupRing.instHopfAlgebra`: `R`-bialgebra and
  `R`-Hopf algebra structures on `F.GroupRing`, with antipode `antipodeLinearMap F`.
- `FormalGroup.GroupRing.antipode_eq_antipodeLinearMap`,
  `FormalGroup.GroupRing.antipodeLinearMap_apply`, `FormalGroup.GroupRing.antipode_basisElem`,
  `FormalGroup.GroupRing.pairing_antipode`: antipode API and univariate substitution transport.
- `FormalGroup.GroupRing.mul_comm_iff_isComm`: exact equivalence between commutativity of
  `F.GroupRing` and `F.IsComm`.
- `FormalGroup.GroupRing.antipode_antipode`, `FormalGroup.GroupRing.antipodeBialgEquiv`:
  unconditional involutivity `S_F ∘ S_F = id` for arbitrary `F`, upgrading under `[F.IsComm]` to an
  involutive `R`-bialgebra automorphism `F.GroupRing ≃ₐc[R] F.GroupRing`.
- `FormalGroup.noncommDualZMod2`, `FormalGroup.not_isComm_noncommDualZMod2`,
  `FormalGroup.GroupRing.exists_mul_ne_mul_noncommDualZMod2`,
  `FormalGroup.GroupRing.mul_comm_additive_and_multiplicative_int`: concrete noncommutative and
  commutative witnesses.
-/

@[expose] public section

open scoped TensorProduct DualNumber

namespace FormalGroup

noncomputable section

section SubstHelpers

variable {R : Type*} [CommRing R]

private lemma finsum_finTwo_eq_sum_range (H : MvPowerSeries (Fin 2) R) (c : ℕ → R) (N k : ℕ)
    (hc : ∀ n, N ≤ n → c n = 0) :
    (∑ᶠ d : Fin 2 →₀ ℕ, MvPowerSeries.coeff d H * (if d 1 = k then c (d 0) else 0)) =
      ∑ n ∈ Finset.range N,
        MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 k) H * c n := by
  let emb : ℕ ↪ (Fin 2 →₀ ℕ) := ⟨fun n ↦ Finsupp.single 0 n + Finsupp.single 1 k,
    fun a b hab ↦ by simpa using congrArg (fun u : Fin 2 →₀ ℕ ↦ u 0) hab⟩
  have hemb (n : ℕ) : emb n = Finsupp.single (0 : Fin 2) n + Finsupp.single 1 k := rfl
  rw [finsum_eq_sum_of_support_subset _ (s := (Finset.range N).map emb)]
  · simp [Finset.sum_map, hemb]
  · intro d hd
    rw [Function.mem_support] at hd
    by_cases hdk : d 1 = k
    · rw [ite_eq_left hdk] at hd
      have hn : d 0 < N := by
        by_contra! hle
        exact hd (by rw [hc (d 0) hle, mul_zero])
      rw [Finset.coe_map, Set.mem_image]
      refine ⟨d 0, Finset.mem_coe.mpr (Finset.mem_range.mpr hn), ?_⟩
      ext s; fin_cases s <;> simp [hemb, hdk]
    · exact (hd (by rw [ite_eq_right hdk, mul_zero])).elim

private lemma sum_antidiagonal_coeff_eq_subst_X_X (H : MvPowerSeries (Fin 2) R) (k : ℕ) :
    (∑ ij ∈ Finset.antidiagonal k,
      MvPowerSeries.coeff (Finsupp.single 0 ij.1 + Finsupp.single 1 ij.2) H) =
    PowerSeries.coeff k (H.subst ![PowerSeries.X, PowerSeries.X]) := by
  have ha : MvPowerSeries.HasSubst ![(PowerSeries.X : PowerSeries R), PowerSeries.X] :=
    PowerSeries.hasSubst_pair PowerSeries.constantCoeff_X PowerSeries.constantCoeff_X
  rw [PowerSeries.coeff, MvPowerSeries.coeff_subst ha]
  have hterm (d : Fin 2 →₀ ℕ) :
      MvPowerSeries.coeff (Finsupp.single () k) (d.prod fun s r ↦
        ![(PowerSeries.X : PowerSeries R), PowerSeries.X] s ^ r) =
      if d 0 + d 1 = k then 1 else 0 := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← pow_add,
      ← PowerSeries.coeff_def rfl, PowerSeries.coeff_X_pow]
    split_ifs <;> simp_all
  simp_rw [hterm, smul_eq_mul, mul_ite, mul_one, mul_zero]
  let emb : (ℕ × ℕ) ↪ (Fin 2 →₀ ℕ) :=
    ⟨fun ij ↦ Finsupp.single 0 ij.1 + Finsupp.single 1 ij.2, fun p q hpq ↦ Prod.ext
      (by simpa using congrArg (fun u : Fin 2 →₀ ℕ ↦ u 0) hpq)
      (by simpa using congrArg (fun u : Fin 2 →₀ ℕ ↦ u 1) hpq)⟩
  have hemb (ij : ℕ × ℕ) : emb ij = Finsupp.single (0 : Fin 2) ij.1 + Finsupp.single 1 ij.2 := rfl
  rw [finsum_eq_sum_of_support_subset _ (s := (Finset.antidiagonal k).map emb)]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [Finset.mem_antidiagonal] at hij
    simp [hemb, hij]
  · intro d hd
    rw [Function.mem_support] at hd
    by_cases hdk : d 0 + d 1 = k
    · rw [Finset.coe_map, Set.mem_image]
      refine ⟨(d 0, d 1), Finset.mem_coe.mpr (Finset.mem_antidiagonal.mpr hdk), ?_⟩
      ext s; fin_cases s <;> simp [hemb]
    · exact (hd (by rw [ite_eq_right hdk])).elim

private lemma coeff_subst_pair_left (H : MvPowerSeries (Fin 2) R)
    {g : PowerSeries R} (hg : PowerSeries.constantCoeff g = 0) (m n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) m + Finsupp.single 1 n)
      (H.subst ![PowerSeries.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) g,
        MvPowerSeries.X (1 : Fin 2)]) =
    ∑ p ∈ Finset.range (m + 1),
      MvPowerSeries.coeff (Finsupp.single 0 p + Finsupp.single 1 n) H *
        PowerSeries.coeff m (g ^ p) := by
  have hg0 :=
    PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X (R := R) (0 : Fin 2))
      g hg
  have ha : MvPowerSeries.HasSubst
      ![PowerSeries.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) g,
        MvPowerSeries.X 1] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp [hg0]
  rw [MvPowerSeries.coeff_subst ha]
  set e : Fin 2 →₀ ℕ := Finsupp.single 0 m + Finsupp.single 1 n
  have hterm (d : Fin 2 →₀ ℕ) :
      MvPowerSeries.coeff e (d.prod fun s r ↦
        ![PowerSeries.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) g,
          MvPowerSeries.X (1 : Fin 2)] s ^ r) =
      if d 1 = n then PowerSeries.coeff m (g ^ d 0) else 0 := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ← PowerSeries.subst_pow (PowerSeries.HasSubst.X (S := R) (0 : Fin 2))]
    rw [MvPowerSeries.coeff_mul]
    by_cases hdn : d 1 = n
    · subst hdn
      rw [Finset.sum_eq_single (Finsupp.single 0 m, Finsupp.single 1 (d 1))]
      · simp [PowerSeries.coeff_subst_single, MvPowerSeries.coeff_X_pow]
      · intro pq hpq hne
        rw [Finset.mem_antidiagonal] at hpq
        rw [MvPowerSeries.coeff_X_pow]
        split_ifs with hq
        · exact (hne (Prod.ext (by rw [hq] at hpq; exact add_right_cancel hpq) hq)).elim
        · exact mul_zero _
      · exact fun h ↦ (h (Finset.mem_antidiagonal.mpr rfl)).elim
    · rw [ite_eq_right hdn]
      refine Finset.sum_eq_zero fun pq hpq ↦ ?_
      rw [Finset.mem_antidiagonal] at hpq
      rw [PowerSeries.coeff_subst_single, MvPowerSeries.coeff_X_pow]
      split_ifs with hp0 hq
      · exact (hdn (by
          have hp1 : pq.1 1 = 0 := by rw [hp0]; simp
          simpa [e, hp1, hq] using congrArg (fun u : Fin 2 →₀ ℕ ↦ u 1) hpq)).elim
      all_goals simp
  simp_rw [hterm, smul_eq_mul]
  exact finsum_finTwo_eq_sum_range H _ (m + 1) n fun p hp ↦
    PowerSeries.coeff_of_lt_order _ (lt_of_lt_of_le (by exact_mod_cast hp)
      (PowerSeries.le_order_pow_of_constantCoeff_eq_zero p hg))

private lemma coeff_subst_pair_right (H : MvPowerSeries (Fin 2) R)
    {g : PowerSeries R} (hg : PowerSeries.constantCoeff g = 0) (m n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) m + Finsupp.single 1 n)
      (H.subst ![MvPowerSeries.X (0 : Fin 2),
        PowerSeries.subst (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) R) g]) =
    ∑ p ∈ Finset.range (n + 1),
      MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 p) H *
        PowerSeries.coeff n (g ^ p) := by
  let swapEmb : Fin 2 ↪ Fin 2 := (Equiv.swap (0 : Fin 2) 1).toEmbedding
  have hswap : MvPowerSeries.HasSubst (MvPowerSeries.X (R := R) ∘ swapEmb) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp
  have hg0 :=
    PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X (R := R) (0 : Fin 2))
      g hg
  have ha : MvPowerSeries.HasSubst
      ![PowerSeries.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) g,
        MvPowerSeries.X 1] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp [hg0]
  have hH : H.subst ![MvPowerSeries.X (0 : Fin 2),
      PowerSeries.subst (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) R) g] =
      MvPowerSeries.rename (R := R) swapEmb
        ((H.subst ![(MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R), MvPowerSeries.X 0]).subst
          ![PowerSeries.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) g,
            MvPowerSeries.X 1]) := by
    have hcomp : MvPowerSeries.HasSubst
        (fun s : Fin 2 ↦ MvPowerSeries.subst
          ![PowerSeries.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) g,
            MvPowerSeries.X 1]
          (![(MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R), MvPowerSeries.X 0] s)) := by
      refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ ?_
      fin_cases s <;> simp [MvPowerSeries.subst_X ha, hg0]
    rw [MvPowerSeries.subst_comp_subst_apply MvPowerSeries.HasSubst.X_X ha,
      MvPowerSeries.rename_eq_subst, MvPowerSeries.subst_comp_subst_apply hcomp hswap]
    congr 1; funext s; fin_cases s
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Function.comp_apply, MvPowerSeries.subst_X ha,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, MvPowerSeries.subst_X hswap]
      rfl
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Function.comp_apply,
        MvPowerSeries.subst_X ha, Matrix.cons_val_zero,
        MvPowerSeries.subst_powerSeriesSubst hswap
          (.of_constantCoeff_zero (MvPowerSeries.constantCoeff_X 0)),
        MvPowerSeries.subst_X hswap]
      rfl
  have hemb : Finsupp.single (0 : Fin 2) m + Finsupp.single 1 n =
      (Finsupp.single (0 : Fin 2) n + Finsupp.single 1 m).embDomain swapEmb := by
    ext s; fin_cases s <;> simp [swapEmb]
  rw [hH, hemb, MvPowerSeries.coeff_embDomain_rename, coeff_subst_pair_left _ hg]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [MvPowerSeries.coeff_subst_X_one_X_zero]; simp

end SubstHelpers

/-! ### 1. Bialgebra, Hopf Algebra, Commutativity, and Antipode Involution -/

namespace GroupRing

variable {R : Type*} [CommRing R]

/-- `F.GroupRing` is an `R`-bialgebra (cocommutative for arbitrary `F`). -/
instance instBialgebra (F : FormalGroup R) : Bialgebra R F.GroupRing :=
  Bialgebra.mk' R F.GroupRing
    (by simp [one_def])
    (fun {x y} ↦ by
      rw [← pairing_one, ← pairing_one, ← pairing_one, pairing_mul]
      let L : F.GroupRing →ₗ[R] F.GroupRing →ₗ[R] R :=
        (TensorProduct.mk R F.GroupRing F.GroupRing).compr₂
          ((pairing₂ F).flip (PowerSeries.subst F.toPowerSeries (1 : PowerSeries R)))
      let Rmap : F.GroupRing →ₗ[R] F.GroupRing →ₗ[R] R :=
        (LinearMap.mul R R).compl₁₂ ((pairing F).flip 1) ((pairing F).flip 1)
      change L x y = Rmap x y
      refine LinearMap.congr_fun
        (LinearMap.congr_fun (linearMap_ext fun i ↦ linearMap_ext fun j ↦ ?_) x) y
      simp only [L, Rmap, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.flip_apply,
        TensorProduct.mk_apply, LinearMap.mul_apply', pairing₂_basisElem_tmul,
        PowerSeries.subst_one, pairing_one, counit_basisElem, MvPowerSeries.coeff_one]
      have h0 : (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j = 0) ↔ i = 0 ∧ j = 0 := by
        refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hi, hj⟩ ↦ by simp [hi, hj]⟩
        · simpa using congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h
        · simpa using congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) h
      simp only [h0]; split_ifs <;> simp_all)
    (by rw [one_def, comul_basisElem]; simp [Algebra.TensorProduct.one_def, one_def])
    (fun {x y} ↦ by
      apply ext_pairing₂_X_pow; intro a b
      have hp2 (z : F.GroupRing ⊗[R] F.GroupRing) :
          pairing₂ F z
            ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) ^ a * MvPowerSeries.X 1 ^ b) =
            LinearMap.mul' R R (TensorProduct.map
              ((pairing F).flip (PowerSeries.X ^ a))
              ((pairing F).flip (PowerSeries.X ^ b)) z) := by
        rw [pairing₂_X_pow_mul]
        let b₂ := (basis F).tensorProduct (basis F)
        let L : (F.GroupRing ⊗[R] F.GroupRing) →ₗ[R] R :=
          (Finsupp.lapply (a, b)).comp b₂.repr.toLinearMap
        let Rmap : (F.GroupRing ⊗[R] F.GroupRing) →ₗ[R] R :=
          LinearMap.mul' R R ∘ₗ TensorProduct.map
            ((pairing F).flip (PowerSeries.X ^ a)) ((pairing F).flip (PowerSeries.X ^ b))
        change L z = Rmap z
        refine LinearMap.congr_fun (b₂.ext fun ⟨i, j⟩ ↦ ?_) z
        simp only [L, Rmap, b₂, Module.Basis.tensorProduct_apply, basis_apply,
          LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply,
          Module.Basis.tensorProduct_repr_tmul_apply, repr_basis_apply, TensorProduct.map_tmul,
          LinearMap.flip_apply, LinearMap.mul'_apply, pairing_X_pow, coeff_basisElem, smul_eq_mul]
        split_ifs <;> simp_all
      rw [hp2, hp2, pairing_comul, pairing_mul,
        PowerSeries.subst_mul (.of_constantCoeff_zero F.zero_constantCoeff)]
      let P := PowerSeries.subst F.toPowerSeries (PowerSeries.X ^ a : PowerSeries R)
      let Q := PowerSeries.subst F.toPowerSeries (PowerSeries.X ^ b : PowerSeries R)
      let L : F.GroupRing →ₗ[R] F.GroupRing →ₗ[R] R :=
        (TensorProduct.mk R F.GroupRing F.GroupRing).compr₂ ((pairing₂ F).flip (P * Q))
      let Rmap : F.GroupRing →ₗ[R] F.GroupRing →ₗ[R] R :=
        ((LinearMap.mul R (F.GroupRing ⊗[R] F.GroupRing)).compl₁₂ Coalgebra.comul Coalgebra.comul)
          |>.compr₂ (LinearMap.mul' R R ∘ₗ TensorProduct.map
            ((pairing F).flip (PowerSeries.X ^ a)) ((pairing F).flip (PowerSeries.X ^ b)))
      change L x y = Rmap x y
      refine LinearMap.congr_fun
        (LinearMap.congr_fun (linearMap_ext fun i ↦ linearMap_ext fun j ↦ ?_) x) y
      simp only [L, Rmap, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.flip_apply,
        TensorProduct.mk_apply, LinearMap.comp_apply, LinearMap.mul_apply',
        pairing₂_basisElem_tmul, comul_basisElem]
      rw [Finset.sum_mul_sum]
      simp only [map_sum, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
        LinearMap.flip_apply, LinearMap.mul'_apply, pairing_mul, pairing₂_basisElem_tmul,
        MvPowerSeries.coeff_mul, ← Finset.sum_product']
      refine Finset.sum_bij (fun pq _ ↦ ((pq.1 0, pq.2 0), (pq.1 1, pq.2 1)))
        (fun pq hpq ↦ ?_) (fun _ _ _ _ h ↦ ?_) (fun rs hrs ↦ ?_) (fun pq _ ↦ ?_)
      · rw [Finset.mem_antidiagonal] at hpq
        have h0 : pq.1 0 + pq.2 0 = i := by simpa using congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) hpq
        have h1 : pq.1 1 + pq.2 1 = j := by simpa using congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) hpq
        simp [h0, h1]
      · simp only [Prod.mk.injEq] at h
        ext : 1 <;> ext s <;> fin_cases s <;> simp [h]
      · simp only [Finset.mem_product, Finset.mem_antidiagonal] at hrs
        refine ⟨(Finsupp.single 0 rs.1.1 + Finsupp.single 1 rs.2.1,
          Finsupp.single 0 rs.1.2 + Finsupp.single 1 rs.2.2), ?_, by simp⟩
        rw [Finset.mem_antidiagonal]; ext s; fin_cases s <;> simp [hrs.1, hrs.2]
      · have hp : pq.1 = Finsupp.single 0 (pq.1 0) + Finsupp.single 1 (pq.1 1) := by
          ext s; fin_cases s <;> simp
        have hq : pq.2 = Finsupp.single 0 (pq.2 0) + Finsupp.single 1 (pq.2 1) := by
          ext s; fin_cases s <;> simp
        rw [← hp, ← hq])

private lemma coeff_subst_zero_series (f : PowerSeries R) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.subst (0 : PowerSeries R) f) =
      (if k = 0 then 1 else 0) * PowerSeries.coeff 0 f := by
  rw [PowerSeries.subst_zero_eq_C_constantCoeff, Algebra.algebraMap_self, MvPowerSeries.map_id,
    RingHom.id_apply, PowerSeries.coeff, MvPowerSeries.coeff_C]
  by_cases hk : k = 0
  · subst hk; simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · simp [hk, Finsupp.single_ne_zero.mpr hk]

private lemma subst_diag_eq_zero (F : FormalGroup R)
    {u v : MvPowerSeries (Fin 2) R} {u' v' : PowerSeries R}
    (hu : MvPowerSeries.constantCoeff u = 0) (hv : MvPowerSeries.constantCoeff v = 0)
    (hdiag : (fun s : Fin 2 ↦ MvPowerSeries.subst ![PowerSeries.X, PowerSeries.X] (![u, v] s)) =
      ![u', v'])
    (hinv : F.toPowerSeries.subst ![u', v'] = 0) (f : PowerSeries R) :
    (((PowerSeries.subst F.toPowerSeries f).subst ![u, v]).subst
      ![PowerSeries.X, PowerSeries.X]) = PowerSeries.subst (0 : PowerSeries R) f := by
  have ha : MvPowerSeries.HasSubst ![u, v] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp [hu, hv]
  have hXX := PowerSeries.hasSubst_pair (S := R)
    PowerSeries.constantCoeff_X PowerSeries.constantCoeff_X
  rw [MvPowerSeries.subst_powerSeriesSubst ha (.of_constantCoeff_zero F.zero_constantCoeff),
    MvPowerSeries.subst_powerSeriesSubst hXX
      (F.hasSubst_subst_pair (.of_constantCoeff_zero hu) (.of_constantCoeff_zero hv)),
    MvPowerSeries.subst_comp_subst_apply ha hXX, hdiag, hinv]

/-- `F.GroupRing` is an `R`-Hopf algebra with antipode `antipodeLinearMap F`. -/
instance instHopfAlgebra (F : FormalGroup R) : HopfAlgebra R F.GroupRing where
  antipode := antipodeLinearMap F
  mul_antipode_rTensor_comul := by
    apply linearMap_ext; intro k
    simp only [LinearMap.comp_apply, comul_basisElem, map_sum, LinearMap.rTensor_tmul,
      LinearMap.mul'_apply, Algebra.linearMap_apply, algebraMap_apply, counit_basisElem]
    apply ext_pairing; intro f
    rw [LinearMap.map_sum₂, pairing_single]; simp_rw [pairing_mul]
    have hp2 (ij : ℕ × ℕ) :
        pairing₂ F (antipodeLinearMap F (basisElem F ij.1) ⊗ₜ[R] basisElem F ij.2)
          (PowerSeries.subst F.toPowerSeries f) =
        MvPowerSeries.coeff (Finsupp.single 0 ij.1 + Finsupp.single 1 ij.2)
          ((PowerSeries.subst F.toPowerSeries f).subst
            ![PowerSeries.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) F.addInvX,
              MvPowerSeries.X (1 : Fin 2)]) := by
      rw [coeff_subst_pair_left _ F.constantCoeff_addInvX, antipodeLinearMap_basisElem,
        TensorProduct.sum_tmul, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← TensorProduct.smul_tmul', map_smul, LinearMap.smul_apply, pairing₂_basisElem_tmul,
        smul_eq_mul, mul_comm]
    have hXX := PowerSeries.hasSubst_pair (S := R)
      PowerSeries.constantCoeff_X PowerSeries.constantCoeff_X
    simp_rw [hp2]
    rw [sum_antidiagonal_coeff_eq_subst_X_X, subst_diag_eq_zero F
      (PowerSeries.constantCoeff_subst_eq_zero
        (MvPowerSeries.constantCoeff_X (R := R) (0 : Fin 2)) _ F.constantCoeff_addInvX)
      (MvPowerSeries.constantCoeff_X 1)
      (by funext s; fin_cases s
          · change MvPowerSeries.subst ![PowerSeries.X, PowerSeries.X]
              (PowerSeries.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R)
                F.addInvX) = F.addInvX
            rw [MvPowerSeries.subst_powerSeriesSubst hXX (PowerSeries.HasSubst.X 0),
              MvPowerSeries.subst_X hXX, Matrix.cons_val_zero, PowerSeries.X_subst]
          · change MvPowerSeries.subst ![PowerSeries.X, PowerSeries.X]
              (MvPowerSeries.X (1 : Fin 2)) = PowerSeries.X
            rw [MvPowerSeries.subst_X hXX, Matrix.cons_val_one, Matrix.cons_val_fin_one])
      F.subst_addInvX_X_eq_zero, coeff_subst_zero_series]
  mul_antipode_lTensor_comul := by
    apply linearMap_ext; intro k
    simp only [LinearMap.comp_apply, comul_basisElem, map_sum, LinearMap.lTensor_tmul,
      LinearMap.mul'_apply, Algebra.linearMap_apply, algebraMap_apply, counit_basisElem]
    apply ext_pairing; intro f
    rw [LinearMap.map_sum₂, pairing_single]; simp_rw [pairing_mul]
    have hp2 (ij : ℕ × ℕ) :
        pairing₂ F (basisElem F ij.1 ⊗ₜ[R] antipodeLinearMap F (basisElem F ij.2))
          (PowerSeries.subst F.toPowerSeries f) =
        MvPowerSeries.coeff (Finsupp.single 0 ij.1 + Finsupp.single 1 ij.2)
          ((PowerSeries.subst F.toPowerSeries f).subst
            ![MvPowerSeries.X (0 : Fin 2),
              PowerSeries.subst (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) R)
                F.addInvX]) := by
      rw [coeff_subst_pair_right _ F.constantCoeff_addInvX, antipodeLinearMap_basisElem,
        TensorProduct.tmul_sum, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [TensorProduct.tmul_smul, map_smul, LinearMap.smul_apply, pairing₂_basisElem_tmul,
        smul_eq_mul, mul_comm]
    have hXX := PowerSeries.hasSubst_pair (S := R)
      PowerSeries.constantCoeff_X PowerSeries.constantCoeff_X
    simp_rw [hp2]
    rw [sum_antidiagonal_coeff_eq_subst_X_X, subst_diag_eq_zero F
      (MvPowerSeries.constantCoeff_X 0)
      (PowerSeries.constantCoeff_subst_eq_zero
        (MvPowerSeries.constantCoeff_X (R := R) (1 : Fin 2)) _ F.constantCoeff_addInvX)
      (by funext s; fin_cases s
          · change MvPowerSeries.subst ![PowerSeries.X, PowerSeries.X]
              (MvPowerSeries.X (0 : Fin 2)) = PowerSeries.X
            rw [MvPowerSeries.subst_X hXX, Matrix.cons_val_zero]
          · change MvPowerSeries.subst ![PowerSeries.X, PowerSeries.X]
              (PowerSeries.subst (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) R)
                F.addInvX) = F.addInvX
            rw [MvPowerSeries.subst_powerSeriesSubst hXX (PowerSeries.HasSubst.X 1),
              MvPowerSeries.subst_X hXX, Matrix.cons_val_one, Matrix.cons_val_fin_one,
              PowerSeries.X_subst])
      F.subst_X_addInvX_eq_zero, coeff_subst_zero_series]

/-- The Hopf-algebra antipode on `F.GroupRing` is definitionally `antipodeLinearMap F`. -/
theorem antipode_eq_antipodeLinearMap (F : FormalGroup R) :
    HopfAlgebra.antipode R (A := F.GroupRing) = antipodeLinearMap F := rfl

/-- Applying `antipodeLinearMap F` evaluates the Hopf-algebra antipode on `F.GroupRing`. -/
@[simp, grind =]
theorem antipodeLinearMap_apply (F : FormalGroup R) (x : F.GroupRing) :
    antipodeLinearMap F x = HopfAlgebra.antipode R x := rfl

/-- Explicit basis expansion of the Hopf-algebra antipode on `basisElem F k`. -/
@[simp, grind =]
theorem antipode_basisElem (F : FormalGroup R) (k : ℕ) :
    HopfAlgebra.antipode R (basisElem F k) =
      ∑ n ∈ Finset.range (k + 1), PowerSeries.coeff k (F.addInvX ^ n) • basisElem F n := by
  change antipodeLinearMap F (basisElem F k) = _
  exact antipodeLinearMap_basisElem F k

/-- **Univariate substitution transport**: pairing `HopfAlgebra.antipode R x` against `f ∈ R⟦X⟧`
equals pairing `x` against `f(i_F(X))`. -/
theorem pairing_antipode (F : FormalGroup R) (x : F.GroupRing) (f : PowerSeries R) :
    pairing F (HopfAlgebra.antipode R x) f = pairing F x (PowerSeries.subst F.addInvX f) :=
  pairing_antipodeLinearMap F x f

/-- **Commutativity criterion**: the formal group ring `F.GroupRing` is commutative if and only if
the formal group law `F` is commutative (`F(X, Y) = F(Y, X)`). -/
theorem mul_comm_iff_isComm {F : FormalGroup R} :
    (∀ x y : F.GroupRing, x * y = y * x) ↔ F.IsComm := by
  refine ⟨fun hcomm ↦ ⟨MvPowerSeries.ext fun d ↦ ?_⟩, fun hcomm ↦ ?_⟩
  · rw [MvPowerSeries.coeff_subst_X_one_X_zero]
    have hd : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
      ext s; fin_cases s <;> simp
    conv_lhs => rw [hd]
    rcases Nat.eq_zero_or_pos (d 0) with hd0 | hd0
    · simp only [hd0, Finsupp.single_zero, _root_.zero_add, _root_.add_zero]
      rw [← MvPowerSeries.coeff_subst_zero_X, ← MvPowerSeries.coeff_subst_X_zero,
        F.zero_add PowerSeries.HasSubst.X', F.add_zero PowerSeries.HasSubst.X']
    · rcases Nat.eq_zero_or_pos (d 1) with hd1 | hd1
      · simp only [hd1, Finsupp.single_zero, _root_.zero_add, _root_.add_zero]
        rw [← MvPowerSeries.coeff_subst_X_zero, ← MvPowerSeries.coeff_subst_zero_X,
          F.add_zero PowerSeries.HasSubst.X', F.zero_add PowerSeries.HasSubst.X']
      · rw [← coeff_one_basisElem_mul F hd0 hd1, ← coeff_one_basisElem_mul F hd1 hd0,
          hcomm (basisElem F (d 0)) (basisElem F (d 1))]
  · intro x y
    exact @mul_comm F.GroupRing (instCommRing F).toCommMagma x y

/-- **Unconditional antipode involution**: without assuming `F` to be commutative, applying the
antipode twice on `F.GroupRing` is the identity. -/
@[simp, grind =]
theorem antipode_antipode (F : FormalGroup R) (x : F.GroupRing) :
    HopfAlgebra.antipode R (HopfAlgebra.antipode R x) = x := by
  apply ext_pairing; intro f
  rw [pairing_antipode, pairing_antipode,
    PowerSeries.subst_comp_subst_apply F.hasSubst_addInvX F.hasSubst_addInvX,
    F.subst_addInvX_addInvX, PowerSeries.X_subst]

/-- When `F` is commutative, the antipode upgrades to an involutive `R`-bialgebra automorphism
`F.GroupRing ≃ₐc[R] F.GroupRing`. -/
def antipodeBialgEquiv (F : FormalGroup R) [F.IsComm] :
    F.GroupRing ≃ₐc[R] F.GroupRing :=
  BialgEquiv.ofBialgHom
    (TauCeti.HopfAlgebra.antipodeBialgHom (R := R) (A := F.GroupRing))
    (TauCeti.HopfAlgebra.antipodeBialgHom (R := R) (A := F.GroupRing))
    (BialgHom.ext fun x ↦ by
      rw [BialgHom.comp_apply, BialgHom.id_apply, TauCeti.HopfAlgebra.antipodeBialgHom_apply,
        TauCeti.HopfAlgebra.antipodeBialgHom_apply, antipode_antipode])
    (BialgHom.ext fun x ↦ by
      rw [BialgHom.comp_apply, BialgHom.id_apply, TauCeti.HopfAlgebra.antipodeBialgHom_apply,
        TauCeti.HopfAlgebra.antipodeBialgHom_apply, antipode_antipode])

/-- Evaluating `antipodeBialgEquiv F` applies the Hopf-algebra antipode on `F.GroupRing`. -/
@[simp, grind =]
theorem antipodeBialgEquiv_apply (F : FormalGroup R) [F.IsComm] (x : F.GroupRing) :
    antipodeBialgEquiv F x = HopfAlgebra.antipode R x := by
  change (TauCeti.HopfAlgebra.antipodeBialgHom (R := R) (A := F.GroupRing)) x = _
  exact TauCeti.HopfAlgebra.antipodeBialgHom_apply x

/-- The antipode bialgebra automorphism `antipodeBialgEquiv F` is self-inverse. -/
@[simp, grind =]
theorem antipodeBialgEquiv_symm (F : FormalGroup R) [F.IsComm] :
    (antipodeBialgEquiv F).symm = antipodeBialgEquiv F := by
  apply BialgEquiv.ext; intro x
  rw [antipodeBialgEquiv, BialgEquiv.ofBialgHom_symm]

end GroupRing

/-! ### 2. Concrete Commutative and Noncommutative Formal Group Ring Witnesses -/

section Witnesses

private lemma monomial_X0_mul_X1_sq {A : Type*} [CommSemiring A] :
    (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) A) * MvPowerSeries.X 1 ^ 2 =
      MvPowerSeries.monomial (Finsupp.single 0 1 + Finsupp.single 1 2) 1 := by
  ext d
  rw [MvPowerSeries.coeff_monomial,
    show (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) A) * MvPowerSeries.X 1 ^ 2 =
      ((MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) A) :
        MvPowerSeries (Fin 2) A) by simp,
    MvPolynomial.coeff_coe]
  have hp : (MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) A) =
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 2) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hp, MvPolynomial.coeff_monomial]
  by_cases hd : d = Finsupp.single 0 1 + Finsupp.single 1 2
  · subst hd; simp
  · rw [ite_eq_right hd, ite_eq_right (Ne.symm hd)]

/-- Concrete noncommutative one-dimensional formal group law
`F(X, Y) = X + Y + ε X Y^2` over the nontrivial ring `DualNumber (ZMod 2)`, where `ε^2 = 0` and
`2 = 0`. -/
def noncommDualZMod2 : FormalGroup (DualNumber (ZMod 2)) where
  toPowerSeries :=
    MvPowerSeries.X 0 + MvPowerSeries.X 1 +
      MvPowerSeries.C (ε : DualNumber (ZMod 2)) * (MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 2)
  zero_constantCoeff := by simp
  lin_coeff_X := by
    have hmon := monomial_X0_mul_X1_sq (A := DualNumber (ZMod 2))
    simp [MvPowerSeries.coeff_index_single_X, MvPowerSeries.coeff_C_mul, hmon,
      MvPowerSeries.coeff_monomial,
      show Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 0 1 + Finsupp.single 1 2 from
        fun h ↦ by simpa using congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) h]
  lin_coeff_Y := by
    have hmon := monomial_X0_mul_X1_sq (A := DualNumber (ZMod 2))
    simp [MvPowerSeries.coeff_index_single_X, MvPowerSeries.coeff_C_mul, hmon,
      MvPowerSeries.coeff_monomial,
      show Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 + Finsupp.single 1 2 from
        fun h ↦ by simpa using congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h]
  assoc := by
    have hmon := monomial_X0_mul_X1_sq (A := DualNumber (ZMod 2))
    set G : MvPowerSeries (Fin 2) (DualNumber (ZMod 2)) :=
      MvPowerSeries.C (ε : DualNumber (ZMod 2)) * (MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 2)
    have hG (d e : Fin 2 →₀ ℕ) : MvPowerSeries.coeff d G * MvPowerSeries.coeff e G = 0 := by
      simp only [G, MvPowerSeries.coeff_C_mul]
      set a := MvPowerSeries.coeff d
        ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (DualNumber (ZMod 2))) * MvPowerSeries.X 1 ^ 2)
      set b := MvPowerSeries.coeff e
        ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (DualNumber (ZMod 2))) * MvPowerSeries.X 1 ^ 2)
      calc (ε * a) * (ε * b) = (ε * ε) * (a * b) := by ring
        _ = 0 := by rw [DualNumber.eps_mul_eps, zero_mul]
    let Y₀ : MvPowerSeries (Fin 3) (DualNumber (ZMod 2)) := MvPowerSeries.X 0
    let Y₁ : MvPowerSeries (Fin 3) (DualNumber (ZMod 2)) := MvPowerSeries.X 1
    let Y₂ : MvPowerSeries (Fin 3) (DualNumber (ZMod 2)) := MvPowerSeries.X 2
    have h01 : MvPowerSeries.HasSubst ![Y₀, Y₁] :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp [Y₀, Y₁]
    have h12 : MvPowerSeries.HasSubst ![Y₁, Y₂] :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp [Y₁, Y₂]
    have hL : MvPowerSeries.HasSubst ![Y₀ + Y₁, Y₂] :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp [Y₀, Y₁, Y₂]
    have hR : MvPowerSeries.HasSubst ![Y₀, Y₁ + Y₂] :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp [Y₀, Y₁, Y₂]
    have hspan (u : MvPowerSeries (Fin 3) (DualNumber (ZMod 2))) (e : Fin 3 →₀ ℕ) :
        MvPowerSeries.coeff e (MvPowerSeries.C (ε : DualNumber (ZMod 2)) * u) ∈
          Ideal.span (Set.range fun d ↦ MvPowerSeries.coeff d G) := by
      rw [MvPowerSeries.coeff_C_mul, mul_comm]
      refine Ideal.mul_mem_left _ _
        (Ideal.subset_span ⟨Finsupp.single 0 1 + Finsupp.single 1 2, ?_⟩)
      simp only [G, MvPowerSeries.coeff_C_mul, hmon, MvPowerSeries.coeff_monomial_same, mul_one]
    have hG_subst (u v : MvPowerSeries (Fin 3) (DualNumber (ZMod 2)))
        (huv : MvPowerSeries.HasSubst ![u, v]) :
        G.subst ![u, v] = MvPowerSeries.C (ε : DualNumber (ZMod 2)) * (u * v ^ 2) := by
      simp [G, MvPowerSeries.subst_mul huv, MvPowerSeries.subst_pow huv,
        MvPowerSeries.subst_X huv, MvPowerSeries.subst_C]
    have hsub01 : (MvPowerSeries.X 0 + MvPowerSeries.X 1 + G).subst ![Y₀, Y₁] =
        Y₀ + Y₁ + G.subst ![Y₀, Y₁] := by
      simp [MvPowerSeries.subst_add h01, MvPowerSeries.subst_X h01]
    have hsub12 : (MvPowerSeries.X 0 + MvPowerSeries.X 1 + G).subst ![Y₁, Y₂] =
        Y₁ + Y₂ + G.subst ![Y₁, Y₂] := by
      simp [MvPowerSeries.subst_add h12, MvPowerSeries.subst_X h12]
    rw [hsub01, hsub12,
      MvPowerSeries.subst_X_add_X_add_eq hG hL
        (fun e ↦ by rw [add_sub_cancel_left, hG_subst Y₀ Y₁ h01]; exact hspan _ e)
        (fun e ↦ by simp [Y₂]),
      MvPowerSeries.subst_X_add_X_add_eq hG hR
        (fun e ↦ by simp [Y₀])
        (fun e ↦ by rw [add_sub_cancel_left, hG_subst Y₁ Y₂ h12]; exact hspan _ e),
      hG_subst Y₀ Y₁ h01, hG_subst (Y₀ + Y₁) Y₂ hL, hG_subst Y₁ Y₂ h12, hG_subst Y₀ (Y₁ + Y₂) hR]
    have hchar : (2 : MvPowerSeries (Fin 3) (DualNumber (ZMod 2))) = 0 := by
      have h2 : (2 : DualNumber (ZMod 2)) = 0 := by ext <;> decide
      rw [show (2 : MvPowerSeries (Fin 3) (DualNumber (ZMod 2))) = MvPowerSeries.C 2 from
        (map_ofNat MvPowerSeries.C 2).symm, h2, map_zero]
    calc Y₀ + Y₁ + MvPowerSeries.C ε * (Y₀ * Y₁ ^ 2) + Y₂ +
          MvPowerSeries.C ε * ((Y₀ + Y₁) * Y₂ ^ 2)
        = Y₀ + (Y₁ + Y₂ + MvPowerSeries.C ε * (Y₁ * Y₂ ^ 2)) +
            MvPowerSeries.C ε * (Y₀ * (Y₁ ^ 2 + Y₂ ^ 2)) := by ring
      _ = Y₀ + (Y₁ + Y₂ + MvPowerSeries.C ε * (Y₁ * Y₂ ^ 2)) +
            MvPowerSeries.C ε * (Y₀ * (Y₁ + Y₂) ^ 2) := by
          have hsq : (Y₁ + Y₂) ^ 2 = Y₁ ^ 2 + Y₂ ^ 2 := by
            calc (Y₁ + Y₂) ^ 2 = Y₁ ^ 2 + Y₂ ^ 2 + 2 * (Y₁ * Y₂) := by ring
              _ = Y₁ ^ 2 + Y₂ ^ 2 := by rw [hchar, zero_mul, _root_.add_zero]
          rw [hsq]

/-- The formal group law `F(X, Y) = X + Y + ε X Y^2` over `DualNumber (ZMod 2)` is not
commutative. -/
theorem not_isComm_noncommDualZMod2 : ¬ noncommDualZMod2.IsComm := by
  intro hcomm
  have hmon := monomial_X0_mul_X1_sq (A := DualNumber (ZMod 2))
  have h := FormalGroup.IsComm.comm (F := noncommDualZMod2)
  set d₁₂ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 2
  set d₂₁ : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1
  have hc := congrArg (MvPowerSeries.coeff d₁₂) h
  rw [MvPowerSeries.coeff_subst_X_one_X_zero] at hc
  have hd : Finsupp.single (0 : Fin 2) (d₁₂ 1) + Finsupp.single 1 (d₁₂ 0) = d₂₁ := by
    ext s; fin_cases s <;> simp [d₁₂, d₂₁]
  rw [hd] at hc
  have hX_zero (d : Fin 2 →₀ ℕ) (s : Fin 2) (hs : d.degree ≠ 1) :
      MvPowerSeries.coeff d
        (MvPowerSeries.X s : MvPowerSeries (Fin 2) (DualNumber (ZMod 2))) = 0 := by
    rw [MvPowerSeries.coeff_X, ite_eq_right]
    rintro rfl; simp at hs
  have hL : MvPowerSeries.coeff d₁₂ noncommDualZMod2.toPowerSeries = ε := by
    simp only [noncommDualZMod2, map_add, MvPowerSeries.coeff_C_mul, hmon]
    rw [hX_zero d₁₂ 0 (by simp [d₁₂]), hX_zero d₁₂ 1 (by simp [d₁₂]), _root_.zero_add,
      _root_.zero_add, MvPowerSeries.coeff_monomial_same, mul_one]
  have hR : MvPowerSeries.coeff d₂₁ noncommDualZMod2.toPowerSeries = 0 := by
    simp only [noncommDualZMod2, map_add, MvPowerSeries.coeff_C_mul, hmon]
    rw [hX_zero d₂₁ 0 (by simp [d₂₁]), hX_zero d₂₁ 1 (by simp [d₂₁]), _root_.zero_add,
      _root_.zero_add, MvPowerSeries.coeff_monomial, ite_eq_right]
    · exact mul_zero _
    · intro heq
      have h0 : d₂₁ 0 = d₁₂ 0 := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) heq
      simp [d₁₂, d₂₁] at h0
  rw [hL, hR] at hc
  have hsnd := congrArg TrivSqZeroExt.snd hc
  simp at hsnd

namespace GroupRing

/-- Non-commutativity witness: the formal group ring of `noncommDualZMod2` over the nontrivial
commutative ring `DualNumber (ZMod 2)` has non-commuting elements (`β_1 * β_2 ≠ β_2 * β_1`). -/
theorem exists_mul_ne_mul_noncommDualZMod2 :
    ∃ x y : noncommDualZMod2.GroupRing, x * y ≠ y * x := by
  by_contra! hall
  exact not_isComm_noncommDualZMod2 (mul_comm_iff_isComm.mp hall)

/-- Commutative witnesses over `ℤ`: both the additive formal group ring
`(𝔾ₐ : FormalGroup ℤ).GroupRing` and the multiplicative formal group ring
`(𝔾ₘ : FormalGroup ℤ).GroupRing` are nontrivial commutative Hopf algebras. -/
theorem mul_comm_additive_and_multiplicative_int :
    Nontrivial (𝔾ₐ (R := ℤ)).GroupRing ∧
      Nontrivial (𝔾ₘ (R := ℤ)).GroupRing ∧
      (∀ x y : (𝔾ₐ (R := ℤ)).GroupRing, x * y = y * x) ∧
      (∀ x y : (𝔾ₘ (R := ℤ)).GroupRing, x * y = y * x) :=
  ⟨inferInstance, inferInstance, mul_comm_iff_isComm.mpr inferInstance,
    mul_comm_iff_isComm.mpr inferInstance⟩

end GroupRing

end Witnesses

end

end FormalGroup
