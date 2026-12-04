module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneDiskEigen
public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneDiskCarry
import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PolynomialLuroth
import Mathlib.FieldTheory.SplittingField.Construction

/-!
# Spectral Descent of the Fiber Characteristic Polynomial to `C_t[X]`

Given a `DiskTower D` over a DVR `V` and `z_t ∈ κ[X]` with `D.ρ ⟨T.Z T.t, _⟩ = C z_t`, this
module constructs a monic polynomial `Φ ∈ (D.towerSubalg T.z T.t)[X]` and an exponent `q > 0`
such that `Φ.map φ_sub = (minpoly (D.towerField T.z T.t) z_t) ^ q`.

The proof proceeds in four stages:
1. `exists_root_bijection_of_Q_splits`: matches the `D_t` simple roots `α k` of `Q_t` bijectively
   with the `D_t` residue embeddings `τ k : K_t →+* κ_Ω`.
2. `eval_Ej_mem_and_residue`: for each slice `P_j = ∏ l, (X - λ_{l,j})` of the `d` eigenvalues of
   `Mlift`, shows `E_j = π^{-E_t} P_j - Z_t` has degree `< D_t` and satisfies
   `E_j(α k) ∈ A` with residue `-ν_{k,j}`.
3. `exists_expand_Ej_over_A`: expands `E_j` in the tower monomial basis over `Ω` and inverts the
   Dedekind-invertible tower Vandermonde matrix over `A` to descend all coefficients into `A`.
4. `exists_monic_poly_towerSubalg_eq_minpoly_pow`: multiplies the `m_t` slices via the carry
   expansion (`exists_prod_Z_add_expansion`), matches the result against the tower expansion of
   `π^{-m_t E_t} Mlift.charpoly - Z_t^{m_t}` over `K[X]` via `tower_expansion_unique`, descends all
   coefficients from `K[X] ∩ A` to `V[X]`, and identifies the reduced polynomial in `C_t[X]` with
   `(minpoly K_t z_t) ^ q`.
-/

namespace Polynomial.PlaneFibration

open scoped Polynomial

section Spectrum

variable {V K κ : Type*}
  [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [Field K] [Algebra V K] [IsFractionRing V K]
  [Field κ] [CharZero κ]

private theorem residue_eq_zero_iff_val_lt_one {Ω : Type*} [Field Ω]
    (A : ValuationSubring Ω) (a : A) :
    IsLocalRing.residue A a = 0 ↔ A.valuation (a : Ω) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, A.valuation_lt_one_iff]

private theorem eval_finset_sum_spec {Ω ι : Type*} [CommRing Ω] (s : Finset ι)
    (f : ι → Ω[X]) (x : Ω) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Polynomial.eval_add, ih]

private theorem map_monomProd_poly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (e : ℕ → ℕ) (P : ℕ → R[X]) (t n : ℕ) :
    (monomProd e P t n).map φ = monomProd e (fun i ↦ (P i).map φ) t n := by
  change (Polynomial.mapRingHom φ) (monomProd e P t n) = _
  rw [map_monomProd]; rfl

private theorem map_C_inv_pow {Ω : Type*} [Field Ω] {D : DvrPlaneRing V K κ}
    (ιK : K[X] →+* Ω) (m : ℕ) :
    ιK (Polynomial.C ((algebraMap V K (D.π ^ m))⁻¹)) =
      (ιK (Polynomial.C (algebraMap V K D.π)) ^ m)⁻¹ := by
  have h : ιK (Polynomial.C ((algebraMap V K (D.π ^ m))⁻¹)) *
      (ιK (Polynomial.C (algebraMap V K D.π)) ^ m) = 1 := by
    rw [← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_mul,
      inv_mul_cancel₀ (by rw [map_pow]; exact pow_ne_zero m D.πK_ne_zero), map_one, map_one]
  exact eq_inv_of_mul_eq_one_left h

private theorem eval_prod_X_sub_C {Ω ι : Type*} [CommRing Ω] (s : Finset ι)
    (a : ι → Ω) (x : Ω) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (a i))).eval x = ∏ i ∈ s, (x - a i) := by
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ ↦ by
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

private theorem monomProd_eval_eq_eval_monomProd {Ω : Type*} [CommRing Ω]
    (e : ℕ → ℕ) (P : ℕ → Ω[X]) (t n : ℕ) (x : Ω) :
    (monomProd e P t n).eval x = monomProd e (fun i ↦ (P i).eval x) t n := by
  rw [monomProd_eq, monomProd_eq, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ ↦ by rw [Polynomial.eval_pow]

private theorem Z_map_natDegree_and_unit {Ω : Type*} [Field Ω]
    {D : DvrPlaneRing V K κ} (T : DiskTower D)
    (ιK : K[X] →+* Ω) (hιK : Function.Injective ιK) :
    ∀ i ≤ T.t,
      ((T.Z i).map ιK).natDegree = towerDeg T.e i ∧ IsUnit ((T.Z i).map ιK).leadingCoeff := by
  intro i hi
  have hlc_ne : (T.Z i).leadingCoeff ≠ 0 := by
    rw [T.Z_leadingCoeff hi]
    exact Polynomial.C_ne_zero.mpr
      (inv_ne_zero (by rw [map_pow]; exact pow_ne_zero _ D.πK_ne_zero))
  have hmap_lc : ((T.Z i).map ιK).leadingCoeff = ιK (T.Z i).leadingCoeff :=
    Polynomial.leadingCoeff_map_of_injective hιK (T.Z i)
  refine ⟨?_, ?_⟩
  · rw [Polynomial.natDegree_map_eq_of_injective hιK, T.Z_natDegree hi]
  · rw [hmap_lc]
    exact isUnit_iff_ne_zero.mpr fun h0 ↦ hlc_ne (hιK (h0.trans (map_zero ιK).symm))

private theorem Z_natDegree_and_unit_K {D : DvrPlaneRing V K κ} (T : DiskTower D) :
    ∀ i ≤ T.t, (T.Z i).natDegree = towerDeg T.e i ∧ IsUnit (T.Z i).leadingCoeff := by
  intro i hi
  refine ⟨T.Z_natDegree hi, ?_⟩
  rw [T.Z_leadingCoeff hi]
  exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr
    (inv_ne_zero (by rw [map_pow]; exact pow_ne_zero _ D.πK_ne_zero)))

private theorem towerHom_monomProd_le {L : Type*} [Field L]
    {D : DvrPlaneRing V K κ} (T : DiskTower D)
    (σ : D.towerField T.z T.t →+* L)
    (zL : ℕ → L)
    (hzL : ∀ i (hi : i < T.t),
      σ ⟨algebraMap κ[X] (RatFunc κ) (T.z i), D.mem_towerField_of_lt T.z hi⟩ = zL i)
    {m : ℕ} (hm : m ≤ T.t) (n : ℕ)
    (hmem : algebraMap κ[X] (RatFunc κ) (monomProd T.e T.z m n) ∈ D.towerField T.z T.t) :
    σ ⟨algebraMap κ[X] (RatFunc κ) (monomProd T.e T.z m n), hmem⟩ =
      monomProd T.e zL m n := by
  have heq : (⟨algebraMap κ[X] (RatFunc κ) (monomProd T.e T.z m n), hmem⟩ :
        D.towerField T.z T.t) =
      ∏ i : Fin m,
        (⟨algebraMap κ[X] (RatFunc κ) (T.z i.1),
          D.mem_towerField_of_lt T.z (lt_of_lt_of_le i.2 hm)⟩ : D.towerField T.z T.t) ^
          towerDigit T.e i.1 n := by
    apply Subtype.ext; dsimp only
    rw [monomProd_eq, map_prod, SubmonoidClass.coe_finsetProd,
      ← Fin.prod_univ_eq_prod_range (fun i ↦ algebraMap κ[X] (RatFunc κ)
        (T.z i ^ towerDigit T.e i n))]
    refine Finset.prod_congr rfl fun i _ ↦ by simp [map_pow]
  rw [heq, map_prod, monomProd_eq,
    ← Fin.prod_univ_eq_prod_range (fun i ↦ zL i ^ towerDigit T.e i n)]
  refine Finset.prod_congr rfl fun i _ ↦ by rw [map_pow, hzL i.1 (lt_of_lt_of_le i.2 hm)]

/-! ### 1. Bijection Between Roots of `Q_t` and Residue Embeddings `τ_k` -/

/-- If `Q_t` splits over `Ω`, its `D_t` simple roots `α k` match bijectively with the `D_t`
residue embeddings `τ k : K_t →+* κ_Ω` via `τ k (z_i) = ψ(Z_i(α k))` (`i < T.t`). -/
private theorem exists_root_bijection_of_Q_splits {Ω : Type*} [Field Ω]
    (D : DvrPlaneRing V K κ) (T : DiskTower D)
    (ιK : K[X] →+* Ω) (A : ValuationSubring Ω)
    (hA_V : ∀ p : V[X], ιK (p.map (algebraMap V K)) ∈ A)
    (hA_lt : ∀ p : V[X],
      A.valuation (ιK (p.map (algebraMap V K))) < 1 ↔ Polynomial.C D.π ∣ p)
    (hπ_ne : A.valuation (ιK (Polynomial.C (algebraMap V K D.π))) ≠ 0)
    (hπ_lt : A.valuation (ιK (Polynomial.C (algebraMap V K D.π))) < 1)
    (φ : D.K0 →+* IsLocalRing.ResidueField A)
    (hφ : ∀ p : V[X], φ (D.ι (p.map D.res)) =
      IsLocalRing.residue A ⟨ιK (p.map (algebraMap V K)), hA_V p⟩)
    (τ : Fin (towerDeg T.e T.t) → (D.towerField T.z T.t →+* IsLocalRing.ResidueField A))
    (hτ_surj : ∀ σ : D.towerField T.z T.t →+* IsLocalRing.ResidueField A,
      (∀ c : D.K0, σ (algebraMap D.K0 _ c) = φ c) → ∃ k, σ = τ k)
    (hQ_split : ((T.Q T.t).map (ιK.comp (Polynomial.mapRingHom (algebraMap V K)))).Splits) :
    let ιV := ιK.comp (Polynomial.mapRingHom (algebraMap V K))
    let Dt := towerDeg T.e T.t
    ∃ (α : Fin Dt → Ω)
      (hα_mem : ∀ k : Fin Dt, ∀ i ≤ T.t, ((T.Z i).map ιK).eval (α k) ∈ A),
      (∀ k : Fin Dt, ((T.Z T.t).map ιK).eval (α k) = 0) ∧
      (∀ k : Fin Dt, ∀ i (hi : i < T.t),
        τ k ⟨algebraMap κ[X] (RatFunc κ) (T.z i), D.mem_towerField_of_lt T.z hi⟩ =
          IsLocalRing.residue A ⟨((T.Z i).map ιK).eval (α k), hα_mem k i (le_of_lt hi)⟩) ∧
      (T.Q T.t).map ιV = ∏ k : Fin Dt, (Polynomial.X - Polynomial.C (α k)) := by
  classical
  intro ιV Dt
  let ψ := IsLocalRing.residue A
  let QΩ : Ω[X] := (T.Q T.t).map ιV
  let πΩ : Ω := ιK (Polynomial.C (algebraMap V K D.π))
  let Et : ℕ := towerExp T.e T.r T.t
  have hQ_monic : QΩ.Monic := (T.Q_monic le_rfl).map ιV
  obtain ⟨hQ_nodup, hQ_card⟩ :=
    Q_roots_nodup_and_card T ιK A hA_V hA_lt hπ_ne hπ_lt hQ_split
  have hQ_eq : QΩ = Polynomial.C (πΩ ^ Et) * (T.Z T.t).map ιK := by
    have h1 := congrArg (Polynomial.map ιK) (T.embedV_Q le_rfl)
    simp only [D.embedV_apply, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map] at h1
    have hπ : ιK (Polynomial.C (algebraMap V K (D.π ^ Et))) = πΩ ^ Et := by
      rw [map_pow, map_pow, map_pow]
    rw [hπ] at h1
    exact h1.symm
  have hπ_ne0 : πΩ ≠ 0 := fun h0 ↦ hπ_ne (by change A.valuation πΩ = 0; rw [h0, map_zero])
  let Rset : Finset Ω := QΩ.roots.toFinset
  have hRset_card : Rset.card = Dt := by
    rw [Multiset.toFinset_card_of_nodup hQ_nodup, hQ_card]
  have hr_Zt : ∀ r : Rset, ((T.Z T.t).map ιK).eval r.1 = 0 := by
    intro r
    have h0 : QΩ.eval r.1 = 0 :=
      (Polynomial.mem_roots hQ_monic.ne_zero).mp (Multiset.mem_toFinset.mp r.2)
    rw [hQ_eq, Polynomial.eval_mul, Polynomial.eval_C] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero Et hπ_ne0)
  have hr_mem : ∀ r : Rset, ∀ i ≤ T.t, ((T.Z i).map ιK).eval r.1 ∈ A := fun r ↦
    evalZ_mem_of_evalZt_mem T ιK A hA_V hπ_lt ((hr_Zt r).symm ▸ zero_mem A)
  let σr : Rset → (D.towerField T.z T.t →+* IsLocalRing.ResidueField A) := fun r ↦
    Classical.choose (exists_residueTowerHom T ιK A hA_V hπ_lt φ hφ (hr_mem r) T.t le_rfl)
  have hσr_K0 : ∀ r (c : D.K0), σr r (algebraMap D.K0 _ c) = φ c := fun r ↦
    (Classical.choose_spec
      (exists_residueTowerHom T ιK A hA_V hπ_lt φ hφ (hr_mem r) T.t le_rfl)).1
  have hσr_z : ∀ r i (hi : i < T.t),
      σr r ⟨algebraMap κ[X] (RatFunc κ) (T.z i), D.mem_towerField_of_lt T.z hi⟩ =
        ψ ⟨((T.Z i).map ιK).eval r.1, hr_mem r i (le_of_lt hi)⟩ := fun r ↦
    (Classical.choose_spec
      (exists_residueTowerHom T ιK A hA_V hπ_lt φ hφ (hr_mem r) T.t le_rfl)).2
  let g : Rset → Fin Dt := fun r ↦ Classical.choose (hτ_surj (σr r) (hσr_K0 r))
  have hg_spec : ∀ r : Rset, σr r = τ (g r) :=
    fun r ↦ Classical.choose_spec (hτ_surj (σr r) (hσr_K0 r))
  have hg_inj : Function.Injective g := by
    intro r₁ r₂ hge
    have hσ_eq : σr r₁ = σr r₂ := by rw [hg_spec r₁, hg_spec r₂, hge]
    have hagree : ∀ i (hi : i < T.t),
        ψ ⟨((T.Z i).map ιK).eval r₁.1, hr_mem r₁ i (le_of_lt hi)⟩ =
        ψ ⟨((T.Z i).map ιK).eval r₂.1, hr_mem r₂ i (le_of_lt hi)⟩ := fun i hi ↦ by
      rw [← hσr_z r₁ i hi, ← hσr_z r₂ i hi, hσ_eq]
    have hdiff := valuation_evalZ_sub_mul_pow T ιK A hA_V hA_lt hπ_ne hπ_lt
      (hr_mem r₁) (hr_mem r₂) le_rfl hagree T.t le_rfl
    rw [hr_Zt r₁, hr_Zt r₂, sub_self, map_zero, zero_mul] at hdiff
    exact Subtype.ext (sub_eq_zero.mp ((Valuation.zero_iff A.valuation).mp hdiff.symm))
  let e : Rset ≃ Fin Dt := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hg_inj, by rw [Fintype.card_coe, hRset_card, Fintype.card_fin]⟩)
  let α : Fin Dt → Ω := fun k ↦ (e.symm k).1
  refine ⟨α, fun k ↦ hr_mem (e.symm k), fun k ↦ hr_Zt (e.symm k), fun k i hi ↦ ?_, ?_⟩
  · have hτk : τ k = σr (e.symm k) := by
      rw [hg_spec (e.symm k), show g (e.symm k) = k from e.apply_symm_apply k]
    rw [hτk, hσr_z (e.symm k) i hi]
  · have hprod_roots : QΩ = (QΩ.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod :=
      hQ_split.eq_prod_roots_of_monic hQ_monic
    have hprod_finset : QΩ = ∏ r ∈ Rset, (Polynomial.X - Polynomial.C r) := by
      rw [hprod_roots]
      change (QΩ.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod =
        (Rset.val.map fun a ↦ Polynomial.X - Polynomial.C a).prod
      congr 2
      change QΩ.roots.Nodup at hQ_nodup
      exact (hQ_nodup.dedup).symm.trans (Multiset.toFinset_val QΩ.roots).symm
    change QΩ = _
    rw [hprod_finset, ← Finset.prod_coe_sort Rset]
    exact (Equiv.prod_comp e.symm fun r : Rset ↦ Polynomial.X - Polynomial.C r.1).symm

/-! ### 2. Residue Evaluation of Each Eigenvalue Slice `E_j = π^{-E_t} P_j - Z_t` -/

/-- For a slice `lam_j : Fin Dt → Ω` matching each `α l` on `Z_i` (`i < T.t`), the normalized
difference `E_j = C ((π_Ω^{E_t})⁻¹) * ∏ l, (X - C (lam_j l)) - Z_t` vanishes in degree
`≥ D_t` and satisfies `E_j(α k) ∈ A` with residue `-ψ(Z_t(lam_j k))` for every `k : Fin Dt`. -/
private theorem eval_Ej_mem_and_residue {Ω : Type*} [Field Ω]
    (D : DvrPlaneRing V K κ) (T : DiskTower D)
    (ιK : K[X] →+* Ω) (A : ValuationSubring Ω)
    (hA_V : ∀ p : V[X], ιK (p.map (algebraMap V K)) ∈ A)
    (hA_lt : ∀ p : V[X],
      A.valuation (ιK (p.map (algebraMap V K))) < 1 ↔ Polynomial.C D.π ∣ p)
    (hπ_ne : A.valuation (ιK (Polynomial.C (algebraMap V K D.π))) ≠ 0)
    (hπ_lt : A.valuation (ιK (Polynomial.C (algebraMap V K D.π))) < 1)
    (φ : D.K0 →+* IsLocalRing.ResidueField A)
    (τ : Fin (towerDeg T.e T.t) → (D.towerField T.z T.t →+* IsLocalRing.ResidueField A))
    (hτ_inj : Function.Injective τ)
    (hτ_K0 : ∀ k (c : D.K0), τ k (algebraMap D.K0 _ c) = φ c)
    (α : Fin (towerDeg T.e T.t) → Ω)
    (hα_mem : ∀ k, ∀ i ≤ T.t, ((T.Z i).map ιK).eval (α k) ∈ A)
    (hα_Zt : ∀ k, ((T.Z T.t).map ιK).eval (α k) = 0)
    (hα_τ : ∀ k i (hi : i < T.t),
      τ k ⟨algebraMap κ[X] (RatFunc κ) (T.z i), D.mem_towerField_of_lt T.z hi⟩ =
        IsLocalRing.residue A ⟨((T.Z i).map ιK).eval (α k), hα_mem k i (le_of_lt hi)⟩)
    (hQ_prod : (T.Q T.t).map (ιK.comp (Polynomial.mapRingHom (algebraMap V K))) =
      ∏ k : Fin (towerDeg T.e T.t), (Polynomial.X - Polynomial.C (α k)))
    (lam_j : Fin (towerDeg T.e T.t) → Ω)
    (hlam_mem : ∀ l, ∀ i ≤ T.t, ((T.Z i).map ιK).eval (lam_j l) ∈ A)
    (hlam_τ : ∀ l i (hi : i < T.t),
      τ l ⟨algebraMap κ[X] (RatFunc κ) (T.z i), D.mem_towerField_of_lt T.z hi⟩ =
        IsLocalRing.residue A ⟨((T.Z i).map ιK).eval (lam_j l), hlam_mem l i (le_of_lt hi)⟩) :
    let πΩ := ιK (Polynomial.C (algebraMap V K D.π))
    let Et := towerExp T.e T.r T.t
    let P_j : Ω[X] := ∏ l : Fin (towerDeg T.e T.t), (Polynomial.X - Polynomial.C (lam_j l))
    let E_j : Ω[X] := Polynomial.C ((πΩ ^ Et)⁻¹) * P_j - (T.Z T.t).map ιK
    (∀ m ≥ towerDeg T.e T.t, E_j.coeff m = 0) ∧
    ∃ hmem : ∀ k : Fin (towerDeg T.e T.t), E_j.eval (α k) ∈ A,
      ∀ k : Fin (towerDeg T.e T.t),
        IsLocalRing.residue A ⟨E_j.eval (α k), hmem k⟩ =
          - IsLocalRing.residue A
              ⟨((T.Z T.t).map ιK).eval (lam_j k), hlam_mem k T.t le_rfl⟩ := by
  classical
  intro πΩ Et P_j E_j
  let ψ := IsLocalRing.residue A
  let v := A.valuation
  let Dt := towerDeg T.e T.t
  let ιV := ιK.comp (Polynomial.mapRingHom (algebraMap V K))
  let QΩ : Ω[X] := (T.Q T.t).map ιV
  have hπ_ne0 : πΩ ≠ 0 := fun h0 ↦ hπ_ne (by change A.valuation πΩ = 0; rw [h0, map_zero])
  have hZt_eq : (T.Z T.t).map ιK = Polynomial.C ((πΩ ^ Et)⁻¹) * QΩ := by
    have h1 := congrArg (Polynomial.map ιK) (T.Z_eq_C_inv_mul_embedV_Q le_rfl)
    simp only [D.embedV_apply, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map] at h1
    rw [map_C_inv_pow ιK Et] at h1
    exact h1
  have hEj_eq : E_j = Polynomial.C ((πΩ ^ Et)⁻¹) * (P_j - QΩ) := by
    dsimp only [E_j]; rw [hZt_eq]; ring
  -- Part 1: `E_j` vanishes in degree `≥ D_t`
  have hEj_deg : ∀ m ≥ Dt, E_j.coeff m = 0 := by
    intro m hm
    rw [hEj_eq, Polynomial.coeff_C_mul, Polynomial.coeff_sub]
    have hP_monic : P_j.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun l _ ↦ Polynomial.monic_X_sub_C (lam_j l)
    have hP_deg : P_j.natDegree = Dt := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun l _ ↦ Polynomial.monic_X_sub_C (lam_j l)]
      simp [Dt]
    have hQ_monic : QΩ.Monic := (T.Q_monic le_rfl).map ιV
    have hQ_deg : QΩ.natDegree = Dt := by
      rw [Polynomial.Monic.natDegree_map (T.Q_monic le_rfl), T.Q_natDegree le_rfl]
    rcases eq_or_lt_of_le hm with rfl | hgt
    · have hPc : P_j.coeff Dt = 1 := by rw [← hP_deg]; exact hP_monic.leadingCoeff
      have hQc : QΩ.coeff Dt = 1 := by rw [← hQ_deg]; exact hQ_monic.leadingCoeff
      rw [hPc, hQc, sub_self, mul_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP_deg.symm ▸ hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hQ_deg.symm ▸ hgt), sub_self, mul_zero]
  -- Part 2: Same-fiber distance bound `v(α l - lam_j l) ≤ v(πΩ)^{s_t}`
  have hsame : ∀ l : Fin Dt, v (α l - lam_j l) ≤ v πΩ ^ towerJumpSum T.r T.t := by
    intro l
    have hagree : ∀ i (hi : i < T.t),
        ψ ⟨((T.Z i).map ιK).eval (α l), hα_mem l i (le_of_lt hi)⟩ =
        ψ ⟨((T.Z i).map ιK).eval (lam_j l), hlam_mem l i (le_of_lt hi)⟩ := fun i hi ↦ by
      rw [← hα_τ l i hi, hlam_τ l i hi]
    have hdiff := valuation_evalZ_sub_mul_pow T ιK A hA_V hA_lt hπ_ne hπ_lt
      (hα_mem l) (hlam_mem l) le_rfl hagree T.t le_rfl
    rw [hα_Zt l, zero_sub, Valuation.map_neg A.valuation _] at hdiff
    rw [← hdiff]
    have hle1 : v (((T.Z T.t).map ιK).eval (lam_j l)) ≤ 1 :=
      (A.valuation_le_one_iff _).mpr (hlam_mem l T.t le_rfl)
    calc v (((T.Z T.t).map ιK).eval (lam_j l)) * v πΩ ^ towerJumpSum T.r T.t
        ≤ 1 * v πΩ ^ towerJumpSum T.r T.t := mul_le_mul_of_nonneg_right hle1 zero_le
      _ = v πΩ ^ towerJumpSum T.r T.t := one_mul _
  -- Part 3: Cross-fiber distance `v(πΩ)^{s_t} < v(α k - α l)` for `k ≠ l`
  have hcross : ∀ k l : Fin Dt, k ≠ l → v πΩ ^ towerJumpSum T.r T.t < v (α k - α l) := by
    intro k l hne
    have hex : ∃ i : ℕ, ∃ hi : i < T.t,
        ψ ⟨((T.Z i).map ιK).eval (α k), hα_mem k i (le_of_lt hi)⟩ ≠
        ψ ⟨((T.Z i).map ιK).eval (α l), hα_mem l i (le_of_lt hi)⟩ := by
      by_contra hall
      push Not at hall
      apply hne
      apply hτ_inj
      exact residueTowerHom_unique T le_rfl
        (fun c ↦ (hτ_K0 k c).trans (hτ_K0 l c).symm)
        (fun i hi ↦ by rw [hα_τ k i hi, hα_τ l i hi, hall i hi])
    let j₀ := Nat.find hex
    have hj₀_spec : ∃ hi : j₀ < T.t,
        ψ ⟨((T.Z j₀).map ιK).eval (α k), hα_mem k j₀ (le_of_lt hi)⟩ ≠
        ψ ⟨((T.Z j₀).map ιK).eval (α l), hα_mem l j₀ (le_of_lt hi)⟩ := Nat.find_spec hex
    rcases hj₀_spec with ⟨hj₀_lt, hj₀_ne⟩
    have hmin : ∀ i (hi : i < j₀),
        ψ ⟨((T.Z i).map ιK).eval (α k), hα_mem k i (le_of_lt (lt_trans hi hj₀_lt))⟩ =
        ψ ⟨((T.Z i).map ιK).eval (α l), hα_mem l i (le_of_lt (lt_trans hi hj₀_lt))⟩ := by
      intro i hi
      by_contra hne_i
      exact Nat.find_min hex hi ⟨lt_trans hi hj₀_lt, hne_i⟩
    have hval_eq := valuation_sub_eq_of_first_ne T ιK A hA_V hA_lt hπ_ne hπ_lt
      (hα_mem k) (hα_mem l) hj₀_lt hmin hj₀_ne
    rw [hval_eq]
    exact pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.mpr hπ_ne) hπ_lt
      (towerJumpSum_strictMono T.hr_pos hj₀_lt le_rfl)
  -- Part 4: Exact identity `E_j(α k) = -Z_t(lam_j k) * U * W⁻¹` with `U, W⁻¹ ∈ 1 + 𝔪_A`
  have hpoint : ∀ k : Fin Dt,
      ∃ hk : E_j.eval (α k) ∈ A,
        ψ ⟨E_j.eval (α k), hk⟩ =
          - ψ ⟨((T.Z T.t).map ιK).eval (lam_j k), hlam_mem k T.t le_rfl⟩ := by
    intro k
    let S := (Finset.univ : Finset (Fin Dt)).erase k
    have hne_S : ∀ l ∈ S, k ≠ l := fun l hl ↦ (Finset.mem_erase.mp hl).1.symm
    have hsub_ne : ∀ l ∈ S, α k - α l ≠ 0 := fun l hl h0 ↦ by
      have hlt := hcross k l (hne_S l hl)
      rw [h0, map_zero] at hlt
      exact not_lt.mpr zero_le hlt
    let u : Fin Dt → Ω := fun l ↦ (α k - lam_j l) / (α k - α l)
    let w : Fin Dt → Ω := fun l ↦ (lam_j k - α l) / (α k - α l)
    have hu_one : ∀ l ∈ S, ∃ hu : u l ∈ A, ψ ⟨u l, hu⟩ = 1 := by
      intro l hl
      have hlt : v ((α l - lam_j l) / (α k - α l)) < 1 := by
        have hb_ne : v (α k - α l) ≠ 0 := (Valuation.ne_zero_iff v).mpr (hsub_ne l hl)
        rw [map_div₀, div_eq_mul_inv]
        calc v (α l - lam_j l) * (v (α k - α l))⁻¹
            < v (α k - α l) * (v (α k - α l))⁻¹ :=
              mul_lt_mul_of_pos_right (lt_of_le_of_lt (hsame l) (hcross k l (hne_S l hl)))
                (zero_lt_iff.mpr (inv_ne_zero hb_ne))
          _ = 1 := mul_inv_cancel₀ hb_ne
      have hu_eq : u l = 1 + (α l - lam_j l) / (α k - α l) := by
        dsimp only [u]; field_simp [hsub_ne l hl]; ring
      have herr_mem : (α l - lam_j l) / (α k - α l) ∈ A :=
        (A.valuation_le_one_iff _).mp (le_of_lt hlt)
      refine ⟨hu_eq.symm ▸ add_mem (one_mem A) herr_mem, ?_⟩
      have hsplit : (⟨u l, hu_eq.symm ▸ add_mem (one_mem A) herr_mem⟩ : A) =
          1 + ⟨(α l - lam_j l) / (α k - α l), herr_mem⟩ := Subtype.ext hu_eq
      rw [hsplit, map_add, map_one, (residue_eq_zero_iff_val_lt_one A _).mpr hlt, add_zero]
    have hw_one : ∀ l ∈ S, ∃ hw : w l ∈ A, ψ ⟨w l, hw⟩ = 1 := by
      intro l hl
      have hlt : v ((lam_j k - α k) / (α k - α l)) < 1 := by
        have hb_ne : v (α k - α l) ≠ 0 := (Valuation.ne_zero_iff v).mpr (hsub_ne l hl)
        rw [map_div₀, div_eq_mul_inv, ← neg_sub (α k), Valuation.map_neg A.valuation _]
        calc v (α k - lam_j k) * (v (α k - α l))⁻¹
            < v (α k - α l) * (v (α k - α l))⁻¹ :=
              mul_lt_mul_of_pos_right (lt_of_le_of_lt (hsame k) (hcross k l (hne_S l hl)))
                (zero_lt_iff.mpr (inv_ne_zero hb_ne))
          _ = 1 := mul_inv_cancel₀ hb_ne
      have hw_eq : w l = 1 + (lam_j k - α k) / (α k - α l) := by
        dsimp only [w]; field_simp [hsub_ne l hl]; ring
      have herr_mem : (lam_j k - α k) / (α k - α l) ∈ A :=
        (A.valuation_le_one_iff _).mp (le_of_lt hlt)
      refine ⟨hw_eq.symm ▸ add_mem (one_mem A) herr_mem, ?_⟩
      have hsplit : (⟨w l, hw_eq.symm ▸ add_mem (one_mem A) herr_mem⟩ : A) =
          1 + ⟨(lam_j k - α k) / (α k - α l), herr_mem⟩ := Subtype.ext hw_eq
      rw [hsplit, map_add, map_one, (residue_eq_zero_iff_val_lt_one A _).mpr hlt, add_zero]
    let UA : A := ∏ l ∈ S, if hl : l ∈ S then ⟨u l, (hu_one l hl).1⟩ else 1
    let WA : A := ∏ l ∈ S, if hl : l ∈ S then ⟨w l, (hw_one l hl).1⟩ else 1
    have hUA_val : (UA : Ω) = ∏ l ∈ S, u l := by
      rw [SubmonoidClass.coe_finsetProd]
      exact Finset.prod_congr rfl fun l hl ↦ by simp [hl]
    have hWA_val : (WA : Ω) = ∏ l ∈ S, w l := by
      rw [SubmonoidClass.coe_finsetProd]
      exact Finset.prod_congr rfl fun l hl ↦ by simp [hl]
    have hψU : ψ UA = 1 := by
      rw [map_prod]
      refine Finset.prod_eq_one fun l hl ↦ by simp [hl, (hu_one l hl).2]
    have hψW : ψ WA = 1 := by
      rw [map_prod]
      refine Finset.prod_eq_one fun l hl ↦ by simp [hl, (hw_one l hl).2]
    have hW_val1 : v (WA : Ω) = 1 := by
      rcases A.valuation_lt_one_or_eq_one WA with hlt | heq
      · exfalso
        have h0 := (residue_eq_zero_iff_val_lt_one A WA).mpr hlt
        rw [hψW] at h0; exact one_ne_zero h0
      · exact heq
    have hW_ne0 : (WA : Ω) ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at hW_val1; exact zero_ne_one hW_val1
    have hWinv_mem : (WA : Ω)⁻¹ ∈ A := by
      rw [← A.valuation_le_one_iff, map_inv₀, hW_val1, inv_one]
    let WinvA : A := ⟨(WA : Ω)⁻¹, hWinv_mem⟩
    have hψWinv : ψ WinvA = 1 := by
      have hmul : WA * WinvA = 1 := Subtype.ext (mul_inv_cancel₀ hW_ne0)
      have h1 := congrArg ψ hmul
      rw [map_mul, map_one, hψW, one_mul] at h1
      exact h1
    have hEj_eval : E_j.eval (α k) =
        (πΩ ^ Et)⁻¹ * (α k - lam_j k) * (∏ l ∈ S, (α k - α l)) * (UA : Ω) := by
      dsimp only [E_j, P_j]
      rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hα_Zt k, sub_zero,
        eval_prod_X_sub_C, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), hUA_val]
      change (πΩ ^ Et)⁻¹ * ((α k - lam_j k) * ∏ l ∈ S, (α k - lam_j l)) = _
      have hprod_eq : ∏ l ∈ S, (α k - lam_j l) = ∏ l ∈ S, ((α k - α l) * u l) := by
        refine Finset.prod_congr rfl fun l hl ↦ ?_
        dsimp only [u]
        exact (mul_div_cancel₀ _ (hsub_ne l hl)).symm
      rw [hprod_eq, Finset.prod_mul_distrib]; ring
    have hZt_eval : - ((T.Z T.t).map ιK).eval (lam_j k) =
        (πΩ ^ Et)⁻¹ * (α k - lam_j k) * (∏ l ∈ S, (α k - α l)) * (WA : Ω) := by
      rw [hZt_eq, Polynomial.eval_mul, Polynomial.eval_C]
      dsimp only [QΩ]
      rw [hQ_prod, eval_prod_X_sub_C, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), hWA_val]
      change - ((πΩ ^ Et)⁻¹ * ((lam_j k - α k) * ∏ l ∈ S, (lam_j k - α l))) = _
      have hprod_eq : ∏ l ∈ S, (lam_j k - α l) = ∏ l ∈ S, ((α k - α l) * w l) := by
        refine Finset.prod_congr rfl fun l hl ↦ ?_
        dsimp only [w]
        exact (mul_div_cancel₀ _ (hsub_ne l hl)).symm
      rw [hprod_eq, Finset.prod_mul_distrib]; ring
    have hid : E_j.eval (α k) =
        (- ((T.Z T.t).map ιK).eval (lam_j k)) * (UA : Ω) * (WinvA : Ω) := by
      have hmulW : E_j.eval (α k) * (WA : Ω) =
          (- ((T.Z T.t).map ιK).eval (lam_j k)) * (UA : Ω) := by
        rw [hEj_eval, hZt_eval]; ring
      calc E_j.eval (α k) = (E_j.eval (α k) * (WA : Ω)) * (WA : Ω)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hW_ne0, mul_one]
        _ = (- ((T.Z T.t).map ιK).eval (lam_j k)) * (UA : Ω) * (WinvA : Ω) := by
            rw [hmulW]
    have hk_mem : E_j.eval (α k) ∈ A :=
      hid.symm ▸ mul_mem (mul_mem (neg_mem (hlam_mem k T.t le_rfl)) UA.2) WinvA.2
    refine ⟨hk_mem, ?_⟩
    have hAeq : (⟨E_j.eval (α k), hk_mem⟩ : A) =
        (- ⟨((T.Z T.t).map ιK).eval (lam_j k), hlam_mem k T.t le_rfl⟩) * UA * WinvA :=
      Subtype.ext hid
    rw [hAeq, map_mul, map_mul, map_neg, hψU, hψWinv, mul_one, mul_one]
  exact ⟨hEj_deg, fun k ↦ (hpoint k).1, fun k ↦ (hpoint k).2⟩

/-! ### 3. Vandermonde Inversion Over `A` for Each Slice `E_j` -/

/-- Expands a polynomial `E_j ∈ Ω[X]` of degree `< D_t` with integral evaluations
`E_j(α k) ∈ A` in the tower monomial basis with coefficients in `A`, preserving the
residue evaluations `-ν_j k`. -/
private theorem exists_expand_Ej_over_A {Ω : Type*} [Field Ω]
    (D : DvrPlaneRing V K κ) (T : DiskTower D)
    (ιK : K[X] →+* Ω) (hιK : Function.Injective ιK) (A : ValuationSubring Ω)
    (φ : D.K0 →+* IsLocalRing.ResidueField A)
    (τ : Fin (towerDeg T.e T.t) → (D.towerField T.z T.t →+* IsLocalRing.ResidueField A))
    (hτ_inj : Function.Injective τ)
    (hτ_K0 : ∀ k (c : D.K0), τ k (algebraMap D.K0 _ c) = φ c)
    (α : Fin (towerDeg T.e T.t) → Ω)
    (hα_mem : ∀ k, ∀ i ≤ T.t, ((T.Z i).map ιK).eval (α k) ∈ A)
    (hα_τ : ∀ k i (hi : i < T.t),
      τ k ⟨algebraMap κ[X] (RatFunc κ) (T.z i), D.mem_towerField_of_lt T.z hi⟩ =
        IsLocalRing.residue A ⟨((T.Z i).map ιK).eval (α k), hα_mem k i (le_of_lt hi)⟩)
    (E_j : Ω[X]) (hEj_deg : ∀ m ≥ towerDeg T.e T.t, E_j.coeff m = 0)
    (hEj_mem : ∀ k : Fin (towerDeg T.e T.t), E_j.eval (α k) ∈ A)
    (ν_j : Fin (towerDeg T.e T.t) → IsLocalRing.ResidueField A)
    (hEj_res : ∀ k : Fin (towerDeg T.e T.t),
      IsLocalRing.residue A ⟨E_j.eval (α k), hEj_mem k⟩ = - ν_j k) :
    let Dt := towerDeg T.e T.t
    let ψ := IsLocalRing.residue A
    let zL : Fin Dt → ℕ → IsLocalRing.ResidueField A := fun k i ↦
      if hi : i < T.t then
        τ k ⟨algebraMap κ[X] (RatFunc κ) (T.z i), D.mem_towerField_of_lt T.z hi⟩
      else 0
    ∃ d_j : ℕ → A,
      E_j = ∑ n ∈ Finset.range Dt,
        Polynomial.C (d_j n : Ω) * monomProd T.e (fun i ↦ (T.Z i).map ιK) T.t n ∧
      ∀ k : Fin Dt,
        ∑ n ∈ Finset.range Dt, ψ (d_j n) * monomProd T.e (zL k) T.t n = - ν_j k := by
  classical
  intro Dt ψ zL
  have het : ∀ i < T.t, 0 < T.e i := fun i hi ↦ T.he_pos hi
  obtain ⟨u, hu⟩ := exists_tower_expansion (R := Ω) (e := T.e)
    (P := fun i ↦ (T.Z i).map ιK) (t := T.t) (M := 1) het
    (Z_map_natDegree_and_unit T ιK hιK) E_j (by simpa [one_mul] using hEj_deg)
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at hu
  let uA_row : Fin Dt → ℕ → A := fun k i ↦
    if hi : i ≤ T.t then ⟨((T.Z i).map ιK).eval (α k), hα_mem k i hi⟩ else 0
  let VA : Matrix (Fin Dt) (Fin Dt) A :=
    Matrix.of fun k n ↦ monomProd T.e (uA_row k) T.t n.1
  have hVA_res : ∀ k n : Fin Dt,
      ψ (VA k n) = τ k ⟨algebraMap κ[X] (RatFunc κ) (monomProd T.e T.z T.t n.1),
        D.towerSubalg_mem_towerField T.z T.t (Subalgebra.prod_mem _ fun _ hi ↦
          pow_mem (D.mem_towerSubalg_of_lt T.z (Finset.mem_range.mp hi)) _)⟩ := by
    intro k n
    rw [residueTowerHom_monomProd T (τ k) (zL k) (fun i hi ↦ by simp [zL, hi])]
    dsimp only [VA, Matrix.of_apply]
    rw [map_monomProd]
    refine monomProd_congr (fun _ _ ↦ rfl) (fun i hi ↦ ?_) _
    have hi_le : i ≤ T.t := le_of_lt hi
    simp only [uA_row, zL, hi, hi_le, ↓reduceDIte]
    exact (hα_τ k i hi).symm
  have hVA_unit : IsUnit VA :=
    isUnit_vandermonde_of_distinct_embeddings T A φ τ hτ_inj hτ_K0 VA hVA_res
  let UV := hVA_unit.unit
  let b : Fin Dt → A := fun k ↦ ⟨E_j.eval (α k), hEj_mem k⟩
  let d_vec : Fin Dt → A := UV.inv.mulVec b
  have hVA_d : VA.mulVec d_vec = b := by
    dsimp only [d_vec]
    rw [Matrix.mulVec_mulVec]
    have h1 : VA * UV.inv = 1 := UV.val_inv
    rw [h1, Matrix.one_mulVec]
  have hVA_u : (VA.map A.subtype).mulVec (fun n : Fin Dt ↦ u 0 n.1) = fun k ↦ (b k : Ω) := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, b]
    rw [hu, eval_finset_sum_spec, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, monomProd_eval_eq_eval_monomProd, mul_comm]
    congr 1
    dsimp only [VA, Matrix.of_apply]
    rw [map_monomProd]
    refine monomProd_congr (fun _ _ ↦ rfl) (fun i hi ↦ ?_) _
    simp [uA_row, le_of_lt hi]
  have hu_eq_d : ∀ n : Fin Dt, u 0 n.1 = (d_vec n : Ω) := by
    intro n
    have hinv_eq : (UV.inv.map A.subtype) * (VA.map A.subtype) = 1 := by
      have h1 : UV.inv * VA = 1 := UV.inv_val
      have h2 := congrArg (RingHom.mapMatrix A.subtype) h1
      rw [map_mul, map_one] at h2
      exact h2
    have hvec : (fun m : Fin Dt ↦ u 0 m.1) =
        (UV.inv.map A.subtype).mulVec (fun k ↦ (b k : Ω)) := by
      rw [← hVA_u, Matrix.mulVec_mulVec, hinv_eq, Matrix.one_mulVec]
    have hcomp := congrFun hvec n
    rw [hcomp]
    simp only [d_vec, Matrix.mulVec, dotProduct, Matrix.map_apply, AddSubmonoidClass.coe_finsetSum]
    rfl
  let d_j : ℕ → A := fun n ↦ if hn : n < Dt then d_vec ⟨n, hn⟩ else 0
  refine ⟨d_j, ?_, ?_⟩
  · rw [hu]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_lt : n < Dt := Finset.mem_range.mp hn
    simp only [d_j, hn_lt, ↓reduceDIte]
    rw [hu_eq_d ⟨n, hn_lt⟩]
  · intro k
    have hbk := congrArg ψ (congrFun hVA_d k)
    rw [hEj_res k] at hbk
    rw [← hbk]
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [d_j, n.2, ↓reduceDIte]
    rw [mul_comm, hVA_res k n,
      residueTowerHom_monomProd T (τ k) (zL k) (fun i hi ↦ by simp [zL, hi])]

/-! ### 4. Main Spectral Descent Theorem to `C_t[X]` -/

/-- **Main Spectral Descent Theorem**: for any `DiskTower D` and `z_t ∈ κ[X]` with
`D.ρ ⟨T.Z T.t, _⟩ = C z_t`, there exist a monic `Φ ∈ (D.towerSubalg T.z T.t)[X]` and `q > 0`
such that `Φ` maps to `(minpoly (D.towerField T.z T.t) z_t) ^ q` in `(K_t)[X]`. -/
public theorem exists_monic_poly_towerSubalg_eq_minpoly_pow
    (D : DvrPlaneRing V K κ) (T : DiskTower D)
    {z_t : κ[X]} (hρZt : D.ρ ⟨T.Z T.t, T.hZ_mem T.t le_rfl⟩ = Polynomial.C z_t) :
    let Kt := D.towerField T.z T.t
    let Ct := D.towerSubalg T.z T.t
    let ztRat : RatFunc κ := algebraMap κ[X] (RatFunc κ) z_t
    let φ_sub : Ct →+* Kt :=
      { toFun := fun a ↦ ⟨algebraMap κ[X] (RatFunc κ) a.1,
          D.towerSubalg_mem_towerField T.z T.t a.2⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
    ∃ (Φ : Ct[X]) (q : ℕ), 0 < q ∧ Φ.Monic ∧ IsIntegral Kt ztRat ∧
      Φ.map φ_sub = (minpoly Kt ztRat) ^ q := by
  classical
  intro Kt Ct ztRat φ_sub
  let d := D.f.natDegree
  let Dt := towerDeg T.e T.t
  let mt := d / Dt
  let Et := towerExp T.e T.r T.t
  have het : ∀ i < T.t, 0 < T.e i := fun i hi ↦ T.he_pos hi
  have hDt_pos : 0 < Dt := towerDeg_pos het
  have hDt_dvd : Dt ∣ d := T.towerDeg_dvd_natDegree_f le_rfl
  have hDt_mul_mt : Dt * mt = d := Nat.mul_div_cancel' hDt_dvd
  -- Step 1: Lift multiplication matrix `Mlift` at precision `Et + 1`
  obtain ⟨Mlift, hMlift_raw⟩ := exists_multMatrix_lift D.hπ D.res D.hres_surj D.hker
    D.A D.hX D.hY D.ρ D.hρ_surj D.hρ_alg D.hρ_ker D.f D.hf D.hρX (Et + 1) (Nat.succ_pos Et)
  have hMlift : ∀ (Z : D.A) (Q : V[X][X]) (R : ℕ), R < Et + 1 →
      Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ R))) * (Z : K[X][X]) = D.embedV Q →
      ∃ N : Matrix (Fin d) (Fin d) V[X],
        Polynomial.aeval Mlift Q = Polynomial.C (D.π ^ R) • N ∧
        ∀ j : Fin d, (D.ρ Z).eval 0 * Polynomial.X ^ j.1 =
          polyBasisEval D.f (fun i ↦ (N i j).map D.res) := fun Z Q R hR hZQ ↦
    hMlift_raw Z Q R hR (by rwa [D.embedV_apply] at hZQ)
  -- Step 2: Splitting field `Ω` of `(Mlift.charpoly) * Q_t` and valuation subring `A`
  let ι0K : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
  let ι0V : V[X] →+* RatFunc K := ι0K.comp (Polynomial.mapRingHom (algebraMap V K))
  let P0 : (RatFunc K)[X] := (Mlift.map ι0V).charpoly * (T.Q T.t).map ι0V
  let Ω := P0.SplittingField
  let ιK : K[X] →+* Ω := (algebraMap (RatFunc K) Ω).comp ι0K
  let ιV : V[X] →+* Ω := ιK.comp (Polynomial.mapRingHom (algebraMap V K))
  have hιK : Function.Injective ιK :=
    (RingHom.injective (algebraMap (RatFunc K) Ω)).comp (IsFractionRing.injective K[X] (RatFunc K))
  have hP0_map : P0.map (algebraMap (RatFunc K) Ω) =
      (Mlift.map ιV).charpoly * (T.Q T.t).map ιV := by
    dsimp only [P0]
    rw [Polynomial.map_mul, ← Matrix.charpoly_map (Mlift.map ι0V) (algebraMap (RatFunc K) Ω),
      Polynomial.map_map]
    congr 1
  have hP0_ne0 : P0.map (algebraMap (RatFunc K) Ω) ≠ 0 := by
    rw [hP0_map]
    exact mul_ne_zero (Matrix.charpoly_monic _).ne_zero ((T.Q_monic le_rfl).map ιV).ne_zero
  have hP0_splits : (P0.map (algebraMap (RatFunc K) Ω)).Splits :=
    Polynomial.SplittingField.splits P0
  have hM_split : (Mlift.map ιV).charpoly.Splits :=
    hP0_splits.of_dvd hP0_ne0 (hP0_map ▸ dvd_mul_right _ _)
  have hQ_split : ((T.Q T.t).map ιV).Splits :=
    hP0_splits.of_dvd hP0_ne0 (hP0_map ▸ dvd_mul_left _ _)
  obtain ⟨A, hA_V, hA_lt, hA_K, hπ_ne_raw, hπ_lt_raw⟩ :=
    exists_valuationSubring_dominating_dvrPoly D.hπ ιK hιK
  have hπ_eq : ιV (Polynomial.C D.π) = ιK (Polynomial.C (algebraMap V K D.π)) := by
    simp [ιV]
  have hπ_ne : A.valuation (ιK (Polynomial.C (algebraMap V K D.π))) ≠ 0 := by
    rwa [← hπ_eq]
  have hπ_lt : A.valuation (ιK (Polynomial.C (algebraMap V K D.π))) < 1 := by
    rwa [← hπ_eq]
  let ψ := IsLocalRing.residue A
  let πΩ : Ω := ιK (Polynomial.C (algebraMap V K D.π))
  have hπ_ne0 : πΩ ≠ 0 := fun h0 ↦ hπ_ne (by change A.valuation πΩ = 0; rw [h0, map_zero])
  -- Step 3: Eigenvalue grouping + root bijection for `Q_t`
  obtain ⟨φ, lam, hlam_mem, idx, τ, q, hφ, hM_char, hτ_inj, hτ_K0, hτ_surj,
      hlam_τ, hq_pos, hz_int, _, hfiber⟩ :=
    exists_eigenvalue_grouping_and_fiber_charpoly D T hρZt Mlift hMlift ιK A
      hA_V hA_lt hπ_ne hπ_lt hM_split
  obtain ⟨α, hα_mem, hα_Zt, hα_τ, hQ_prod⟩ :=
    exists_root_bijection_of_Q_splits D T ιK A hA_V hA_lt hπ_ne hπ_lt φ hφ τ hτ_surj hQ_split
  -- Step 4: Expand each slice `E_j` over `A` via Helpers B & C
  let zL : Fin Dt → ℕ → IsLocalRing.ResidueField A := fun k i ↦
    if hi : i < T.t then
      τ k ⟨algebraMap κ[X] (RatFunc κ) (T.z i), D.mem_towerField_of_lt T.z hi⟩
    else 0
  let P_sl : Fin mt → Ω[X] := fun j ↦
    ∏ l : Fin Dt, (Polynomial.X - Polynomial.C (lam (idx (l, j))))
  let E_sl : Fin mt → Ω[X] := fun j ↦
    Polynomial.C ((πΩ ^ Et)⁻¹) * P_sl j - (T.Z T.t).map ιK
  let ν_sl : Fin mt → Fin Dt → IsLocalRing.ResidueField A := fun j k ↦
    ψ ⟨((T.Z T.t).map ιK).eval (lam (idx (k, j))), hlam_mem (idx (k, j)) T.t le_rfl⟩
  have hslice : ∀ j : Fin mt, ∃ d_j : ℕ → A,
      E_sl j = ∑ n ∈ Finset.range Dt,
        Polynomial.C (d_j n : Ω) * monomProd T.e (fun i ↦ (T.Z i).map ιK) T.t n ∧
      ∀ k : Fin Dt,
        ∑ n ∈ Finset.range Dt, ψ (d_j n) * monomProd T.e (zL k) T.t n = - ν_sl j k := by
    intro j
    obtain ⟨hdeg, hmem, hres⟩ :=
      eval_Ej_mem_and_residue D T ιK A hA_V hA_lt hπ_ne hπ_lt φ τ
        hτ_inj hτ_K0 α hα_mem hα_Zt hα_τ hQ_prod (fun l ↦ lam (idx (l, j)))
        (fun l ↦ hlam_mem (idx (l, j))) (fun l i hi ↦ hlam_τ l j i hi)
    exact exists_expand_Ej_over_A D T ιK hιK A φ τ hτ_inj hτ_K0 α hα_mem hα_τ
      (E_sl j) hdeg hmem (ν_sl j) hres
  let dA : ℕ → ℕ → A := fun j n ↦
    if hj : j < mt then Classical.choose (hslice ⟨j, hj⟩) n else 0
  have hdA_poly : ∀ j (hj : j < mt),
      Polynomial.C ((πΩ ^ Et)⁻¹) * P_sl ⟨j, hj⟩ = (T.Z T.t).map ιK +
        ∑ n ∈ Finset.range Dt,
          Polynomial.C (dA j n : Ω) * monomProd T.e (fun i ↦ (T.Z i).map ιK) T.t n := by
    intro j hj
    have hE := (Classical.choose_spec (hslice ⟨j, hj⟩)).1
    dsimp only [E_sl] at hE
    have hsum : ∑ n ∈ Finset.range Dt,
          Polynomial.C (dA j n : Ω) * monomProd T.e (fun i ↦ (T.Z i).map ιK) T.t n =
        Polynomial.C ((πΩ ^ Et)⁻¹) * P_sl ⟨j, hj⟩ - (T.Z T.t).map ιK := by
      rw [hE]
      exact Finset.sum_congr rfl fun n _ ↦ by simp [dA, hj]
    rw [hsum, add_sub_cancel]
  have hdA_res : ∀ j (hj : j < mt), ∀ k : Fin Dt,
      ∑ n ∈ Finset.range Dt, ψ (dA j n) * monomProd T.e (zL k) T.t n =
        - ν_sl ⟨j, hj⟩ k := by
    intro j hj k
    have hres := (Classical.choose_spec (hslice ⟨j, hj⟩)).2 k
    rw [← hres]
    exact Finset.sum_congr rfl fun n _ ↦ by simp [dA, hj]
  -- Step 5: Multiply all `mt` slices via `exists_prod_Z_add_expansion`
  let ιAΩ : A →+* Ω[X] := Polynomial.C.comp A.subtype
  let πR : A := ⟨πΩ, by dsimp only [πΩ]; rw [← hπ_eq]; exact hA_V (Polynomial.C D.π)⟩
  have hψπ : ψ πR = 0 := (residue_eq_zero_iff_val_lt_one A πR).mpr hπ_lt
  let cR : ℕ → ℕ → A := fun j n ↦ ⟨ιV (T.c j n), hA_V (T.c j n)⟩
  have hrelΩ : ∀ j < T.t,
      ιAΩ (πR ^ T.r (j + 1)) * (T.Z (j + 1)).map ιK =
        ((T.Z j).map ιK) ^ T.e j + ∑ n ∈ Finset.range (towerDeg T.e (j + 1)),
          ιAΩ (cR j n) * monomProd T.e (fun i ↦ (T.Z i).map ιK) (j + 1) n := by
    intro j hj
    have h1 := congrArg (Polynomial.map ιK) (T.hrel j hj)
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sum,
      Polynomial.map_C, map_monomProd_poly, D.embedVX_apply] at h1
    have hπEq : ιAΩ (πR ^ T.r (j + 1)) =
        Polynomial.C (ιK (Polynomial.C (algebraMap V K (D.π ^ T.r (j + 1))))) := by
      change Polynomial.C ((πR ^ T.r (j + 1) : A) : Ω) = _
      rw [Subring.coe_pow]
      change Polynomial.C (πΩ ^ T.r (j + 1)) = _
      rw [← map_pow, ← map_pow, ← map_pow]
    have hEq : ∀ n, ιAΩ (cR j n) = Polynomial.C (ιK ((T.c j n).map (algebraMap V K))) :=
      fun _ ↦ rfl
    rw [hπEq]
    simp_rw [hEq]
    exact h1
  obtain ⟨cA, hcA_poly, hcA_L⟩ :=
    exists_prod_Z_add_expansion ιAΩ ψ πR hψπ T.he_ge T.hr_pos
      (fun i ↦ (T.Z i).map ιK) cR hrelΩ dA mt
  have hprod_slices : ∏ j ∈ Finset.range mt,
        ((T.Z T.t).map ιK + ∑ n ∈ Finset.range Dt,
          ιAΩ (dA j n) * monomProd T.e (fun i ↦ (T.Z i).map ιK) T.t n) =
      Polynomial.C ((πΩ ^ (mt * Et))⁻¹) * (Mlift.map ιV).charpoly := by
    rw [← Fin.prod_univ_eq_prod_range]
    have hterm : ∀ j : Fin mt,
        ((T.Z T.t).map ιK + ∑ n ∈ Finset.range Dt,
          ιAΩ (dA j.1 n) * monomProd T.e (fun i ↦ (T.Z i).map ιK) T.t n) =
        Polynomial.C ((πΩ ^ Et)⁻¹) * P_sl j := fun j ↦ (hdA_poly j.1 j.2).symm
    rw [Finset.prod_congr rfl fun j _ ↦ hterm j, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← map_pow, inv_pow, ← pow_mul, mul_comm Et mt]
    congr 1
    rw [hM_char, ← Equiv.prod_comp idx, Fintype.prod_prod_type, Finset.prod_comm]
  -- Step 6: Expand `F_K = π^{-(mt*Et)} Mlift.charpoly - Z_t^mt` over `K[X]` and match with `cA`
  let FK : K[X][X] :=
    Polynomial.C (Polynomial.C ((algebraMap V K (D.π ^ (mt * Et)))⁻¹)) *
      D.embedV Mlift.charpoly - (T.Z T.t) ^ mt
  have hFK_deg : ∀ m ≥ mt * Dt, FK.coeff m = 0 := by
    intro m hm
    have hZt_pow : (T.Z T.t) ^ mt =
        Polynomial.C (Polynomial.C ((algebraMap V K (D.π ^ (mt * Et)))⁻¹)) *
          (D.embedV (T.Q T.t)) ^ mt := by
      rw [T.Z_eq_C_inv_mul_embedV_Q le_rfl, mul_pow, ← map_pow, ← map_pow, inv_pow,
        ← map_pow, ← pow_mul, mul_comm Et mt]
    have hFK_eq : FK = Polynomial.C (Polynomial.C ((algebraMap V K (D.π ^ (mt * Et)))⁻¹)) *
        (D.embedV Mlift.charpoly - (D.embedV (T.Q T.t)) ^ mt) := by
      dsimp only [FK]; rw [hZt_pow]; ring
    rw [hFK_eq, Polynomial.coeff_C_mul, Polynomial.coeff_sub]
    have hM_monic : (D.embedV Mlift.charpoly).Monic := (Matrix.charpoly_monic Mlift).map _
    have hM_deg : (D.embedV Mlift.charpoly).natDegree = mt * Dt := by
      rw [D.embedV_apply, (Matrix.charpoly_monic Mlift).natDegree_map,
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, mul_comm, hDt_mul_mt]
    have hQm_monic : ((D.embedV (T.Q T.t)) ^ mt).Monic := ((T.Q_monic le_rfl).map _).pow mt
    have hQm_deg : ((D.embedV (T.Q T.t)) ^ mt).natDegree = mt * Dt := by
      rw [D.embedV_apply, Polynomial.Monic.natDegree_pow ((T.Q_monic le_rfl).map _),
        (T.Q_monic le_rfl).natDegree_map, T.Q_natDegree le_rfl]
    rcases eq_or_lt_of_le hm with rfl | hgt
    · have hMc : (D.embedV Mlift.charpoly).coeff (mt * Dt) = 1 := by
        rw [← hM_deg]; exact hM_monic.leadingCoeff
      have hQc : ((D.embedV (T.Q T.t)) ^ mt).coeff (mt * Dt) = 1 := by
        rw [← hQm_deg]; exact hQm_monic.leadingCoeff
      rw [hMc, hQc, sub_self, mul_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hM_deg.symm ▸ hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hQm_deg.symm ▸ hgt), sub_self, mul_zero]
  obtain ⟨cK, hcK⟩ := exists_tower_expansion (R := K[X]) (e := T.e) (P := T.Z) (t := T.t)
    (M := mt) het (Z_natDegree_and_unit_K T) FK hFK_deg
  have hFK_map_eq : FK.map ιK =
      ∑ l ∈ Finset.range mt, ∑ n ∈ Finset.range Dt,
        Polynomial.C (cA l n : Ω) * monomProd T.e (fun i ↦ (T.Z i).map ιK) T.t n *
          ((T.Z T.t).map ιK) ^ l := by
    have hLHS : FK.map ιK =
        Polynomial.C ((πΩ ^ (mt * Et))⁻¹) * (Mlift.map ιV).charpoly -
          ((T.Z T.t).map ιK) ^ mt := by
      dsimp only [FK]
      rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow]
      congr 1; congr 1
      · congr 1
        exact map_C_inv_pow ιK (mt * Et)
      · rw [D.embedV_apply, Polynomial.map_map, ← Matrix.charpoly_map]
    rw [hLHS, ← hprod_slices, hcA_poly, add_sub_cancel_left]
    rfl
  have hcK_eq_cA : ∀ l < mt, ∀ n < Dt, ιK (cK l n) = (cA l n : Ω) := by
    have hdiff0 : ∑ l ∈ Finset.range mt, ∑ n ∈ Finset.range Dt,
        Polynomial.C (ιK (cK l n) - (cA l n : Ω)) *
          monomProd T.e (fun i ↦ (T.Z i).map ιK) T.t n * ((T.Z T.t).map ιK) ^ l = 0 := by
      have hmap_cK : FK.map ιK =
          ∑ l ∈ Finset.range mt, ∑ n ∈ Finset.range Dt,
            Polynomial.C (ιK (cK l n)) * monomProd T.e (fun i ↦ (T.Z i).map ιK) T.t n *
              ((T.Z T.t).map ιK) ^ l := by
        rw [hcK, Polynomial.map_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Polynomial.map_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
          map_monomProd_poly]
      have hsub : FK.map ιK - FK.map ιK = 0 := sub_self _
      conv_lhs at hsub => arg 1; rw [hmap_cK]
      conv_lhs at hsub => arg 2; rw [hFK_map_eq]
      rw [← hsub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_sub]; ring
    have hzero := tower_expansion_unique (R := Ω) (e := T.e) (P := fun i ↦ (T.Z i).map ιK)
      (t := T.t) (M := mt) het (Z_map_natDegree_and_unit T ιK hιK) hdiff0
    intro l hl n hn
    exact sub_eq_zero.mp (hzero l hl n hn)
  -- Step 7: Descend `cK l n` to `cV l n ∈ V[X]`, build monic `Φ ∈ Ct[X]`, compare via `τ k0`
  have hcV_ex : ∀ l < mt, ∀ n < Dt, ∃ p : V[X], p.map (algebraMap V K) = cK l n :=
    fun l hl n hn ↦ (hA_K (cK l n)).mp ((hcK_eq_cA l hl n hn).symm ▸ (cA l n).2)
  let cV : ℕ → ℕ → V[X] := fun l n ↦
    if h : l < mt ∧ n < Dt then Classical.choose (hcV_ex l h.1 n h.2) else 0
  have hcV_ψ : ∀ l < mt, ∀ n < Dt, φ (D.ι ((cV l n).map D.res)) = ψ (cA l n) := by
    intro l hl n hn
    have hmap : (cV l n).map (algebraMap V K) = cK l n := by
      simp only [cV, hl, hn, and_self, ↓reduceDIte]
      exact Classical.choose_spec (hcV_ex l hl n hn)
    rw [hφ (cV l n)]
    congr 1
    apply Subtype.ext
    change ιV (cV l n) = (cA l n : Ω)
    dsimp only [ιV]
    rw [RingHom.comp_apply, Polynomial.coe_mapRingHom, hmap, hcK_eq_cA l hl n hn]
  let g_coeff : ℕ → κ[X] := fun l ↦
    ∑ n ∈ Finset.range Dt, ((cV l n).map D.res).comp D.f * monomProd T.e T.z T.t n
  have hg_mem : ∀ l : ℕ, g_coeff l ∈ Ct := fun l ↦
    sum_mem fun n _ ↦ mul_mem (D.mem_towerSubalg_of_comp_f T.z T.t _)
      (Subalgebra.prod_mem _ fun _ hi ↦
        pow_mem (D.mem_towerSubalg_of_lt T.z (Finset.mem_range.mp hi)) _)
  let Φ : Ct[X] :=
    Polynomial.X ^ mt +
      ∑ l ∈ Finset.range mt, Polynomial.C (⟨g_coeff l, hg_mem l⟩ : Ct) * Polynomial.X ^ l
  have hΦ_monic : Φ.Monic := by
    have hdeg_sum :
        (∑ l ∈ Finset.range mt,
          Polynomial.C (⟨g_coeff l, hg_mem l⟩ : Ct) * Polynomial.X ^ l).degree <
        (Polynomial.X ^ mt : Ct[X]).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (show (⊥ : WithBot ℕ) < (mt : WithBot ℕ) by simp)).mpr ?_
      intro l hl
      exact (Polynomial.degree_C_mul_X_pow_le l _).trans_lt (by simpa using Finset.mem_range.mp hl)
    have h1 := Polynomial.Monic.add_of_left (Polynomial.monic_X_pow mt) hdeg_sum
    exact h1
  refine ⟨Φ, q, hq_pos, hΦ_monic, hz_int, ?_⟩
  let k0 : Fin Dt := ⟨0, hDt_pos⟩
  apply Polynomial.map_injective (τ k0) (τ k0).injective
  rw [Polynomial.map_pow, ← hfiber k0, Polynomial.map_map]
  have hzL_rel : ∀ j < T.t, (zL k0 j) ^ T.e j +
      ∑ n ∈ Finset.range (towerDeg T.e (j + 1)),
        ψ (cR j n) * monomProd T.e (zL k0) (j + 1) n = 0 := by
    intro j hj
    have hpow := T.z_pow_eq_sum hj
    have hsum0 : (T.z j) ^ T.e j +
        ∑ n ∈ Finset.range (towerDeg T.e (j + 1)),
          ((T.c j n).map D.res).comp D.f * monomProd T.e T.z (j + 1) n = 0 := by
      rw [hpow, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      rw [Polynomial.map_neg, Polynomial.neg_comp]; ring
    have hmem_j : algebraMap κ[X] (RatFunc κ) (T.z j) ∈ Kt := D.mem_towerField_of_lt T.z hj
    have hmem_m : ∀ n, algebraMap κ[X] (RatFunc κ) (monomProd T.e T.z (j + 1) n) ∈ Kt :=
      fun n ↦ D.towerSubalg_mem_towerField T.z T.t
        (Subalgebra.prod_mem _ fun _ hi ↦
          pow_mem (D.mem_towerSubalg_of_lt T.z (lt_of_lt_of_le (Finset.mem_range.mp hi) hj)) _)
    have hKt0 : (⟨algebraMap κ[X] (RatFunc κ) (T.z j), hmem_j⟩ : Kt) ^ T.e j +
        ∑ n ∈ Finset.range (towerDeg T.e (j + 1)),
          algebraMap D.K0 Kt (D.ι ((T.c j n).map D.res)) *
            ⟨algebraMap κ[X] (RatFunc κ) (monomProd T.e T.z (j + 1) n), hmem_m n⟩ = 0 := by
      apply Subtype.ext
      rw [ZeroMemClass.coe_zero, IntermediateField.coe_add, IntermediateField.coe_pow,
        AddSubmonoidClass.coe_finsetSum]
      have hmap0 := congrArg (algebraMap κ[X] (RatFunc κ)) hsum0
      rw [map_add, map_pow, map_sum, map_zero] at hmap0
      rw [← hmap0]; congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [IntermediateField.coe_mul, map_mul]; congr 1
    have hτ0 := congrArg (τ k0) hKt0
    rw [map_zero, map_add, map_pow, map_sum] at hτ0
    rw [← hτ0]; congr 1
    · simp [zL, hj]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_mul, hτ_K0 k0, hφ (T.c j n),
        towerHom_monomProd_le T (τ k0) (zL k0) (fun i hi ↦ by simp [zL, hi]) hj n (hmem_m n)]
  have hLHS : Φ.map ((τ k0).comp φ_sub) =
      Polynomial.X ^ mt + ∑ l ∈ Finset.range mt,
        Polynomial.C (∑ n ∈ Finset.range Dt, ψ (cA l n) * monomProd T.e (zL k0) T.t n) *
          Polynomial.X ^ l := by
    dsimp only [Φ]
    rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl_lt : l < mt := Finset.mem_range.mp hl
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    congr 2
    have hmem_m : ∀ n, algebraMap κ[X] (RatFunc κ) (monomProd T.e T.z T.t n) ∈ Kt := fun n ↦
      D.towerSubalg_mem_towerField T.z T.t
        (Subalgebra.prod_mem _ fun _ hi ↦
          pow_mem (D.mem_towerSubalg_of_lt T.z (Finset.mem_range.mp hi)) _)
    have hφ_g : φ_sub ⟨g_coeff l, hg_mem l⟩ =
        ∑ n ∈ Finset.range Dt,
          algebraMap D.K0 Kt (D.ι ((cV l n).map D.res)) *
            ⟨algebraMap κ[X] (RatFunc κ) (monomProd T.e T.z T.t n), hmem_m n⟩ := by
      apply Subtype.ext
      change algebraMap κ[X] (RatFunc κ) (g_coeff l) = _
      dsimp only [g_coeff]
      rw [AddSubmonoidClass.coe_finsetSum, map_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [IntermediateField.coe_mul, map_mul]; congr 1
    rw [RingHom.comp_apply, hφ_g, map_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_lt : n < Dt := Finset.mem_range.mp hn
    rw [map_mul, hτ_K0 k0, hcV_ψ l hl_lt n hn_lt,
      towerHom_monomProd_le T (τ k0) (zL k0) (fun i hi ↦ by simp [zL, hi]) le_rfl n (hmem_m n)]
  rw [hLHS, hcA_L (zL k0) hzL_rel, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [hdA_res j.1 j.2 k0, map_neg, sub_eq_add_neg]

end Spectrum

end Polynomial.PlaneFibration
