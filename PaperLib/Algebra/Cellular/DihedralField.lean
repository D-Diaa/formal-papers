module

public import PaperLib.Algebra.Cellular.DihedralMixed

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Field Cellularity Equivalence for Finite Dihedral Group Algebras

Complete characterization of cellularity of finite dihedral group algebras
`MonoidAlgebra K (DihedralGroup n)` (`n ≥ 1`) over an arbitrary field `K` (of characteristic `0`,
odd prime `p`, or `2`) with respect to both existential cellularity
(`CellularAlgebra.IsCellularAlgebra`) and canonical group-inversion cellularity
(`CellularAlgebra.IsCellularWith` for `PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup n)`).

## Main declarations

* `CellularAlgebra.IsCellularAlgebra.minpoly_splits_of_central`: for any finite-dimensional
  cellular `K`-algebra `B` over a field `K` and any central element `z : B`, `(minpoly K z).Splits`.
* `DihedralGroup.isCellularAlgebra_iff_minpoly_splits`,
  `DihedralGroup.isCellularWith_iff_minpoly_splits`,
  `DihedralGroup.isCellularAlgebra_iff_isCellularWith`,
  `DihedralGroup.isCellularAlgebra_tfae`: full TFAE equivalence across all fields `K` and all
  `n ≥ 1` between existential cellularity, group-inversion cellularity, and linear splitting of
  `minpoly K (dihedralTrace K n)`.
* `DihedralGroup.isCellularWith_real`, `DihedralGroup.isCellularAlgebra_real`: unconditional
  cellularity of `MonoidAlgebra ℝ (DihedralGroup n)` for every `n ≥ 1`.
* `DihedralGroup.not_isCellularAlgebra_rat_five`: separating negative witness showing
  `MonoidAlgebra ℚ (DihedralGroup 5)` is not cellular over `ℚ`.
-/

public section

open Module Submodule MulOpposite Polynomial TauCeti

/-! ### 1. Splitting of Minimal Polynomials of Central Elements in Cellular Algebras -/

namespace CellularAlgebra

private theorem central_smul_cellModule_eq_scalar {K B Λ : Type*} {M : Λ → Type*}
    [Field K] [Ring B] [Algebra K B] [Preorder Λ] [∀ μ, Fintype (M μ)]
    [∀ μ, DecidableEq (M μ)] (c : CellularBasis K B M) {μ : Λ} (hc : c.cellForm μ ≠ 0) {z : B}
    (hz : ∀ b : B, z * b = b * z) :
    ∃ lam : K, ∀ x : c.CellModule μ, z • x = lam • x := by
  classical
  have hrad : c.cellRadical μ ≠ ⊤ := by
    rw [ne_eq, c.cellRadical_eq_top_iff]; exact hc
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : c.CellModule μ, x₀ ∉ c.cellRadical μ := by
    by_contra! hall
    exact hrad (eq_top_iff'.mpr hall)
  rw [c.mem_cellRadical_iff_cellBasis] at hx₀
  push Not at hx₀
  obtain ⟨t, ht⟩ := hx₀
  set α : K := c.cellForm μ (c.cellBasis μ t) x₀
  let lam : K := α⁻¹ * c.cellForm μ (c.cellBasis μ t) (z • x₀)
  refine ⟨lam, fun x ↦ ?_⟩
  suffices hbasis : ∀ s : M μ, z • c.cellBasis μ s = lam • c.cellBasis μ s by
    have heq : (∑ s : M μ, (c.cellBasis μ).repr x s • (z • c.cellBasis μ s)) =
        ∑ s : M μ, (c.cellBasis μ).repr x s • (lam • c.cellBasis μ s) :=
      Finset.sum_congr rfl fun s _ ↦ congrArg _ (hbasis s)
    have hL : z • x = ∑ s : M μ, (c.cellBasis μ).repr x s • (z • c.cellBasis μ s) := by
      conv_lhs => rw [← (c.cellBasis μ).sum_repr x]
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ smul_comm _ _ _
    have hR : lam • x = ∑ s : M μ, (c.cellBasis μ).repr x s • (lam • c.cellBasis μ s) := by
      conv_lhs => rw [← (c.cellBasis μ).sum_repr x]
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ smul_comm _ _ _
    rw [hL, hR, heq]
  intro s
  have h1 : α • (z • c.cellBasis μ s) = α • (lam • c.cellBasis μ s) := by
    calc α • (z • c.cellBasis μ s)
        = z • (α • c.cellBasis μ s) := smul_comm α z (c.cellBasis μ s)
      _ = z • (c.basis ⟨μ, s, t⟩ • x₀) := by rw [c.basis_smul]
      _ = (z * c.basis ⟨μ, s, t⟩) • x₀ := (mul_smul z _ x₀).symm
      _ = (c.basis ⟨μ, s, t⟩ * z) • x₀ := by rw [hz _]
      _ = c.basis ⟨μ, s, t⟩ • (z • x₀) := mul_smul _ z x₀
      _ = c.cellForm μ (c.cellBasis μ t) (z • x₀) • c.cellBasis μ s := c.basis_smul μ s t _
      _ = (α * lam) • c.cellBasis μ s := by dsimp only [lam]; rw [mul_inv_cancel_left₀ ht]
      _ = α • (lam • c.cellBasis μ s) := mul_smul α lam _
  calc z • c.cellBasis μ s
      = (α⁻¹ * α) • (z • c.cellBasis μ s) := by rw [inv_mul_cancel₀ ht, one_smul]
    _ = α⁻¹ • (α • (z • c.cellBasis μ s)) := mul_smul _ _ _
    _ = α⁻¹ • (α • (lam • c.cellBasis μ s)) := by rw [h1]
    _ = lam • c.cellBasis μ s := by rw [← mul_smul, inv_mul_cancel₀ ht, one_smul]

private theorem exists_coatom_le {K B M₀ : Type*} [Field K] [Ring B] [Algebra K B]
    [AddCommGroup M₀] [Module K M₀] [Module B M₀] [IsScalarTower K B M₀]
    [FiniteDimensional K M₀] (N : Submodule B M₀) (hN : N < ⊤) :
    ∃ N' : Submodule B M₀, N ≤ N' ∧ IsCoatom N' := by
  suffices h : ∀ d : ℕ, ∀ N : Submodule B M₀, N < ⊤ →
      Module.finrank K M₀ - Module.finrank K (N.restrictScalars K) ≤ d →
      ∃ N' : Submodule B M₀, N ≤ N' ∧ IsCoatom N' from
    h (Module.finrank K M₀ - Module.finrank K (N.restrictScalars K)) N hN le_rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro N hN hd
    by_cases hco : IsCoatom N
    · exact ⟨N, le_rfl, hco⟩
    · rw [IsCoatom] at hco
      push Not at hco
      obtain ⟨N₁, hNN₁, hN₁_ne⟩ := hco hN.ne
      have hN₁_lt : N₁ < ⊤ := lt_top_iff_ne_top.mpr hN₁_ne
      have hlt_rk : Module.finrank K (N.restrictScalars K) <
          Module.finrank K (N₁.restrictScalars K) :=
        Submodule.finrank_strictMono (show N.restrictScalars K < N₁.restrictScalars K from hNN₁)
      have hle_rk : Module.finrank K (N₁.restrictScalars K) ≤ Module.finrank K M₀ :=
        Submodule.finrank_le (N₁.restrictScalars K)
      have hd₁ : Module.finrank K M₀ - Module.finrank K (N₁.restrictScalars K) < d := by omega
      obtain ⟨N', hN₁N', hco'⟩ := ih _ hd₁ N₁ hN₁_lt le_rfl
      exact ⟨N', hNN₁.le.trans hN₁N', hco'⟩

private theorem exists_cellModule_nonzero_of_isSimpleModule {K B Λ : Type*} {M : Λ → Type*}
    [Field K] [Ring B] [Algebra K B] [Preorder Λ] [∀ μ, Fintype (M μ)]
    [∀ μ, DecidableEq (M μ)] [Finite Λ]
    (c : CellularBasis K B M) (S : Type*) [AddCommGroup S] [Module K S] [Module B S]
    [IsScalarTower K B S] [IsSimpleModule B S] :
    ∃ (μ₀ : Λ) (f : c.CellModule μ₀ →ₗ[B] S), Function.Surjective f ∧ c.cellForm μ₀ ≠ 0 := by
  classical
  let _ : Fintype Λ := Fintype.ofFinite Λ
  let _ : Nontrivial S := IsSimpleModule.nontrivial B S
  let P : Λ → Prop := fun μ ↦ ∃ (s t : M μ) (v : S), c.basis ⟨μ, s, t⟩ • v ≠ 0
  have hP_ne : (Finset.univ.filter P).Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : S)
    by_contra! hE
    have hzero : ∀ b : B, b • v = 0 := by
      intro b
      have hb : b ∈ span K (Set.range c.basis) := by
        rw [c.basis.span_eq]; exact mem_top
      refine span_induction (fun _ hx ↦ ?_) (zero_smul B v)
        (fun _ _ _ _ h1 h2 ↦ by rw [add_smul, h1, h2, add_zero])
        (fun r _ _ h1 ↦ by rw [smul_assoc, h1, smul_zero]) hb
      rcases hx with ⟨⟨μ, s, t⟩, rfl⟩
      by_contra hne
      have hmem : μ ∈ Finset.univ.filter P :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, t, v, hne⟩
      rw [hE] at hmem
      exact Finset.notMem_empty _ hmem
    have h1 : (1 : B) • v = v := one_smul B v
    rw [hzero 1] at h1
    exact hv h1.symm
  obtain ⟨μ₀, hμ₀_mem, hμ₀_min⟩ := (Finset.univ.filter P).exists_minimal hP_ne
  obtain ⟨s₀, t₀, v₀, hnz⟩ := (Finset.mem_filter.mp hμ₀_mem).2
  have hkill_lt : ∀ ν : Λ, ν < μ₀ → ∀ (u w : M ν) (v : S), c.basis ⟨ν, u, w⟩ • v = 0 := by
    intro ν hlt u w v
    by_contra hne
    have hmem : ν ∈ Finset.univ.filter P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, w, v, hne⟩
    exact hlt.not_ge (@hμ₀_min ν hmem hlt.le)
  have hkill_lower : ∀ x ∈ c.lowerSpan μ₀, ∀ v : S, x • v = 0 := by
    intro x hx v
    rw [c.lowerSpan_def] at hx
    refine span_induction (fun _ h ↦ ?_) (zero_smul B v)
      (fun _ _ _ _ h1 h2 ↦ by rw [add_smul, h1, h2, add_zero])
      (fun r _ _ h1 ↦ by rw [smul_assoc, h1, smul_zero]) hx
    rcases h with ⟨⟨ν, u, w⟩, hlt, rfl⟩
    exact hkill_lt ν hlt u w v
  let fK : c.CellModule μ₀ →ₗ[K] S :=
    (c.cellBasis μ₀).constr K fun s ↦ c.basis ⟨μ₀, s, t₀⟩ • v₀
  have hfK_smul (b : B) (x : c.CellModule μ₀) : fK (b • x) = b • fK x := by
    suffices hbas : ∀ s : M μ₀, fK (b • c.cellBasis μ₀ s) = b • fK (c.cellBasis μ₀ s) by
      conv_lhs => rw [← (c.cellBasis μ₀).sum_repr x, Finset.smul_sum, map_sum]
      conv_rhs => rw [← (c.cellBasis μ₀).sum_repr x, map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [smul_comm, map_smul, hbas s, map_smul, smul_comm]
    intro s
    have hcoeff : b • c.cellBasis μ₀ s =
        ∑ u : M μ₀, c.cellRep μ₀ b u s • c.cellBasis μ₀ u := by
      apply (c.cellBasis μ₀).repr.injective
      ext u
      simp [c.cellModuleEquiv_smul, Matrix.mulVec, dotProduct, c.cellModuleEquiv_cellBasis,
        Pi.single_apply, Finsupp.single_apply]
    rw [hcoeff, map_sum]
    have hL : (∑ u : M μ₀, fK (c.cellRep μ₀ b u s • c.cellBasis μ₀ u)) =
        (∑ u : M μ₀, c.cellRep μ₀ b u s • c.basis ⟨μ₀, u, t₀⟩) • v₀ := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [map_smul, Basis.constr_basis, smul_assoc]
    have hR : b • fK (c.cellBasis μ₀ s) = (b * c.basis ⟨μ₀, s, t₀⟩) • v₀ := by
      rw [Basis.constr_basis, mul_smul]
    rw [hL, hR, ← sub_eq_zero, ← sub_smul]
    exact neg_eq_zero.mp (by
      rw [← neg_smul, neg_sub]
      exact hkill_lower _ (c.mul_basis_sub_sum_mem b μ₀ s t₀) v₀)
  let f : c.CellModule μ₀ →ₗ[B] S :=
    { toFun := fK
      map_add' := fK.map_add
      map_smul' := hfK_smul }
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top]
    refine (IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range f)).resolve_left fun hbot ↦ ?_
    have hmem : f (c.cellBasis μ₀ s₀) ∈ (LinearMap.range f) := ⟨c.cellBasis μ₀ s₀, rfl⟩
    rw [hbot, mem_bot] at hmem
    have h0 : f (c.cellBasis μ₀ s₀) = c.basis ⟨μ₀, s₀, t₀⟩ • v₀ :=
      (c.cellBasis μ₀).constr_basis K (fun s ↦ c.basis ⟨μ₀, s, t₀⟩ • v₀) s₀
    exact hnz (h0 ▸ hmem)
  refine ⟨μ₀, f, hsurj, fun hform ↦ ?_⟩
  obtain ⟨y, hy⟩ := hsurj v₀
  have h1 : f (c.basis ⟨μ₀, s₀, t₀⟩ • y) = c.basis ⟨μ₀, s₀, t₀⟩ • v₀ := by
    rw [f.map_smul, hy]
  rw [c.basis_smul, hform] at h1
  simp only [LinearMap.zero_apply, zero_smul, map_zero] at h1
  exact hnz h1.symm

private theorem splits_of_forall_irreducible_dvd {K : Type*} [Field K] {p : K[X]} (hp : p ≠ 0)
    (hirr : ∀ q : K[X], Irreducible q → q ∣ p → q.Splits) : p.Splits := by
  suffices h : ∀ d : ℕ, ∀ p : K[X], p ≠ 0 → p.natDegree ≤ d →
      (∀ q : K[X], Irreducible q → q ∣ p → q.Splits) → p.Splits from
    h p.natDegree p hp le_rfl hirr
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro p hp hdeg hirr
    by_cases h0 : p.natDegree = 0
    · exact Polynomial.Splits.of_natDegree_le_one (by omega)
    · have hnu : ¬ IsUnit p := fun hu ↦ h0 (Polynomial.natDegree_eq_zero_of_isUnit hu)
      obtain ⟨q, hq_irr, r, rfl⟩ := WfDvdMonoid.exists_irreducible_factor hnu hp
      have hq0 : q ≠ 0 := hq_irr.ne_zero
      have hr0 : r ≠ 0 := right_ne_zero_of_mul hp
      have hq_deg : 0 < q.natDegree := by
        by_contra! hqle
        exact hq_irr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr <|
          (Polynomial.degree_eq_natDegree hq0).trans (by simp [Nat.le_zero.mp hqle]))
      have hr_deg : r.natDegree < d := by
        rw [Polynomial.natDegree_mul hq0 hr0] at hdeg
        omega
      have hq_sp : q.Splits := hirr q hq_irr (dvd_mul_right q r)
      have hr_sp : r.Splits := ih r.natDegree hr_deg r hr0 le_rfl fun t ht htr ↦
        hirr t ht (htr.trans (dvd_mul_left r q))
      exact hq_sp.mul hr_sp

/-- **Central splitting theorem**: for any finite-dimensional cellular algebra `B` over a field `K`
and any central element `z : B`, the minimal polynomial `minpoly K z` splits into linear factors
over `K`. -/
theorem IsCellularAlgebra.minpoly_splits_of_central {K B : Type*} [Field K] [Ring B] [Algebra K B]
    [FiniteDimensional K B] (hcell : IsCellularAlgebra K B) {z : B}
    (hz : ∀ b : B, z * b = b * z) : (minpoly K z).Splits := by
  classical
  rw [isCellularAlgebra_def] at hcell
  obtain ⟨Λ, _, M, _, ⟨c⟩⟩ := hcell
  let c₁ := c.pruneEmpty
  let Λ₁ := {μ : Λ // Nonempty (M μ)}
  have hM₁ : ∀ μ : Λ₁, Nonempty (M μ.1) := fun μ ↦ μ.2
  have hFinIdx : Finite (Σ μ : Λ₁, M μ.1 × M μ.1) := Module.Finite.finite_basis c₁.basis
  have hFinΛ₁ : Finite Λ₁ := Finite.of_injective
    (fun μ : Λ₁ ↦ (⟨μ, Classical.choice (hM₁ μ), Classical.choice (hM₁ μ)⟩ :
      Σ μ : Λ₁, M μ.1 × M μ.1))
    (fun _ _ heq ↦ congrArg Sigma.fst heq)
  let _ : ∀ μ : Λ₁, DecidableEq (M μ.1) := fun _ ↦ Classical.decEq _
  have hz_int : IsIntegral K z := Algebra.IsIntegral.isIntegral z
  have hp0 : minpoly K z ≠ 0 := minpoly.ne_zero hz_int
  refine splits_of_forall_irreducible_dvd hp0 fun q hq_irr hqdvd ↦ ?_
  obtain ⟨r, hr_eq⟩ := hqdvd
  have hr0 : r ≠ 0 := by
    rintro rfl; rw [mul_zero] at hr_eq; exact hp0 hr_eq
  have hq0 : q ≠ 0 := hq_irr.ne_zero
  have hq_deg_pos : 0 < q.natDegree := by
    by_contra! hle
    exact hq_irr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr <|
      (Polynomial.degree_eq_natDegree hq0).trans (by simp [Nat.le_zero.mp hle]))
  have hr_deg : r.natDegree < (minpoly K z).natDegree := by
    rw [hr_eq, Polynomial.natDegree_mul hq0 hr0]; omega
  set w : B := Polynomial.aeval z r
  have hw0 : w ≠ 0 := by
    intro h0
    have hdvd : minpoly K z ∣ r := minpoly.dvd K z h0
    have hle := Polynomial.natDegree_le_of_dvd hdvd hr0
    omega
  have hqw : Polynomial.aeval z q * w = 0 := by
    dsimp only [w]
    rw [← map_mul, ← hr_eq, minpoly.aeval]
  let M₀ : Submodule B B := Submodule.span B {w}
  have hM₀_fin : FiniteDimensional K M₀ :=
    FiniteDimensional.of_injective (M₀.restrictScalars K).subtype Subtype.val_injective
  have hM₀_bot : (⊥ : Submodule B M₀) < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have hmem : (⟨w, Submodule.subset_span (Set.mem_singleton w)⟩ : M₀) ∈
        (⊤ : Submodule B M₀) := trivial
    rw [← htop, mem_bot, Subtype.mk_eq_mk] at hmem
    exact hw0 hmem
  obtain ⟨N, -, hco⟩ := exists_coatom_le (K := K) (⊥ : Submodule B M₀) hM₀_bot
  let S := M₀ ⧸ N
  have hS_simple : IsSimpleModule B S := (isSimpleModule_iff_isCoatom).mpr hco
  let _ : Nontrivial S := IsSimpleModule.nontrivial B S
  obtain ⟨μ₀, f, hsurj, hform⟩ := exists_cellModule_nonzero_of_isSimpleModule c₁ S
  obtain ⟨lam, hlam⟩ := central_smul_cellModule_eq_scalar c₁ hform hz
  have hz_S : ∀ v : S, z • v = lam • v := by
    intro v
    obtain ⟨y, rfl⟩ := hsurj v
    have hsmul : z • f y = f (z • y) := (f.map_smul z y).symm
    have hK : f (lam • y) = lam • f y := (f.restrictScalars K).map_smul lam y
    rw [hsmul, hlam y, hK]
  have haeval_S : ∀ g : K[X], ∀ v : S, Polynomial.aeval z g • v = g.eval lam • v := by
    intro g v
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ ih₁ ih₂ =>
      simp only [map_add, add_smul, Polynomial.eval_add, ih₁, ih₂]
    | monomial n a =>
      simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial]
      have hpow : ∀ k : ℕ, (z ^ k) • v = (lam ^ k) • v := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', mul_smul, hz_S (z ^ k • v), ih, smul_smul, mul_comm, ← pow_succ]
      rw [← Algebra.smul_def, smul_assoc, hpow n, smul_smul]
  have hq_kill : ∀ v : S, Polynomial.aeval z q • v = 0 := by
    intro v
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective N v
    change Submodule.Quotient.mk (Polynomial.aeval z q • (⟨x, hx⟩ : M₀)) = 0
    suffices hzero : Polynomial.aeval z q * x = 0 by
      have : (Polynomial.aeval z q • (⟨x, hx⟩ : M₀) : M₀) = 0 := Subtype.ext hzero
      rw [this, Submodule.Quotient.mk_zero]
    rw [Submodule.mem_span_singleton] at hx
    obtain ⟨b, rfl⟩ := hx
    have hcomm : ∀ g : K[X], Polynomial.aeval z g * b = b * Polynomial.aeval z g := by
      intro g
      induction g using Polynomial.induction_on' with
      | add g₁ g₂ ih₁ ih₂ => simp only [map_add, add_mul, mul_add, ih₁, ih₂]
      | monomial k a =>
        simp only [Polynomial.aeval_monomial, ← Algebra.smul_def, smul_mul_assoc, mul_smul_comm]
        congr 1
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, hz b, mul_assoc]
    rw [smul_eq_mul, ← mul_assoc, hcomm q, mul_assoc, hqw, mul_zero]
  obtain ⟨v₁, hv₁⟩ := exists_ne (0 : S)
  have hroot : q.eval lam = 0 := by
    by_contra hne
    have h0 := hq_kill v₁
    rw [haeval_S] at h0
    exact hv₁ (smul_eq_zero_iff_right hne |>.mp h0)
  have hdvd_lin : X - C lam ∣ q := Polynomial.dvd_iff_isRoot.mpr hroot
  obtain ⟨u, hu⟩ := hdvd_lin
  have hu_unit : IsUnit u :=
    (hq_irr.isUnit_or_isUnit hu).resolve_left (Polynomial.not_isUnit_X_sub_C lam)
  rw [hu]
  exact (Polynomial.Splits.X_sub_C lam).mul (Polynomial.Splits.of_natDegree_le_one
    (by rw [Polynomial.natDegree_eq_zero_of_isUnit hu_unit]; omega))

end CellularAlgebra

/-! ### 2. Dihedral Field Cellularity Equivalence, Real Cellularity, and Rational Witness -/

namespace DihedralGroup

open CellularAlgebra

/-- Over any field `K` and any `n ≥ 1`, `MonoidAlgebra K (DihedralGroup n)` is a cellular
`K`-algebra if and only if the minimal polynomial of `dihedralTrace K n` splits into linear factors
over `K`. -/
theorem isCellularAlgebra_iff_minpoly_splits {K : Type*} [Field K] (n : ℕ) [NeZero n] :
    IsCellularAlgebra K (MonoidAlgebra K (DihedralGroup n)) ↔
      (minpoly K (dihedralTrace K n)).Splits :=
  ⟨fun hcell ↦ hcell.minpoly_splits_of_central (dihedralTrace_mul_comm K n),
    fun hsp ↦ (isCellularWith_of_minpoly_splits n hsp).isCellularAlgebra⟩

/-- Over any field `K` and any `n ≥ 1`, `MonoidAlgebra K (DihedralGroup n)` is cellular with
respect to group inversion `PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup n)` if and only if
the minimal polynomial of `dihedralTrace K n` splits into linear factors over `K`. -/
theorem isCellularWith_iff_minpoly_splits {K : Type*} [Field K] (n : ℕ) [NeZero n] :
    IsCellularWith K (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup n)) ↔
      (minpoly K (dihedralTrace K n)).Splits :=
  ⟨fun hcell ↦ hcell.isCellularAlgebra.minpoly_splits_of_central (dihedralTrace_mul_comm K n),
    isCellularWith_of_minpoly_splits n⟩

/-- Over any field `K` and any `n ≥ 1`, existential cellularity of
`MonoidAlgebra K (DihedralGroup n)` is equivalent to cellularity with respect to canonical group
inversion `PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup n)`. -/
theorem isCellularAlgebra_iff_isCellularWith {K : Type*} [Field K] (n : ℕ) [NeZero n] :
    IsCellularAlgebra K (MonoidAlgebra K (DihedralGroup n)) ↔
      IsCellularWith K (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup n)) :=
  (isCellularAlgebra_iff_minpoly_splits n).trans (isCellularWith_iff_minpoly_splits n).symm

/-- **Field cellularity TFAE for finite dihedral group algebras**: over any field `K` and any
`n ≥ 1`, existential cellularity, group-inversion cellularity, and linear splitting of
`minpoly K (dihedralTrace K n)` are mutually equivalent. -/
theorem isCellularAlgebra_tfae {K : Type*} [Field K] (n : ℕ) [NeZero n] :
    List.TFAE
      [IsCellularAlgebra K (MonoidAlgebra K (DihedralGroup n)),
        IsCellularWith K (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup n)),
        (minpoly K (dihedralTrace K n)).Splits] := by
  tfae_have 1 → 3 := (isCellularAlgebra_iff_minpoly_splits n).mp
  tfae_have 3 → 2 := isCellularWith_of_minpoly_splits n
  tfae_have 2 → 1 := IsCellularWith.isCellularAlgebra
  tfae_finish

private theorem pow_mod_eq_pow_aux {R : Type*} [CommRing R] {n : ℕ} {ζ : R} (hζ : ζ ^ n = 1)
    (m : ℕ) : ζ ^ (m % n) = ζ ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m n]
  rw [pow_add, pow_mul, hζ, one_pow, mul_one]

private theorem zmod_pow_add_aux {R : Type*} [CommRing R] {n : ℕ} [NeZero n] {ζ : R}
    (hζ : ζ ^ n = 1) (a b : ZMod n) : ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  rw [ZMod.val_add, pow_mod_eq_pow_aux hζ, pow_add]

/-- Over `ℝ`, every finite dihedral group algebra `MonoidAlgebra ℝ (DihedralGroup n)` (`n ≥ 1`) is
cellular with respect to group inversion `PaperLib.MonoidAlgebra.invOpEquiv ℝ (DihedralGroup n)`. -/
theorem isCellularWith_real (n : ℕ) [NeZero n] :
    IsCellularWith ℝ (PaperLib.MonoidAlgebra.invOpEquiv ℝ (DihedralGroup n)) := by
  classical
  rw [isCellularWith_iff_minpoly_splits n]
  let θ : ZMod n → ℝ := fun k ↦ 2 * Real.pi * (k.val : ℝ) / (n : ℝ)
  let c : ZMod n → ℝ := fun k ↦ 2 * Real.cos (θ k)
  let P : ℝ[X] := ∏ k : ZMod n, (X - C (c k))
  have hP_ne : P ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ Polynomial.X_sub_C_ne_zero (c k)
  have hP_sp : P.Splits :=
    Polynomial.Splits.prod fun k _ ↦ Polynomial.Splits.X_sub_C (c k)
  suffices haeval : Polynomial.aeval (dihedralTrace ℝ n) P = 0 from
    hP_sp.of_dvd hP_ne (minpoly.dvd ℝ (dihedralTrace ℝ n) haeval)
  let ιRC : MonoidAlgebra ℝ (DihedralGroup n) →ₐ[ℝ] MonoidAlgebra ℂ (DihedralGroup n) :=
    MonoidAlgebra.mapAlgHom (DihedralGroup n) (Algebra.ofId ℝ ℂ)
  have hι_inj : Function.Injective ιRC := fun x y hxy ↦
    MonoidAlgebra.ext <| Finsupp.ext fun g ↦ Complex.ofReal_injective <| by
      have hcoeff := congrArg (fun a : MonoidAlgebra ℂ (DihedralGroup n) ↦ a.coeff g) hxy
      simpa [ιRC] using hcoeff
  apply hι_inj
  rw [map_zero]
  let φ : ℝ[X] →ₐ[ℝ] MonoidAlgebra ℂ (DihedralGroup n) :=
    ιRC.comp (Polynomial.aeval (dihedralTrace ℝ n))
  change φ P = 0
  have hn0 : n ≠ 0 := NeZero.ne n
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  let ζ : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / (n : ℂ))
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn0
  have hζ_pow : ζ ^ n = 1 := hζ.pow_eq_one
  have hζ_sum (m : ZMod n) (hm : m ≠ 0) : ∑ j : ZMod n, ζ ^ (m * j).val = 0 := by
    rcases Nat.exists_eq_succ_of_ne_zero hn0 with ⟨n', rfl⟩
    let ξ : ℂ := ζ ^ m.val
    have hξ_pow : ξ ^ (n' + 1) = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ_pow, one_pow]
    have hξ_ne : ξ ≠ 1 := fun h1 ↦
      hm (ZMod.val_injective (n' + 1) (by
        simpa using Nat.eq_zero_of_dvd_of_lt (hζ.dvd_of_pow_eq_one m.val h1) m.val_lt))
    have hsum_fin : ∑ j : Fin (n' + 1), ξ ^ (j : ℕ) = 0 := by
      have hmul : (∑ j ∈ Finset.range (n' + 1), ξ ^ j) * (ξ - 1) = 0 := by
        rw [geom_sum_mul, hξ_pow, sub_self]
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ ξ ^ j) (n' + 1)]
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hξ_ne)
    have heq_sum : (∑ j : ZMod (n' + 1), ζ ^ (m * j).val) = ∑ j : Fin (n' + 1), ξ ^ (j : ℕ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      conv_lhs => rw [(ZMod.natCast_zmod_val j).symm]
      rw [ZMod.val_mul, pow_mod_eq_pow_aux hζ_pow, ZMod.val_natCast_of_lt j.val_lt, pow_mul]
      rfl
    rw [heq_sum, hsum_fin]
  let ψ : ZMod n → ℂ := fun m ↦ ζ ^ m.val
  have hψ_add (a b : ZMod n) : ψ (a + b) = ψ a * ψ b := zmod_pow_add_aux hζ_pow a b
  have hψ_zero : ψ 0 = 1 := by simp [ψ]
  let f : ZMod n → MonoidAlgebra ℂ (DihedralGroup n) := fun k ↦
    (n : ℂ)⁻¹ • ∑ j : ZMod n, ψ (-(k * j)) • MonoidAlgebra.single (r j) 1
  have hr_mul_f (m k : ZMod n) :
      MonoidAlgebra.single (r m) (1 : ℂ) * f k = ψ (k * m) • f k := by
    dsimp only [f]
    rw [mul_smul_comm, smul_smul, mul_comm (ψ (k * m)) (n : ℂ)⁻¹, ← smul_smul, Finset.mul_sum]
    conv_rhs => rw [Finset.smul_sum]
    refine congrArg (fun x : MonoidAlgebra ℂ (DihedralGroup n) ↦ (n : ℂ)⁻¹ • x)
      (Fintype.sum_equiv (Equiv.addLeft m) _ _ fun j ↦ ?_)
    rw [show (Equiv.addLeft m) j = m + j from rfl, mul_smul_comm, MonoidAlgebra.single_mul_single,
      one_mul, r_mul_r, smul_smul]
    congr 1
    rw [← hψ_add, show k * m + -(k * (m + j)) = -(k * j) by ring]
  have hsum_f : ∑ k : ZMod n, f k = 1 := by
    dsimp only [f]
    rw [← Finset.smul_sum, Finset.sum_comm]
    have hterm (j : ZMod n) :
        (∑ k : ZMod n, ψ (-(k * j)) • MonoidAlgebra.single (r j) (1 : ℂ)) =
          if j = 0 then (n : ℂ) • (1 : MonoidAlgebra ℂ (DihedralGroup n)) else 0 := by
      rw [← Finset.sum_smul]
      split_ifs with hj
      · subst hj
        rw [MonoidAlgebra.one_def, ← DihedralGroup.one_def]
        simp only [mul_zero, neg_zero, hψ_zero, Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul, mul_one, MonoidAlgebra.smul_single']
      · have h0 : ∑ k : ZMod n, ψ (-(k * j)) = 0 := by
          have heq : (∑ k : ZMod n, ψ (-(k * j))) = ∑ k : ZMod n, ζ ^ ((-j) * k).val :=
            Finset.sum_congr rfl fun k _ ↦ congrArg ψ (by ring)
          rw [heq]; exact hζ_sum (-j) (neg_ne_zero.mpr hj)
        rw [h0, zero_smul]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), smul_smul, inv_mul_cancel₀ hnC,
      one_smul]
  have hφ_X : φ X = dihedralTrace ℂ n := by
    simp [φ, ιRC, dihedralTrace_def]
  have hψ_cos (k : ZMod n) : ψ k + ψ (-k) = (c k : ℂ) := by
    have hk_exp : ψ k = Complex.exp (↑(θ k) * Complex.I) := by
      dsimp only [ψ, ζ, θ]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hmul1 : ψ k * ψ (-k) = 1 := by
      rw [← hψ_add, add_neg_cancel, hψ_zero]
    have hmul2 : ψ k * Complex.exp (-↑(θ k) * Complex.I) = 1 := by
      rw [hk_exp, ← Complex.exp_add, show ↑(θ k) * Complex.I + -↑(θ k) * Complex.I = 0 by ring,
        Complex.exp_zero]
    have hnk_exp : ψ (-k) = Complex.exp (-↑(θ k) * Complex.I) :=
      mul_left_cancel₀ (hk_exp ▸ Complex.exp_ne_zero _) (hmul1.trans hmul2.symm)
    rw [hk_exp, hnk_exp, ← Complex.two_cos]
    dsimp only [c]
    push_cast
    rfl
  have hfactor_kill (k : ZMod n) : φ (X - C (c k)) * f k = 0 := by
    have hφ_fac : φ (X - C (c k)) = dihedralTrace ℂ n - (c k : ℂ) • 1 := by
      rw [map_sub, hφ_X]
      have hC : φ (C (c k)) = (c k : ℂ) • 1 := by
        dsimp only [φ, ιRC]
        rw [AlgHom.comp_apply, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, map_smul,
          map_one]
        rfl
      rw [hC]
    rw [hφ_fac, sub_mul, dihedralTrace_def, add_mul, hr_mul_f 1 k, hr_mul_f (-1) k, mul_one,
      mul_neg, mul_one, ← add_smul, hψ_cos k, smul_mul_assoc, one_mul, sub_self]
  have hP_kill (k : ZMod n) : φ P * f k = 0 := by
    have hP_fac : P = (∏ m ∈ Finset.univ.erase k, (X - C (c m))) * (X - C (c k)) := by
      rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun m ↦ X - C (c m)) (Finset.mem_univ k)]
    rw [hP_fac, map_mul, mul_assoc, hfactor_kill k, mul_zero]
  calc φ P = φ P * 1 := (mul_one _).symm
    _ = φ P * ∑ k : ZMod n, f k := by rw [hsum_f]
    _ = ∑ k : ZMod n, φ P * f k := Finset.mul_sum _ _ _
    _ = 0 := Finset.sum_eq_zero fun k _ ↦ hP_kill k

/-- Over `ℝ`, every finite dihedral group algebra `MonoidAlgebra ℝ (DihedralGroup n)` (`n ≥ 1`) is
a cellular `ℝ`-algebra. -/
theorem isCellularAlgebra_real (n : ℕ) [NeZero n] :
    IsCellularAlgebra ℝ (MonoidAlgebra ℝ (DihedralGroup n)) :=
  (isCellularWith_real n).isCellularAlgebra

private theorem rat_sq_add_sub_one_ne_zero (q : ℚ) : q ^ 2 + q - 1 ≠ 0 := by
  intro hq
  have hqb : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
  have habQ : ((q.num ^ 2 + q.num * (q.den : ℤ) - (q.den : ℤ) ^ 2 : ℤ) : ℚ) = 0 := by
    push_cast
    rw [← hqb]
    calc (q * (q.den : ℚ)) ^ 2 + q * (q.den : ℚ) * (q.den : ℚ) - (q.den : ℚ) ^ 2
        = (q ^ 2 + q - 1) * (q.den : ℚ) ^ 2 := by ring
      _ = 0 := by rw [hq, zero_mul]
  have hab : q.num ^ 2 + q.num * (q.den : ℤ) - (q.den : ℤ) ^ 2 = 0 := Int.cast_eq_zero.mp habQ
  have hcop_orig : q.num.natAbs.gcd q.den = 1 := q.reduced
  rcases Int.even_or_odd q.num with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
    rcases Nat.even_or_odd q.den with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [hk, hm] at hcop_orig
    have ha2 : 2 ∣ (k + k).natAbs := by
      have : (2 : ℤ) ∣ k + k := ⟨k, by ring⟩
      exact Int.natAbs_dvd_natAbs.mpr this
    have hb2 : 2 ∣ m + m := ⟨m, by ring⟩
    have hgcd : 2 ∣ (k + k).natAbs.gcd (m + m) := Nat.dvd_gcd ha2 hb2
    rw [hcop_orig] at hgcd
    omega
  · rw [hk, hm] at hab
    push_cast at hab
    have h2 : 2 * (2 * k ^ 2 + 2 * k * (m : ℤ) + k - 2 * (m : ℤ) ^ 2 - 2 * (m : ℤ)) - 1 = 0 := by
      linear_combination hab
    omega
  · rw [hk, hm] at hab
    push_cast at hab
    have h2 : 2 * (2 * k ^ 2 + 2 * k + 2 * k * (m : ℤ) + (m : ℤ) - 2 * (m : ℤ) ^ 2) + 1 = 0 := by
      linear_combination hab
    omega
  · rw [hk, hm] at hab
    push_cast at hab
    have h2 : 2 * (2 * k ^ 2 + 3 * k + 2 * k * (m : ℤ) - (m : ℤ) - 2 * (m : ℤ) ^ 2) + 1 = 0 := by
      linear_combination hab
    omega

/-- **Rational non-cellularity of `ℚ[D₅]`**: the finite dihedral group algebra
`MonoidAlgebra ℚ (DihedralGroup 5)` is not cellular over `ℚ` (with respect to any `ℚ`-algebra
anti-involution), even though `char(ℚ) = 0 ∤ 5`. -/
theorem not_isCellularAlgebra_rat_five :
    ¬ IsCellularAlgebra ℚ (MonoidAlgebra ℚ (DihedralGroup 5)) := by
  rw [isCellularAlgebra_iff_minpoly_splits 5]
  intro hsp
  let A := MonoidAlgebra ℚ (DihedralGroup 5)
  let z : A := dihedralTrace ℚ 5
  let rElem : ZMod 5 → A := fun j ↦ MonoidAlgebra.single (r j) 1
  have hr_mul (i j : ZMod 5) : rElem i * rElem j = rElem (i + j) := by
    dsimp only [rElem]
    rw [MonoidAlgebra.single_mul_single, r_mul_r, mul_one]
  have hz_eq : z = rElem 1 + rElem 4 := by
    change MonoidAlgebra.single (r 1) 1 + MonoidAlgebra.single (r (-1)) 1 = rElem 1 + rElem 4
    rw [show (-1 : ZMod 5) = 4 by decide]
  have hone_eq : (1 : A) = rElem 0 := by
    rw [MonoidAlgebra.one_def, DihedralGroup.one_def]
  let sR : A := rElem 0 + rElem 1 + rElem 2 + rElem 3 + rElem 4
  have hr1_sR : rElem 1 * sR = sR := by
    dsimp only [sR]
    simp only [mul_add, hr_mul]
    rw [show (1 + 0 : ZMod 5) = 1 by decide, show (1 + 1 : ZMod 5) = 2 by decide,
      show (1 + 2 : ZMod 5) = 3 by decide, show (1 + 3 : ZMod 5) = 4 by decide,
      show (1 + 4 : ZMod 5) = 0 by decide]
    abel
  have hr4_sR : rElem 4 * sR = sR := by
    dsimp only [sR]
    simp only [mul_add, hr_mul]
    rw [show (4 + 0 : ZMod 5) = 4 by decide, show (4 + 1 : ZMod 5) = 0 by decide,
      show (4 + 2 : ZMod 5) = 1 by decide, show (4 + 3 : ZMod 5) = 2 by decide,
      show (4 + 4 : ZMod 5) = 3 by decide]
    abel
  have hz2_eq : z ^ 2 + z - 1 = sR := by
    have hz_sq : z ^ 2 = rElem 2 + rElem 0 + rElem 0 + rElem 3 := by
      rw [sq, hz_eq, add_mul, mul_add, mul_add, hr_mul, hr_mul, hr_mul, hr_mul,
        show (1 + 1 : ZMod 5) = 2 by decide, show (1 + 4 : ZMod 5) = 0 by decide,
        show (4 + 1 : ZMod 5) = 0 by decide, show (4 + 4 : ZMod 5) = 3 by decide]
      abel
    rw [hz_sq, hz_eq, hone_eq]
    dsimp only [sR]
    abel
  let Q₁ : ℚ[X] := X - C 2
  let Q₂ : ℚ[X] := X ^ 2 + X - 1
  have haeval_prod : Polynomial.aeval z (Q₁ * Q₂) = 0 := by
    have hQ₁ : Polynomial.aeval z Q₁ = z - (2 : ℚ) • (1 : A) := by
      simp [Q₁, Algebra.algebraMap_eq_smul_one]
    have hQ₂ : Polynomial.aeval z Q₂ = sR := by
      have : Polynomial.aeval z Q₂ = z ^ 2 + z - 1 := by simp [Q₂]
      rw [this, hz2_eq]
    rw [map_mul, hQ₁, hQ₂, sub_mul, hz_eq, add_mul, hr1_sR, hr4_sR, smul_mul_assoc, one_mul,
      two_smul, sub_self]
  have haeval_Q₁_ne : Polynomial.aeval z Q₁ ≠ 0 := by
    intro h0
    have hcoeff : (Polynomial.aeval z Q₁).coeff (r 1) = (0 : A).coeff (r 1) :=
      congrArg (fun x : A ↦ x.coeff (r 1)) h0
    have hQ₁ : Polynomial.aeval z Q₁ = rElem 1 + rElem 4 - (2 : ℚ) • rElem 0 := by
      simp [Q₁, Algebra.algebraMap_eq_smul_one, hz_eq, hone_eq]
    have hc1 : (rElem 1).coeff (r 1) = 1 := by simp [rElem]
    have hc4 : (rElem 4).coeff (r 1) = 0 := by
      dsimp only [rElem]
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply,
        ite_eq_right (fun h ↦ (by decide : (4 : ZMod 5) ≠ 1) (r.inj h))]
    have hc0 : (rElem 0).coeff (r 1) = 0 := by
      dsimp only [rElem]
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply,
        ite_eq_right (fun h ↦ (by decide : (0 : ZMod 5) ≠ 1) (r.inj h))]
    rw [hQ₁, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.coeff_add,
      Finsupp.add_apply, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
      MonoidAlgebra.coeff_zero, Finsupp.zero_apply, hc1, hc4, hc0] at hcoeff
    norm_num at hcoeff
  let p : ℚ[X] := minpoly ℚ z
  have hp_sp : p.Splits := hsp
  have hp_monic : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral z)
  have hp_dvd : p ∣ Q₁ * Q₂ := minpoly.dvd ℚ z haeval_prod
  have hroot_two : ∀ a ∈ p.roots, a = 2 := by
    intro a ha
    have hp_eval : p.eval a = 0 := Polynomial.isRoot_of_mem_roots ha
    obtain ⟨g, hg⟩ := hp_dvd
    have hprod_eval : (Q₁ * Q₂).eval a = 0 := by
      rw [hg, Polynomial.eval_mul, hp_eval, zero_mul]
    rw [Polynomial.eval_mul] at hprod_eval
    have hQ₁_eval : Q₁.eval a = a - 2 := by simp [Q₁]
    have hQ₂_eval : Q₂.eval a = a ^ 2 + a - 1 := by simp [Q₂]
    rw [hQ₁_eval, hQ₂_eval] at hprod_eval
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod_eval).resolve_right (rat_sq_add_sub_one_ne_zero a))
  have hroots_rep : p.roots = Multiset.replicate p.roots.card 2 :=
    Multiset.eq_replicate.mpr ⟨rfl, hroot_two⟩
  have hp_pow : p = Q₁ ^ p.roots.card := by
    conv_lhs =>
      rw [hp_sp.eq_prod_roots, hp_monic.leadingCoeff, map_one, one_mul, hroots_rep,
        Multiset.map_replicate, Multiset.prod_replicate]
  set k := p.roots.card
  rcases k with _ | _ | k
  · have haeval1 : Polynomial.aeval z p = 0 := minpoly.aeval ℚ z
    rw [hp_pow, pow_zero, map_one] at haeval1
    have hc := congrArg (fun x : A ↦ x.coeff (r 0)) haeval1
    rw [hone_eq] at hc
    simp [rElem] at hc
  · have haeval1 : Polynomial.aeval z p = 0 := minpoly.aeval ℚ z
    rw [hp_pow, pow_one] at haeval1
    exact haeval_Q₁_ne haeval1
  · have hsq_dvd : Q₁ ^ 2 ∣ Q₁ * Q₂ := by
      refine dvd_trans ?_ hp_dvd
      rw [hp_pow]
      exact pow_dvd_pow Q₁ (by omega)
    obtain ⟨u, hu⟩ := hsq_dvd
    have hQ₁_ne : Q₁ ≠ 0 := Polynomial.X_sub_C_ne_zero 2
    have hcancel : Q₂ = Q₁ * u :=
      mul_left_cancel₀ hQ₁_ne (by linear_combination hu)
    have heval2 := congrArg (Polynomial.eval (2 : ℚ)) hcancel
    have hL : Q₂.eval 2 = 5 := by norm_num [Q₂]
    have hR : (Q₁ * u).eval 2 = 0 := by simp [Q₁]
    rw [hL, hR] at heval2
    norm_num at heval2

end DihedralGroup
