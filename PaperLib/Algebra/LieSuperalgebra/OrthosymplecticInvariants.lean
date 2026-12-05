module

public import PaperLib.Algebra.LieSuperalgebra.Orthosymplectic

import Mathlib.Tactic.Ring

/-!
# Orthosymplectic Invariant Potentials on Semi-Free Superalgebras

Exact algebraic characterization of $\mathfrak{osp}(1|2M)$-invariant polynomial potentials in the
semi-free supercommutative algebra
$S_M = R[\sigma] \otimes_R \Lambda_R(\theta_1, \dots, \theta_M, \bar{\theta}_1, \dots,
\bar{\theta}_M)$
over any $\mathbb{Q}$-algebra $R$: construction of the canonical degree-$(2M+1)$ potential
`LieSuperalgebra.ospPowerPotential`, its square identity against
`ospQuadInvariant R M ^ (2 * M + 1)` via `PaperLib.Algebra.Superalgebra.polySuperPower_sq`,
nonvanishing over nontrivial $\mathbb{Q}$-algebras, annihilation equivalence
`LieSuperalgebra.apply_ospSubmodule_eq_zero_iff`, the coefficient recurrence for
supercharge-annihilated `Sp(2M)`-invariant potentials, vanishing of all subcritical ($n < M$)
$\mathfrak{osp}(1|2M)$-invariant potentials, exact $1$-dimensional uniqueness of
`ospPowerPotential R M` at degree $2M+1$, and concrete non-degenerate witnesses for $M = 1$ and
$M = 2$.

## Main declarations

- `LieSuperalgebra.ospSymmetricPotential`, `LieSuperalgebra.ospSymmetricPotential_def`,
  `LieSuperalgebra.ospSymmetricPotential_mem_zero`: homogeneous $\mathrm{Sp}(2M)$-invariant
  degree-$(2n+1)$ potentials in $S_M$.
- `LieSuperalgebra.ospPowerPotential`, `LieSuperalgebra.ospPowerPotential_def`,
  `LieSuperalgebra.ospPowerPotential_mem_zero`, `LieSuperalgebra.ospPowerPotential_sq`,
  `LieSuperalgebra.ospPowerPotential_ne_zero`: canonical degree-$(2M+1)$
  $\mathfrak{osp}(1|2M)$-invariant superpower potential.
- `LieSuperalgebra.ospOddQ_ospPowerPotential`, `LieSuperalgebra.ospOddQBar_ospPowerPotential`,
  `LieSuperalgebra.apply_ospSubmodule_eq_zero_iff`,
  `LieSuperalgebra.apply_ospPowerPotential_eq_zero`.
- `LieSuperalgebra.ospSymmetricPotential_coeff_recurrence`,
  `LieSuperalgebra.ospSymmetricPotential_subcritical_eq_zero`,
  `LieSuperalgebra.ospSymmetricPotential_mem_ospInvariant_iff`,
  `LieSuperalgebra.ospSymmetricPotential_eq_smul_ospPowerPotential`.
- `LieSuperalgebra.exists_osp_one_two_witness`, `LieSuperalgebra.exists_osp_one_four_witness`:
  concrete non-degenerate witnesses under standard Lean axioms.
-/

public section

open Superalgebra PaperLib.Algebra.Superalgebra
open scoped TensorProduct

namespace LieSuperalgebra

section OspInvariantPotentials

private abbrev SAlg (R : Type*) [CommRing R] (M : ℕ) :=
  SemiFreeAlgebra R Unit (Fin M ⊕ Fin M)

private lemma superderivation_even_pow {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {𝒜 : ZMod 2 → Submodule R A} [SetLike.GradedOne 𝒜] [SetLike.GradedMul 𝒜]
    [DirectSum.Decomposition 𝒜] [IsSuperCommutative 𝒜] {d : ZMod 2} {D : A →ₗ[R] A}
    (hD : IsSuperderivation 𝒜 d D) {x : A} (hx : x ∈ 𝒜 0) (m : ℕ) :
    D (x ^ m) = m • (x ^ (m - 1) * D x) := by
  induction m with
  | zero => simp [hD.map_one]
  | succ m ih =>
    have hxm : x ^ m ∈ 𝒜 0 := Nat.rec (by simpa using SetLike.one_mem_graded 𝒜)
      (fun _ ih' ↦ by rw [pow_succ, ← add_zero (0 : ZMod 2)]; exact SetLike.mul_mem_graded ih' hx) m
    rw [pow_succ, hD.leibniz hxm x, koszulSign_zero_right, one_smul, ih]
    rcases m with _ | m
    · simp
    · simp only [Nat.add_one_sub_one]
      have hcomm : Commute x (D x) := commute_of_mem_zero hx (D x)
      rw [smul_mul_assoc, mul_assoc, hcomm.symm.eq, ← mul_assoc, ← pow_succ]
      exact (succ_nsmul _ (m + 1)).symm

private lemma grassmannPairSum_pow_mul_oddGen_eq_zero {R : Type*} [CommRing R] {M : ℕ}
    (j : Fin M ⊕ Fin M) :
    grassmannPairSum (R := R) (ι₀ := Unit) M ^ M * oddGen j = 0 := by
  rw [grassmannPairSum_pow_top, smul_mul_assoc]
  let k : Fin M := Sum.elim id id j
  suffices h : ((List.finRange M).map fun i : Fin M ↦
      oddGen (R := R) (ι₀ := Unit) (Sum.inl i) * oddGen (Sum.inr i)).prod *
      oddGen j = 0 by
    rw [h, smul_zero]
  have hmem : oddGen (R := R) (ι₀ := Unit) (Sum.inl k) * oddGen (Sum.inr k) ∈
      ((List.finRange M).map fun i : Fin M ↦
        oddGen (R := R) (ι₀ := Unit) (Sum.inl i) * oddGen (R := R) (ι₀ := Unit) (Sum.inr i)) :=
    List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
  obtain ⟨L₁, L₂, hsplit⟩ := List.append_of_mem hmem
  have hcomm : ∀ x ∈ L₂,
      Commute (oddGen (R := R) (ι₀ := Unit) (Sum.inl k) * oddGen (Sum.inr k)) x := by
    intro x hx
    have hxmem : x ∈ ((List.finRange M).map fun i : Fin M ↦
        oddGen (R := R) (ι₀ := Unit) (Sum.inl i) * oddGen (R := R) (ι₀ := Unit) (Sum.inr i)) := by
      rw [hsplit]; simp [hx]
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hxmem
    exact commute_of_mem_zero (𝒜 := semiFreeGrading R Unit (Fin M ⊕ Fin M))
      (odd_mul_odd_mem_zero (oddGen_mem_one (R := R) (ι₀ := Unit) _)
        (oddGen_mem_one (R := R) (ι₀ := Unit) _)) _
  have hL₂ : Commute (oddGen (R := R) (ι₀ := Unit) (Sum.inl k) * oddGen (Sum.inr k)) L₂.prod :=
    Commute.list_prod_right _ _ hcomm
  have hkill : (oddGen (R := R) (ι₀ := Unit) (Sum.inl k) * oddGen (Sum.inr k)) * oddGen j = 0 := by
    rcases j with k' | k'
    · change (oddGen (R := R) (ι₀ := Unit) (Sum.inl k') *
          oddGen (R := R) (ι₀ := Unit) (Sum.inr k')) *
        oddGen (R := R) (ι₀ := Unit) (Sum.inl k') = 0
      rw [mul_assoc, odd_mul_odd_comm (oddGen_mem_one (R := R) (ι₀ := Unit) (Sum.inr k'))
          (oddGen_mem_one (R := R) (ι₀ := Unit) (Sum.inl k')),
        mul_neg, ← mul_assoc, ← sq, oddGen_sq, zero_mul, neg_zero]
    · change (oddGen (R := R) (ι₀ := Unit) (Sum.inl k') *
          oddGen (R := R) (ι₀ := Unit) (Sum.inr k')) *
        oddGen (R := R) (ι₀ := Unit) (Sum.inr k') = 0
      rw [mul_assoc, ← sq, oddGen_sq, mul_zero]
  rw [hsplit, List.prod_append, List.prod_cons, hL₂.eq, mul_assoc, mul_assoc, hkill, mul_zero,
    mul_zero]

private lemma grassmannPairSum_pow_mul_theta_eq_zero {R : Type*} [CommRing R] {M : ℕ}
    (k : Fin M) :
    grassmannPairSum (R := R) (ι₀ := Unit) M ^ M * ospTheta k = 0 := by
  rw [ospTheta_def]; exact grassmannPairSum_pow_mul_oddGen_eq_zero (Sum.inl k)

private lemma grassmannPairSum_pow_mul_thetaBar_eq_zero {R : Type*} [CommRing R] {M : ℕ}
    (k : Fin M) :
    grassmannPairSum (R := R) (ι₀ := Unit) M ^ M * ospThetaBar k = 0 := by
  rw [ospThetaBar_def]; exact grassmannPairSum_pow_mul_oddGen_eq_zero (Sum.inr k)

private noncomputable def coeffSigmaSlice {R ι₁ : Type*} [CommRing R] (m : ℕ) :
    SemiFreeAlgebra R Unit ι₁ →ₗ[R] ExteriorAlgebra R (ι₁ →₀ R) :=
  (TensorProduct.lid R (ExteriorAlgebra R (ι₁ →₀ R))).toLinearMap.comp
    ((MvPolynomial.lcoeff R (Finsupp.single () m)).rTensor (ExteriorAlgebra R (ι₁ →₀ R)))

private lemma coeffSigmaSlice_tmul {R ι₁ : Type*} [CommRing R] (m : ℕ) (p : MvPolynomial Unit R)
    (w : ExteriorAlgebra R (ι₁ →₀ R)) :
    coeffSigmaSlice m (p ⊗ₜ[R] w) = (p.coeff (Finsupp.single () m)) • w := by
  rw [coeffSigmaSlice, LinearMap.comp_apply, LinearMap.rTensor_tmul, MvPolynomial.lcoeff_apply,
    LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul]

private lemma coeffSigmaSlice_sigma_pow_mul {R : Type*} [CommRing R] {M : ℕ} (m r : ℕ)
    (w : ExteriorAlgebra R ((Fin M ⊕ Fin M) →₀ R)) :
    coeffSigmaSlice (R := R) (ι₁ := Fin M ⊕ Fin M) m
      (ospSigma R M ^ r * ((1 : MvPolynomial Unit R) ⊗ₜ[R] w)) =
      if r = m then w else 0 := by
  have hpow : ospSigma R M ^ r =
      (MvPolynomial.X () ^ r) ⊗ₜ[R] (1 : ExteriorAlgebra R ((Fin M ⊕ Fin M) →₀ R)) := by
    induction r with
    | zero => simp [ospSigma_def]; rfl
    | succ r ih =>
      rw [pow_succ, ih, ospSigma_def, evenGen_def, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        ← pow_succ]
  rw [hpow, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, coeffSigmaSlice_tmul,
    MvPolynomial.coeff_X_pow]
  by_cases hrm : r = m
  · subst hrm; simp
  · have hm : Finsupp.single () r ≠ Finsupp.single () m := fun heq ↦
      hrm (Finsupp.single_injective () heq)
    rw [ite_eq_right_iff.mpr (fun heq ↦ False.elim (hm heq)), zero_smul,
      ite_eq_right_iff.mpr (fun heq ↦ False.elim (hrm heq))]

private noncomputable def pairSumExt {R : Type*} [CommRing R] (M : ℕ) :
    ExteriorAlgebra R ((Fin M ⊕ Fin M) →₀ R) :=
  ∑ i : Fin M, ExteriorAlgebra.ι R (Finsupp.single (Sum.inl i) (1 : R)) *
    ExteriorAlgebra.ι R (Finsupp.single (Sum.inr i) (1 : R))

private lemma grassmannPairSum_eq_one_tmul {R : Type*} [CommRing R] (M : ℕ) :
    grassmannPairSum (R := R) (ι₀ := Unit) M =
      (1 : MvPolynomial Unit R) ⊗ₜ[R] pairSumExt (R := R) M := by
  rw [grassmannPairSum_def, pairSumExt, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [oddGen_def, oddGen_def, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

private lemma grassmannPairSum_pow_mul_theta_eq_one_tmul {R : Type*} [CommRing R] {M : ℕ}
    (k : ℕ) (i : Fin M) :
    grassmannPairSum (R := R) (ι₀ := Unit) M ^ k * ospTheta i =
      (1 : MvPolynomial Unit R) ⊗ₜ[R]
        (pairSumExt (R := R) M ^ k * ExteriorAlgebra.ι R (Finsupp.single (Sum.inl i) (1 : R))) := by
  have hpow : grassmannPairSum (R := R) (ι₀ := Unit) M ^ k =
      (1 : MvPolynomial Unit R) ⊗ₜ[R] (pairSumExt (R := R) M ^ k) := by
    induction k with
    | zero => simp; rfl
    | succ k ih =>
      rw [pow_succ, ih, grassmannPairSum_eq_one_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        ← pow_succ]
  rw [hpow, ospTheta_def, oddGen_def, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

private noncomputable def contractCoordExt {R ι : Type*} [CommRing R] (j : ι) :
    ExteriorAlgebra R (ι →₀ R) →ₗ[R] ExteriorAlgebra R (ι →₀ R) :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (ι →₀ R))) (Finsupp.lapply j)

private lemma contractCoordExt_ι_mul_self {R ι : Type*} [CommRing R] (j : ι)
    (x : ExteriorAlgebra R (ι →₀ R)) :
    contractCoordExt (R := R) j (ExteriorAlgebra.ι R (Finsupp.single j (1 : R)) * x) =
      x - ExteriorAlgebra.ι R (Finsupp.single j (1 : R)) * contractCoordExt (R := R) j x := by
  simp [contractCoordExt, CliffordAlgebra.contractLeft_ι_mul]

private lemma contractCoordExt_ι_mul_ne {R ι : Type*} [CommRing R] {j k : ι} (hjk : j ≠ k)
    (x : ExteriorAlgebra R (ι →₀ R)) :
    contractCoordExt (R := R) j (ExteriorAlgebra.ι R (Finsupp.single k (1 : R)) * x) =
      -(ExteriorAlgebra.ι R (Finsupp.single k (1 : R)) * contractCoordExt (R := R) j x) := by
  simp [contractCoordExt, CliffordAlgebra.contractLeft_ι_mul, hjk.symm]

private lemma contractCoordExt_list_prod_notMem {R : Type*} [CommRing R] {M : ℕ}
    (L : List (Fin M)) {j : Fin M ⊕ Fin M} (hj : ∀ a ∈ L, j ≠ Sum.inl a ∧ j ≠ Sum.inr a) :
    contractCoordExt (R := R) j
      (L.map fun i ↦ ExteriorAlgebra.ι R (Finsupp.single (Sum.inl i) (1 : R)) *
        ExteriorAlgebra.ι R (Finsupp.single (Sum.inr i) (1 : R))).prod = 0 := by
  induction L with
  | nil => exact (isSuperderivation_contractLeft (R := R) (Finsupp.lapply j)).map_one
  | cons a t ih =>
    have hja := hj a (List.mem_cons_self ..)
    rw [List.map_cons, List.prod_cons, mul_assoc, contractCoordExt_ι_mul_ne hja.1,
      contractCoordExt_ι_mul_ne hja.2, ih (fun b hb ↦ hj b (List.mem_cons_of_mem _ hb)),
      mul_zero, neg_zero, mul_zero, neg_zero]

private noncomputable def contractPairsExt {R : Type*} [CommRing R] {M : ℕ} : List (Fin M) →
    ExteriorAlgebra R ((Fin M ⊕ Fin M) →₀ R) →ₗ[R]
      ExteriorAlgebra R ((Fin M ⊕ Fin M) →₀ R)
  | [] => LinearMap.id
  | a :: t => (contractPairsExt t).comp
      ((contractCoordExt (R := R) (Sum.inr a)).comp (contractCoordExt (R := R) (Sum.inl a)))

private lemma contractPairsExt_list_prod {R : Type*} [CommRing R] {M : ℕ} (L : List (Fin M))
    (hL : L.Nodup) :
    contractPairsExt (R := R) L
      (L.map fun i ↦ ExteriorAlgebra.ι R (Finsupp.single (Sum.inl i) (1 : R)) *
        ExteriorAlgebra.ι R (Finsupp.single (Sum.inr i) (1 : R))).prod = 1 := by
  induction L with
  | nil => simp [contractPairsExt]
  | cons a t ih =>
    rw [List.nodup_cons] at hL
    have hat : ∀ b ∈ t, (Sum.inl a : Fin M ⊕ Fin M) ≠ Sum.inl b ∧
        (Sum.inl a : Fin M ⊕ Fin M) ≠ Sum.inr b :=
      fun b hb ↦ ⟨fun h ↦ hL.1 ((Sum.inl.inj h) ▸ hb), by simp⟩
    have hat' : ∀ b ∈ t, (Sum.inr a : Fin M ⊕ Fin M) ≠ Sum.inl b ∧
        (Sum.inr a : Fin M ⊕ Fin M) ≠ Sum.inr b :=
      fun b hb ↦ ⟨by simp, fun h ↦ hL.1 ((Sum.inr.inj h) ▸ hb)⟩
    rw [contractPairsExt, LinearMap.comp_apply, LinearMap.comp_apply, List.map_cons,
      List.prod_cons, mul_assoc, contractCoordExt_ι_mul_self,
      contractCoordExt_ι_mul_ne (by simp), contractCoordExt_list_prod_notMem t hat, mul_zero,
      neg_zero, mul_zero, sub_zero, contractCoordExt_ι_mul_self,
      contractCoordExt_list_prod_notMem t hat', mul_zero, sub_zero, ih hL.2]

private noncomputable def semiFreeToExteriorOsp (R : Type*) [CommRing R] (M : ℕ) :
    SAlg R M →ₐ[R] ExteriorAlgebra R ((Fin M ⊕ Fin M) →₀ R) :=
  Algebra.TensorProduct.lift
    ((Algebra.ofId R (ExteriorAlgebra R ((Fin M ⊕ Fin M) →₀ R))).comp (MvPolynomial.aeval 0))
    (AlgHom.id R (ExteriorAlgebra R ((Fin M ⊕ Fin M) →₀ R))) fun _ w ↦ by
      simp only [AlgHom.comp_apply, Algebra.ofId_apply, AlgHom.id_apply]; exact Algebra.commutes _ w

private lemma semiFreeToExteriorOsp_oddGen {R : Type*} [CommRing R] {M : ℕ} (j : Fin M ⊕ Fin M) :
    semiFreeToExteriorOsp R M (oddGen j) = ExteriorAlgebra.ι R (Finsupp.single j (1 : R)) := by
  rw [semiFreeToExteriorOsp, oddGen_def, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
    map_one, map_one, one_mul, AlgHom.id_apply]

private lemma coe_gradeZero_pow_osp {A σ : Type*} [Ring A] [SetLike σ A]
    {𝒜 : ZMod 2 → σ} [SetLike.GradedMonoid 𝒜] (x : ↥(𝒜 0)) (k : ℕ) :
    ((x ^ k : ↥(𝒜 0)) : A) = (x : A) ^ k := by
  induction k with
  | zero => rfl
  | succ _ ih => rw [pow_succ, SetLike.GradeZero.coe_mul, ih, pow_succ]

private lemma grassmannPairSum_pow_pred_mul_pair {R : Type*} [CommRing R] {M : ℕ}
    (i₀ : Fin M) :
    M • (grassmannPairSum (R := R) (ι₀ := Unit) M ^ (M - 1) *
      (grassmannPair (R := R) (ι₀ := Unit) i₀ : SAlg R M)) =
      grassmannPairSum (R := R) (ι₀ := Unit) M ^ M := by
  classical
  have hMpos : 0 < M := Fin.pos i₀
  have hpow : grassmannPairSum (R := R) (ι₀ := Unit) M ^ (M - 1) =
      (M - 1).factorial • ∑ s ∈ (Finset.univ : Finset (Fin M)).powersetCard (M - 1),
        ((∏ i ∈ s, grassmannPair (R := R) (ι₀ := Unit) i :
          ↥(semiFreeGrading R Unit (Fin M ⊕ Fin M) 0)) : SAlg R M) :=
    grassmannPairSum_pow M (M - 1)
  have hprod :
      (∑ s ∈ (Finset.univ : Finset (Fin M)).powersetCard (M - 1),
        ∏ i ∈ s, grassmannPair (R := R) (ι₀ := Unit) i) * grassmannPair i₀ =
      ∏ i : Fin M, grassmannPair (R := R) (ι₀ := Unit) i := by
    rw [Finset.sum_mul, Finset.sum_eq_single (Finset.univ.erase i₀)]
    · exact Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i₀)
    · intro s hs hne
      have hi₀ : i₀ ∈ s := by
        by_contra hnot
        have hsub : s ⊆ Finset.univ.erase i₀ := fun x hx ↦
          Finset.mem_erase.mpr ⟨fun h ↦ hnot (h ▸ hx), Finset.mem_univ x⟩
        have hcard : (Finset.univ.erase i₀).card ≤ s.card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
            (Finset.mem_powersetCard.mp hs).2]
        exact hne (Finset.eq_of_subset_of_card_le hsub hcard)
      rw [← Finset.prod_erase_mul s _ hi₀, mul_assoc, ← sq, grassmannPair_sq, mul_zero]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin]
      exact ⟨Finset.erase_subset _ _, rfl⟩
  have hcoe := congrArg (fun x : ↥(semiFreeGrading R Unit (Fin M ⊕ Fin M) 0) ↦
    (x : SAlg R M)) hprod
  rw [SetLike.GradeZero.coe_mul, AddSubmonoidClass.coe_finsetSum, coe_prod_grassmannPair_univ]
    at hcoe
  rw [hpow, smul_mul_assoc, hcoe, smul_smul, Nat.mul_factorial_pred hMpos.ne',
    grassmannPairSum_pow_top]

private lemma pairSumExt_pow_mul_theta_eval {R : Type*} [CommRing R] {M k : ℕ}
    (hk : k < M) (c : R)
    (hc : c • (pairSumExt (R := R) M ^ k *
      ExteriorAlgebra.ι R (Finsupp.single (Sum.inl ⟨0, Nat.zero_lt_of_lt hk⟩) (1 : R))) = 0) :
    (M.factorial : R) * c = 0 := by
  let i₀ : Fin M := ⟨0, Nat.zero_lt_of_lt hk⟩
  have htmul : c • (grassmannPairSum (R := R) (ι₀ := Unit) M ^ k * ospTheta i₀) = 0 := by
    have h0 := congrArg (fun w ↦ (1 : MvPolynomial Unit R) ⊗ₜ[R] w) hc
    rw [TensorProduct.tmul_smul, TensorProduct.tmul_zero,
      ← grassmannPairSum_pow_mul_theta_eq_one_tmul] at h0
    exact h0
  have hmul := congrArg (fun x ↦
    M • (grassmannPairSum (R := R) (ι₀ := Unit) M ^ (M - 1 - k) * x * ospThetaBar i₀)) htmul
  simp only [mul_zero, zero_mul, smul_zero] at hmul
  have hid : M • (grassmannPairSum (R := R) (ι₀ := Unit) M ^ (M - 1 - k) *
      (c • (grassmannPairSum (R := R) (ι₀ := Unit) M ^ k * ospTheta i₀)) * ospThetaBar i₀) =
      c • (grassmannPairSum (R := R) (ι₀ := Unit) M ^ M) := by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_comm M c, mul_assoc,
      mul_assoc (grassmannPairSum (R := R) (ι₀ := Unit) M ^ k),
      ← mul_assoc (grassmannPairSum (R := R) (ι₀ := Unit) M ^ (M - 1 - k)), ← pow_add,
      show M - 1 - k + k = M - 1 by omega, ospTheta_def, ospThetaBar_def, ← coe_grassmannPair,
      grassmannPairSum_pow_pred_mul_pair]
  rw [hid] at hmul
  let F : SAlg R M →ₗ[R] R :=
    (exteriorAugmentation R ((Fin M ⊕ Fin M) →₀ R)).toLinearMap.comp
      ((contractPairsExt (R := R) (List.finRange M)).comp
        (semiFreeToExteriorOsp R M).toLinearMap)
  have hF : F (grassmannPairSum (R := R) (ι₀ := Unit) M ^ M) = (M.factorial : R) := by
    rw [grassmannPairSum_pow_top, map_nsmul]
    simp only [F, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_list_prod, List.map_map]
    have hmap : ((List.finRange M).map (semiFreeToExteriorOsp R M ∘
        fun i : Fin M ↦ oddGen (R := R) (ι₀ := Unit) (Sum.inl i) * oddGen (Sum.inr i))) =
        (List.finRange M).map fun i : Fin M ↦
          ExteriorAlgebra.ι R (Finsupp.single (Sum.inl i) (1 : R)) *
            ExteriorAlgebra.ι R (Finsupp.single (Sum.inr i) (1 : R)) :=
      List.map_congr_left fun i _ ↦ by
        simp [Function.comp_apply, map_mul, semiFreeToExteriorOsp_oddGen]
    rw [hmap, contractPairsExt_list_prod _ (List.nodup_finRange M), map_one, nsmul_eq_mul, mul_one]
  have hFc := congrArg F hmul
  rw [map_smul, map_zero, hF, smul_eq_mul, mul_comm] at hFc
  exact hFc

private lemma mem_zero_pow {R ι₀ ι₁ : Type*} [CommRing R] {x : SemiFreeAlgebra R ι₀ ι₁}
    (hx : x ∈ semiFreeGrading R ι₀ ι₁ 0) (m : ℕ) :
    x ^ m ∈ semiFreeGrading R ι₀ ι₁ 0 := by
  induction m with
  | zero => simpa using SetLike.one_mem_graded (semiFreeGrading R ι₀ ι₁)
  | succ _ ih => rw [pow_succ, ← add_zero (0 : ZMod 2)]; exact SetLike.mul_mem_graded ih hx

variable (R : Type*) [CommRing R]

/-- Homogeneous $\mathrm{Sp}(2M)$-invariant degree-$(2n+1)$ potential in
`SemiFreeAlgebra R Unit (Fin M ⊕ Fin M)`:
`∑ k : Fin (n + 1), c k • (σ ^ (2 * (n - k) + 1) * grassmannPairSum M ^ k)`. -/
noncomputable def ospSymmetricPotential (M n : ℕ) (c : Fin (n + 1) → R) :
    SemiFreeAlgebra R Unit (Fin M ⊕ Fin M) :=
  ∑ k : Fin (n + 1),
    c k • (ospSigma R M ^ (2 * (n - k.1) + 1) * grassmannPairSum (R := R) (ι₀ := Unit) M ^ k.1)

/-- Definitional unfolding of `ospSymmetricPotential`. -/
theorem ospSymmetricPotential_def (M n : ℕ) (c : Fin (n + 1) → R) :
    ospSymmetricPotential R M n c =
      ∑ k : Fin (n + 1), c k •
        (ospSigma R M ^ (2 * (n - k.1) + 1) * grassmannPairSum (R := R) (ι₀ := Unit) M ^ k.1) := by
  rfl

/-- `ospSymmetricPotential R M n c` lies in the even graded piece `0`. -/
theorem ospSymmetricPotential_mem_zero (M n : ℕ) (c : Fin (n + 1) → R) :
    ospSymmetricPotential R M n c ∈ semiFreeGrading R Unit (Fin M ⊕ Fin M) 0 := by
  refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ (c k) ?_
  rw [← add_zero (0 : ZMod 2)]
  exact SetLike.mul_mem_graded (mem_zero_pow (ospSigma_mem_zero R M) _)
    (mem_zero_pow (grassmannPairSum_mem_zero M) _)

/-- The canonical $\mathrm{OSp}(1|2M)$-invariant degree-$(2M+1)$ polynomial superpower potential
`polySuperPower M M (2 • grassmannPairSum M)` evaluated at `ospSigma R M` over a `ℚ`-algebra `R`. -/
noncomputable def ospPowerPotential [Algebra ℚ R] (M : ℕ) :
    SemiFreeAlgebra R Unit (Fin M ⊕ Fin M) :=
  ospSymmetricPotential R M M fun k ↦
    (Ring.choose (((2 * M + 1 : ℕ) : ℚ) / 2) k.1 * (2 : ℚ) ^ k.1) • (1 : R)

/-- Definitional unfolding of `ospPowerPotential`. -/
theorem ospPowerPotential_def [Algebra ℚ R] (M : ℕ) :
    ospPowerPotential R M = ospSymmetricPotential R M M fun k ↦
      (Ring.choose (((2 * M + 1 : ℕ) : ℚ) / 2) k.1 * (2 : ℚ) ^ k.1) • (1 : R) := by rfl

/-- `ospPowerPotential R M` lies in the even graded piece `0`. -/
theorem ospPowerPotential_mem_zero [Algebra ℚ R] (M : ℕ) :
    ospPowerPotential R M ∈ semiFreeGrading R Unit (Fin M ⊕ Fin M) 0 :=
  ospSymmetricPotential_mem_zero R M M _

variable {R}

/-- Over any `ℚ`-algebra `R`, `ospPowerPotential R M ^ 2 = ospQuadInvariant R M ^ (2 * M + 1)`. -/
theorem ospPowerPotential_sq [Algebra ℚ R] (M : ℕ) :
    ospPowerPotential R M ^ 2 = ospQuadInvariant R M ^ (2 * M + 1) := by
  let B := ↥(semiFreeGrading R Unit (Fin M ⊕ Fin M) 0)
  let σB : B := ⟨ospSigma R M, ospSigma_mem_zero R M⟩
  let yB : B := ⟨grassmannPairSum (R := R) (ι₀ := Unit) M, grassmannPairSum_mem_zero M⟩
  let algB : Algebra ℚ B := Algebra.compHom B (algebraMap ℚ R)
  let twoYB : B := yB + yB
  have hy_nil : yB ^ (M + 1) = 0 := by
    apply Subtype.ext
    rw [coe_gradeZero_pow_osp, ZeroMemClass.coe_zero]
    exact grassmannPairSum_pow_succ_eq_zero M
  have htwo_nil : twoYB ^ (M + 1) = 0 := by
    rw [show twoYB = yB + yB from rfl, ← two_nsmul, nsmul_eq_mul,
      (Nat.cast_commute 2 yB).mul_pow, hy_nil, mul_zero]
  have heval_pot : ((Polynomial.eval σB (polySuperPower M M twoYB) : B) : SAlg R M) =
      ospPowerPotential R M := by
    rw [polySuperPower_def, ← Polynomial.coe_evalRingHom σB, map_sum]
    simp_rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
    rw [AddSubmonoidClass.coe_finsetSum, ospPowerPotential_def, ospSymmetricPotential_def]
    refine (Finset.sum_bij (fun i hi ↦ (⟨i, Finset.mem_range.mp hi⟩ : Fin (M + 1)))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by injection h)
      (fun k _ ↦ ⟨k.1, Finset.mem_range.mpr k.2, Fin.ext rfl⟩) fun i hi ↦ ?_)
    have hsmul : ∀ (q : ℚ) (z : B),
        ((@HSMul.hSMul ℚ B B (@instHSMul ℚ B (@Algebra.toSMul ℚ B _ _ algB)) q z : B) :
          SAlg R M) = (q • (1 : R)) • (z : SAlg R M) := fun q z ↦ by
      rw [@Algebra.smul_def ℚ B _ _ algB, SetLike.GradeZero.coe_mul]
      have halg : ((@algebraMap ℚ B _ _ algB q : B) : SAlg R M) =
          (q • (1 : R)) • (1 : SAlg R M) := by
        change ((algebraMap R B (algebraMap ℚ R q) : B) : SAlg R M) =
          (q • (1 : R)) • (1 : SAlg R M)
        rw [Algebra.algebraMap_eq_smul_one, SetLike.val_smul]
        change (algebraMap ℚ R q) • (1 : SAlg R M) = (q • (1 : R)) • (1 : SAlg R M)
        rw [Algebra.smul_def q (1 : R), mul_one]
      rw [halg, Algebra.smul_mul_assoc, one_mul]
    have hm : grassmannPairSum (R := R) (ι₀ := Unit) M ^ i *
          ospSigma R M ^ (2 * (M - i) + 1) =
        ospSigma R M ^ (2 * (M - i) + 1) *
          grassmannPairSum (R := R) (ι₀ := Unit) M ^ i := by
      have hmB := congrArg (fun b : B ↦ (b : SAlg R M))
        (mul_comm (yB ^ i) (σB ^ (2 * (M - i) + 1)))
      rw [SetLike.GradeZero.coe_mul, coe_gradeZero_pow_osp, coe_gradeZero_pow_osp] at hmB
      exact hmB
    have htwoPow : twoYB ^ i =
        @HSMul.hSMul ℚ B B (@instHSMul ℚ B (@Algebra.toSMul ℚ B _ _ algB))
          ((2 : ℚ) ^ i) (yB ^ i) := by
      rw [show twoYB = yB + yB from rfl, ← two_nsmul, nsmul_eq_mul,
        (Nat.cast_commute 2 yB).mul_pow, @Algebra.smul_def ℚ B _ _ algB, map_pow, map_ofNat,
        Nat.cast_ofNat]
    have hmul_smul : ∀ (q₁ q₂ : ℚ) (z : B),
        @HSMul.hSMul ℚ B B (@instHSMul ℚ B (@Algebra.toSMul ℚ B _ _ algB)) q₁
          (@HSMul.hSMul ℚ B B (@instHSMul ℚ B (@Algebra.toSMul ℚ B _ _ algB)) q₂ z) =
        @HSMul.hSMul ℚ B B (@instHSMul ℚ B (@Algebra.toSMul ℚ B _ _ algB)) (q₁ * q₂) z := by
      intro q₁ q₂ z
      rw [@Algebra.smul_def ℚ B _ _ algB, @Algebra.smul_def ℚ B _ _ algB,
        @Algebra.smul_def ℚ B _ _ algB, map_mul, mul_assoc]
    rw [htwoPow, hmul_smul, SetLike.GradeZero.coe_mul, hsmul, coe_gradeZero_pow_osp,
      coe_gradeZero_pow_osp, Algebra.smul_mul_assoc, hm]
  have heval_quad : ((Polynomial.eval σB
        ((Polynomial.X ^ 2 + Polynomial.C twoYB) ^ (2 * M + 1)) : B) : SAlg R M) =
      ospQuadInvariant R M ^ (2 * M + 1) := by
    dsimp only [twoYB]
    rw [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, coe_gradeZero_pow_osp, Submodule.coe_add,
      coe_gradeZero_pow_osp, Submodule.coe_add, ← two_smul R, ← ospQuadInvariant_def]
  have hsqB := congrArg (Polynomial.eval σB) (polySuperPower_sq le_rfl htwo_nil)
  rw [Polynomial.eval_pow] at hsqB
  have hcoe := congrArg (fun b : B ↦ (b : SAlg R M)) hsqB
  rw [coe_gradeZero_pow_osp, heval_pot, heval_quad] at hcoe
  exact hcoe

/-- Over any nontrivial `ℚ`-algebra `R`, `ospPowerPotential R M ≠ 0`. -/
theorem ospPowerPotential_ne_zero [Algebra ℚ R] [Nontrivial R] (M : ℕ) :
    ospPowerPotential R M ≠ 0 := by
  intro h0
  have hbody := congrArg (semiFreeBodyProj R Unit (Fin M ⊕ Fin M)) h0
  rw [map_zero, ospPowerPotential_def, ospSymmetricPotential_def, map_sum,
    Finset.sum_eq_single (0 : Fin (M + 1))] at hbody
  · have hσ : semiFreeBodyProj R Unit (Fin M ⊕ Fin M) (ospSigma R M) = MvPolynomial.X () := by
      rw [ospSigma_def, semiFreeBodyProj_evenGen]
    have hy : semiFreeBodyProj R Unit (Fin M ⊕ Fin M)
        (grassmannPairSum (R := R) (ι₀ := Unit) M) = 0 := by
      rw [grassmannPairSum_def, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [map_mul, semiFreeBodyProj_oddGen, zero_mul]
    simp only [Fin.val_zero, Nat.sub_zero, pow_zero, mul_one, Ring.choose_zero_right, one_smul,
      map_pow, hσ] at hbody
    have h1 := congrArg
      (fun p : MvPolynomial Unit R ↦ p.coeff (Finsupp.single () (2 * M + 1))) hbody
    rw [MvPolynomial.coeff_X_pow] at h1
    simp at h1
  · intro k _ hk0
    have hy : semiFreeBodyProj R Unit (Fin M ⊕ Fin M)
        (grassmannPairSum (R := R) (ι₀ := Unit) M) = 0 := by
      rw [grassmannPairSum_def, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [map_mul, semiFreeBodyProj_oddGen, zero_mul]
    have hkpos : 0 < k.1 := Nat.pos_of_ne_zero (fun h ↦ hk0 (Fin.ext h))
    simp only [map_smul, map_mul, map_pow, hy, zero_pow hkpos.ne', mul_zero, smul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ 0))

private lemma ospOddDeriv_symmetricPotential_eq {M n : ℕ} (_hn : n ≤ M) (c : Fin (n + 1) → R)
    {D : SAlg R M →ₗ[R] SAlg R M}
    (hD : IsSuperderivation (semiFreeGrading R Unit (Fin M ⊕ Fin M)) 1 D)
    {g : SAlg R M} (hgσ : D (ospSigma R M) = g)
    (hgy : D (grassmannPairSum (R := R) (ι₀ := Unit) M) = -(ospSigma R M * g)) :
    D (ospSymmetricPotential R M n c) =
      (∑ k : Fin n,
          ((2 * (n - k.1) + 1 : ℕ) • c k.castSucc - (k.1 + 1 : ℕ) • c k.succ) •
            (ospSigma R M ^ (2 * (n - k.1)) *
              (grassmannPairSum (R := R) (ι₀ := Unit) M ^ k.1 * g))) +
        c (Fin.last n) • (grassmannPairSum (R := R) (ι₀ := Unit) M ^ n * g) := by
  rw [ospSymmetricPotential_def, map_sum]
  have hterm : ∀ k : Fin (n + 1),
      D (c k • (ospSigma R M ^ (2 * (n - k.1) + 1) *
          grassmannPairSum (R := R) (ι₀ := Unit) M ^ k.1)) =
        ((2 * (n - k.1) + 1 : ℕ) • c k) •
            (ospSigma R M ^ (2 * (n - k.1)) *
              (grassmannPairSum (R := R) (ι₀ := Unit) M ^ k.1 * g)) -
          (k.1 : ℕ) • c k •
            (ospSigma R M ^ (2 * (n - k.1) + 2) *
              (grassmannPairSum (R := R) (ι₀ := Unit) M ^ (k.1 - 1) * g)) := by
    intro k
    have hsp : ospSigma R M ^ (2 * (n - k.1) + 1) ∈
        semiFreeGrading R Unit (Fin M ⊕ Fin M) 0 :=
      mem_zero_pow (ospSigma_mem_zero R M) _
    have hy : grassmannPairSum (R := R) (ι₀ := Unit) M ^ k.1 ∈
        semiFreeGrading R Unit (Fin M ⊕ Fin M) 0 :=
      mem_zero_pow (grassmannPairSum_mem_zero M) _
    rw [map_smul, hD.leibniz hsp, koszulSign_zero_right, one_smul,
      superderivation_even_pow hD (ospSigma_mem_zero R M) _, Nat.add_one_sub_one, hgσ,
      superderivation_even_pow hD (grassmannPairSum_mem_zero M) k.1, hgy]
    have hcomm_y : Commute g (grassmannPairSum (R := R) (ι₀ := Unit) M ^ k.1) :=
      (commute_of_mem_zero hy g).symm
    have hp1 : ospSigma R M ^ (2 * (n - k.1)) * g *
          grassmannPairSum (R := R) (ι₀ := Unit) M ^ k.1 =
        ospSigma R M ^ (2 * (n - k.1)) * (grassmannPairSum (R := R) (ι₀ := Unit) M ^ k.1 * g) := by
      rw [mul_assoc, hcomm_y.eq]
    have hp2 : ospSigma R M ^ (2 * (n - k.1) + 1) * ((k.1 : ℕ) •
          (grassmannPairSum (R := R) (ι₀ := Unit) M ^ (k.1 - 1) * -(ospSigma R M * g))) =
        -((k.1 : ℕ) • (ospSigma R M ^ (2 * (n - k.1) + 2) *
          (grassmannPairSum (R := R) (ι₀ := Unit) M ^ (k.1 - 1) * g))) := by
      rw [mul_smul_comm, mul_neg, mul_neg, smul_neg]
      congr 2
      have hc1 : Commute (ospSigma R M) (grassmannPairSum (R := R) (ι₀ := Unit) M ^ (k.1 - 1)) :=
        commute_of_mem_zero (ospSigma_mem_zero R M) _
      calc ospSigma R M ^ (2 * (n - k.1) + 1) *
              (grassmannPairSum (R := R) (ι₀ := Unit) M ^ (k.1 - 1) * (ospSigma R M * g))
          = ospSigma R M ^ (2 * (n - k.1) + 1) *
              (ospSigma R M * (grassmannPairSum (R := R) (ι₀ := Unit) M ^ (k.1 - 1) * g)) := by
            rw [← mul_assoc (grassmannPairSum (R := R) (ι₀ := Unit) M ^ (k.1 - 1)), ← hc1.eq,
              mul_assoc]
        _ = ospSigma R M ^ (2 * (n - k.1) + 2) *
              (grassmannPairSum (R := R) (ι₀ := Unit) M ^ (k.1 - 1) * g) := by
            rw [← mul_assoc, ← pow_succ]
    rw [smul_mul_assoc, hp1, hp2, smul_add, smul_neg, ← sub_eq_add_neg,
      smul_comm (c k) (2 * (n - k.1) + 1), ← smul_assoc (2 * (n - k.1) + 1) (c k),
      smul_comm (c k) k.1]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc (n := n) (f := fun k : Fin (n + 1) ↦
      ((2 * (n - k.1) + 1 : ℕ) • c k) • (ospSigma R M ^ (2 * (n - k.1)) *
        (grassmannPairSum (R := R) (ι₀ := Unit) M ^ k.1 * g))),
    Fin.sum_univ_succ (n := n) (f := fun k : Fin (n + 1) ↦ (k.1 : ℕ) • c k •
      (ospSigma R M ^ (2 * (n - k.1) + 2) *
        (grassmannPairSum (R := R) (ι₀ := Unit) M ^ (k.1 - 1) * g)))]
  simp only [Fin.val_last, Nat.sub_self, mul_zero, zero_add, pow_zero, one_mul, Fin.val_castSucc,
    Fin.val_zero, zero_smul, Fin.val_succ, Nat.add_one_sub_one]
  have hshift : ∀ k : Fin n, 2 * (n - (k.1 + 1)) + 2 = 2 * (n - k.1) := fun k ↦ by
    have hk : k.1 < n := k.2; omega
  rw [show (∑ x : Fin n, (x.1 + 1) • c x.succ • (ospSigma R M ^ (2 * (n - (x.1 + 1)) + 2) *
        (grassmannPairSum (R := R) (ι₀ := Unit) M ^ x.1 * g))) =
      ∑ x : Fin n, ((x.1 + 1 : ℕ) • c x.succ) • (ospSigma R M ^ (2 * (n - x.1)) *
        (grassmannPairSum (R := R) (ι₀ := Unit) M ^ x.1 * g)) from
    Finset.sum_congr rfl fun k _ ↦ by rw [hshift k, smul_assoc]]
  rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ by rw [sub_smul]
  · simp

private lemma ospOddQ_symmetricPotential_eq {M n : ℕ} (hn : n ≤ M) (c : Fin (n + 1) → R)
    (i : Fin M) :
    ospOddQ (R := R) i (ospSymmetricPotential R M n c) =
      (∑ k : Fin n,
          ((2 * (n - k.1) + 1 : ℕ) • c k.castSucc - (k.1 + 1 : ℕ) • c k.succ) •
            (ospSigma R M ^ (2 * (n - k.1)) *
              (grassmannPairSum (R := R) (ι₀ := Unit) M ^ k.1 * ospTheta i))) +
        c (Fin.last n) • (grassmannPairSum (R := R) (ι₀ := Unit) M ^ n * ospTheta i) :=
  ospOddDeriv_symmetricPotential_eq hn c (isSuperderivation_ospOddQ i) (ospOddQ_sigma i)
    (ospOddQ_grassmannPairSum i)

private lemma rat_choose_half_odd_recurrence (M k : ℕ) :
    ((k + 1 : ℕ) : ℚ) * (Ring.choose (((2 * M + 1 : ℕ) : ℚ) / 2) (k + 1) * (2 : ℚ) ^ (k + 1)) =
      ((2 * (M - k) + 1 : ℕ) : ℚ) *
        (Ring.choose (((2 * M + 1 : ℕ) : ℚ) / 2) k * (2 : ℚ) ^ k) ∨ ¬ k < M := by
  by_cases hk : k < M
  · left
    have h1 : ((k + 1 : ℕ) : ℚ) * Ring.choose (((2 * M + 1 : ℕ) : ℚ) / 2) (k + 1) =
        Ring.choose (((2 * M + 1 : ℕ) : ℚ) / 2) k * ((((2 * M + 1 : ℕ) : ℚ) / 2) - k) := by
      have hk_nz : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      apply mul_left_cancel₀ hk_nz
      have hp := congrArg (fun p : Polynomial ℤ ↦ p.smeval (((2 * M + 1 : ℕ) : ℚ) / 2))
        (descPochhammer_succ_right ℤ k)
      rw [Ring.descPochhammer_eq_factorial_smul_choose, Polynomial.smeval_mul,
        Ring.descPochhammer_eq_factorial_smul_choose, Polynomial.smeval_sub, Polynomial.smeval_X,
        Polynomial.smeval_natCast, Nat.factorial_succ] at hp
      simp only [nsmul_eq_mul, Nat.cast_mul, pow_one, pow_zero, mul_one] at hp
      calc (k.factorial : ℚ) * (((k + 1 : ℕ) : ℚ) *
              Ring.choose (((2 * M + 1 : ℕ) : ℚ) / 2) (k + 1))
          = ((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) *
              Ring.choose (((2 * M + 1 : ℕ) : ℚ) / 2) (k + 1) := by ring
        _ = (k.factorial : ℚ) * Ring.choose (((2 * M + 1 : ℕ) : ℚ) / 2) k *
              ((((2 * M + 1 : ℕ) : ℚ) / 2) - k) := hp
        _ = (k.factorial : ℚ) *
              (Ring.choose (((2 * M + 1 : ℕ) : ℚ) / 2) k *
                ((((2 * M + 1 : ℕ) : ℚ) / 2) - k)) := by ring
    have h2 : (((2 * M + 1 : ℕ) : ℚ) / 2 - (k : ℚ)) * 2 = ((2 * (M - k) + 1 : ℕ) : ℚ) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_sub hk.le]
      ring
    calc ((k + 1 : ℕ) : ℚ) * (Ring.choose (((2 * M + 1 : ℕ) : ℚ) / 2) (k + 1) * 2 ^ (k + 1))
        = ((k + 1 : ℕ) * Ring.choose (((2 * M + 1 : ℕ) : ℚ) / 2) (k + 1)) * (2 * 2 ^ k) := by
          push_cast; ring
      _ = (Ring.choose (((2 * M + 1 : ℕ) : ℚ) / 2) k * ((((2 * M + 1 : ℕ) : ℚ) / 2) - k)) *
            (2 * 2 ^ k) := by rw [h1]
      _ = ((((2 * M + 1 : ℕ) : ℚ) / 2 - k) * 2) *
            (Ring.choose (((2 * M + 1 : ℕ) : ℚ) / 2) k * 2 ^ k) := by ring
      _ = ((2 * (M - k) + 1 : ℕ) : ℚ) *
            (Ring.choose (((2 * M + 1 : ℕ) : ℚ) / 2) k * 2 ^ k) := by rw [h2]
  · exact Or.inr hk

/-- Every `ospOddQ i` annihilates `ospPowerPotential R M`. -/
theorem ospOddQ_ospPowerPotential [Algebra ℚ R] (M : ℕ) (i : Fin M) :
    ospOddQ (R := R) i (ospPowerPotential R M) = 0 := by
  rw [ospPowerPotential_def, ospOddQ_symmetricPotential_eq (le_refl M),
    grassmannPairSum_pow_mul_theta_eq_zero, smul_zero, add_zero]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hrec := (rat_choose_half_odd_recurrence M k.1).resolve_right (not_not.mpr k.2)
  have hdiff : ((2 * (M - k.1) + 1 : ℕ) •
        ((Ring.choose (((2 * M + 1 : ℕ) : ℚ) / 2) k.1 * (2 : ℚ) ^ k.1) • (1 : R)) -
      (k.1 + 1 : ℕ) •
        ((Ring.choose (((2 * M + 1 : ℕ) : ℚ) / 2) k.succ.1 * (2 : ℚ) ^ k.succ.1) • (1 : R))) =
      0 := by
    simp only [Fin.val_succ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    rw [← sub_smul, ← hrec, sub_self, zero_smul]
  simp only [Fin.val_castSucc, hdiff, zero_smul]

/-- Every `ospOddQBar i` annihilates `ospPowerPotential R M`. -/
theorem ospOddQBar_ospPowerPotential [Algebra ℚ R] (M : ℕ) (i : Fin M) :
    ospOddQBar (R := R) i (ospPowerPotential R M) = 0 := by
  rw [ospPowerPotential_def,
    ospOddDeriv_symmetricPotential_eq (le_refl M) _ (isSuperderivation_ospOddQBar i)
      (ospOddQBar_sigma i) (ospOddQBar_grassmannPairSum i),
    grassmannPairSum_pow_mul_thetaBar_eq_zero, smul_zero, add_zero]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hrec := (rat_choose_half_odd_recurrence M k.1).resolve_right (not_not.mpr k.2)
  have hdiff : ((2 * (M - k.1) + 1 : ℕ) •
        ((Ring.choose (((2 * M + 1 : ℕ) : ℚ) / 2) k.1 * (2 : ℚ) ^ k.1) • (1 : R)) -
      (k.1 + 1 : ℕ) •
        ((Ring.choose (((2 * M + 1 : ℕ) : ℚ) / 2) k.succ.1 * (2 : ℚ) ^ k.succ.1) • (1 : R))) =
      0 := by
    simp only [Fin.val_succ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    rw [← sub_smul, ← hrec, sub_self, zero_smul]
  simp only [Fin.val_castSucc, hdiff, zero_smul]

private lemma supercommutator_one_one_apply {A : Type*} [Ring A] [Module R A]
    {D₁ D₂ : A →ₗ[R] A} (x : A) (h1 : D₁ x = 0) (h2 : D₂ x = 0) :
    supercommutator 1 1 D₁ D₂ x = 0 := by
  rw [supercommutator_one_one, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    h1, h2, map_zero, map_zero, add_zero]

/-- An element `x : SemiFreeAlgebra R Unit (Fin M ⊕ Fin M)` is annihilated by all
`D ∈ ospSubmodule R M` if and only if it is annihilated by all odd supercharges `ospOddQ i` and
`ospOddQBar i`. -/
theorem apply_ospSubmodule_eq_zero_iff (M : ℕ) (x : SemiFreeAlgebra R Unit (Fin M ⊕ Fin M)) :
    (∀ D ∈ ospSubmodule R M, D x = 0) ↔
      (∀ i : Fin M, ospOddQ (R := R) i x = 0) ∧
        (∀ i : Fin M, ospOddQBar (R := R) i x = 0) := by
  refine ⟨fun h ↦ ⟨fun i ↦ h (ospOddQ (R := R) i) (by
      rw [ospSubmodule_def]; apply Submodule.mem_sup_right; rw [ospOddSubmodule_def]
      exact Submodule.subset_span ⟨i, Or.inl rfl⟩),
    fun i ↦ h (ospOddQBar (R := R) i) (by
      rw [ospSubmodule_def]; apply Submodule.mem_sup_right; rw [ospOddSubmodule_def]
      exact Submodule.subset_span ⟨i, Or.inr rfl⟩)⟩,
    fun ⟨hq, hqb⟩ D hD ↦ ?_⟩
  have hodd : ∀ {D₁ : SAlg R M →ₗ[R] SAlg R M}, D₁ ∈ ospOddSubmodule R M → D₁ x = 0 := by
    intro D₁ h1
    rw [ospOddSubmodule_def] at h1
    refine Submodule.span_induction ?_ rfl (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
      (fun r _ _ ha ↦ by simp [ha]) h1
    rintro _ ⟨i, rfl | rfl⟩
    · exact hq i
    · exact hqb i
  have heven : ∀ {D₀ : SAlg R M →ₗ[R] SAlg R M}, D₀ ∈ ospEvenSubmodule R M → D₀ x = 0 := by
    intro D₀ h0
    rw [ospEvenSubmodule_def] at h0
    refine Submodule.span_induction ?_ rfl (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
      (fun r _ _ ha ↦ by simp [ha]) h0
    rintro _ ⟨k, l, rfl | rfl | rfl⟩
    · rw [← supercommutator_ospOddQ_ospOddQBar]
      exact supercommutator_one_one_apply x (hq k) (hqb l)
    · rw [← supercommutator_ospOddQ_ospOddQ]
      exact supercommutator_one_one_apply x (hq k) (hq l)
    · rw [← supercommutator_ospOddQBar_ospOddQBar]
      exact supercommutator_one_one_apply x (hqb k) (hqb l)
  rw [ospSubmodule_def, Submodule.mem_sup] at hD
  obtain ⟨e, he, o, ho, rfl⟩ := hD
  rw [LinearMap.add_apply, heven he, hodd ho, add_zero]

/-- Every element `D ∈ ospSubmodule R M` annihilates `ospPowerPotential R M`. -/
theorem apply_ospPowerPotential_eq_zero [Algebra ℚ R] (M : ℕ)
    {D : SemiFreeAlgebra R Unit (Fin M ⊕ Fin M) →ₗ[R]
      SemiFreeAlgebra R Unit (Fin M ⊕ Fin M)}
    (hD : D ∈ ospSubmodule R M) : D (ospPowerPotential R M) = 0 :=
  (apply_ospSubmodule_eq_zero_iff M (ospPowerPotential R M)).mpr
    ⟨ospOddQ_ospPowerPotential M, ospOddQBar_ospPowerPotential M⟩ D hD

private lemma nat_factorial_cancel_of_algebra_rat [Algebra ℚ R] (M : ℕ) {d : R}
    (h : (M.factorial : R) * d = 0) : d = 0 := by
  have h1 : (((M.factorial : ℚ)⁻¹ : ℚ) • ((M.factorial : R) * d)) = 0 := by rw [h, smul_zero]
  have hfac : (M.factorial : R) = ((M.factorial : ℕ) : ℚ) • (1 : R) := by
    rw [← Algebra.algebraMap_eq_smul_one, map_natCast]
  rw [hfac, smul_mul_assoc, one_mul, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)), one_smul] at h1
  exact h1

private lemma coeffSigmaSlice_zero_one_tmul {M : ℕ} (m : ℕ)
    (w : ExteriorAlgebra R ((Fin M ⊕ Fin M) →₀ R)) :
    coeffSigmaSlice (R := R) (ι₁ := Fin M ⊕ Fin M) m ((1 : MvPolynomial Unit R) ⊗ₜ[R] w) =
      if 0 = m then w else 0 := by
  simpa using coeffSigmaSlice_sigma_pow_mul (R := R) (M := M) m 0 w

/-- If `n ≤ M` and `R` is a `ℚ`-algebra, then `ospOddQ i (ospSymmetricPotential R M n c) = 0`
for all `i` implies the recurrence `(k + 1) • c (k + 1) = (2 * (n - k) + 1) • c k` for all
`k : Fin n`, and forces `c (Fin.last n) = 0` whenever `n < M`. -/
theorem ospSymmetricPotential_coeff_recurrence [Algebra ℚ R] {M n : ℕ} (hn : n ≤ M)
    {c : Fin (n + 1) → R}
    (hinv : ∀ i : Fin M, ospOddQ (R := R) i (ospSymmetricPotential R M n c) = 0) :
    (∀ k : Fin n, (k.1 + 1 : ℕ) • c k.succ = (2 * (n - k.1) + 1 : ℕ) • c k.castSucc) ∧
      (n < M → c (Fin.last n) = 0) := by
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · obtain rfl : n = 0 := Nat.le_zero.mp hn
    exact ⟨fun k ↦ Fin.elim0 k, fun h ↦ False.elim (Nat.not_lt_zero 0 h)⟩
  let i₀ : Fin M := ⟨0, hMpos⟩
  have hid := ospOddQ_symmetricPotential_eq hn c i₀
  rw [hinv i₀] at hid
  have hrec : ∀ k : Fin n,
      (k.1 + 1 : ℕ) • c k.succ = (2 * (n - k.1) + 1 : ℕ) • c k.castSucc := by
    intro k
    have hslice := congrArg
      (coeffSigmaSlice (R := R) (ι₁ := Fin M ⊕ Fin M) (2 * (n - k.1))) hid.symm
    rw [map_zero, map_add, map_sum, grassmannPairSum_pow_mul_theta_eq_one_tmul] at hslice
    have hlast : coeffSigmaSlice (R := R) (ι₁ := Fin M ⊕ Fin M) (2 * (n - k.1))
        (c (Fin.last n) • (1 : MvPolynomial Unit R) ⊗ₜ[R]
          (pairSumExt (R := R) M ^ n *
            ExteriorAlgebra.ι R (Finsupp.single (Sum.inl i₀) (1 : R)))) = 0 := by
      rw [map_smul, coeffSigmaSlice_zero_one_tmul, ite_eq_right_iff.mpr (by omega), smul_zero]
    have hsum_single : (∑ j : Fin n, coeffSigmaSlice (R := R) (ι₁ := Fin M ⊕ Fin M) (2 * (n - k.1))
        (((2 * (n - j.1) + 1 : ℕ) • c j.castSucc - (j.1 + 1 : ℕ) • c j.succ) •
          (ospSigma R M ^ (2 * (n - j.1)) *
            (grassmannPairSum (R := R) (ι₀ := Unit) M ^ j.1 * ospTheta i₀)))) =
        ((2 * (n - k.1) + 1 : ℕ) • c k.castSucc - (k.1 + 1 : ℕ) • c k.succ) •
          (pairSumExt (R := R) M ^ k.1 *
            ExteriorAlgebra.ι R (Finsupp.single (Sum.inl i₀) (1 : R))) := by
      rw [Finset.sum_eq_single k]
      · rw [map_smul, grassmannPairSum_pow_mul_theta_eq_one_tmul, coeffSigmaSlice_sigma_pow_mul,
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
      · intro j _ hjk
        rw [map_smul, grassmannPairSum_pow_mul_theta_eq_one_tmul, coeffSigmaSlice_sigma_pow_mul,
          ite_eq_right_iff.mpr (fun heq ↦ False.elim (by apply hjk; ext; omega)), smul_zero]
      · intro hk; exact False.elim (hk (Finset.mem_univ k))
    rw [hlast, add_zero, hsum_single] at hslice
    have hklt : k.1 < M := lt_of_lt_of_le k.2 hn
    have hdiff :=
      nat_factorial_cancel_of_algebra_rat M (pairSumExt_pow_mul_theta_eval hklt _ hslice)
    exact (sub_eq_zero.mp hdiff).symm
  refine ⟨hrec, fun hnM ↦ ?_⟩
  have hslice := congrArg (coeffSigmaSlice (R := R) (ι₁ := Fin M ⊕ Fin M) 0) hid.symm
  rw [map_zero, map_add, map_sum] at hslice
  have hsum0 : (∑ j : Fin n, coeffSigmaSlice (R := R) (ι₁ := Fin M ⊕ Fin M) 0
      (((2 * (n - j.1) + 1 : ℕ) • c j.castSucc - (j.1 + 1 : ℕ) • c j.succ) •
        (ospSigma R M ^ (2 * (n - j.1)) *
          (grassmannPairSum (R := R) (ι₀ := Unit) M ^ j.1 * ospTheta i₀)))) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, grassmannPairSum_pow_mul_theta_eq_one_tmul, coeffSigmaSlice_sigma_pow_mul,
      ite_eq_right_iff.mpr (by have := j.2; omega), smul_zero]
  rw [hsum0, zero_add, map_smul, grassmannPairSum_pow_mul_theta_eq_one_tmul,
    coeffSigmaSlice_zero_one_tmul, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))] at hslice
  exact nat_factorial_cancel_of_algebra_rat M (pairSumExt_pow_mul_theta_eval hnM _ hslice)

/-- **Vanishing of subcritical $\mathfrak{osp}(1|2M)$-invariant potentials**: if `n < M` and `R` is
a `ℚ`-algebra, any degree-`(2n+1)` `Sp(2M)`-invariant potential `ospSymmetricPotential R M n c`
annihilated by all `ospOddQ i` vanishes identically (`c = 0`). -/
theorem ospSymmetricPotential_subcritical_eq_zero [Algebra ℚ R] {M n : ℕ} (hn : n < M)
    {c : Fin (n + 1) → R}
    (hinv : ∀ i : Fin M, ospOddQ (R := R) i (ospSymmetricPotential R M n c) = 0) :
    c = 0 ∧ ospSymmetricPotential R M n c = 0 := by
  obtain ⟨hrec, hlast⟩ := ospSymmetricPotential_coeff_recurrence hn.le hinv
  have hcn : c (Fin.last n) = 0 := hlast hn
  have hdown : ∀ m : ℕ, m ≤ n → c ⟨n - m, by omega⟩ = 0 := by
    intro m hm
    induction m with
    | zero => simpa [Fin.last] using hcn
    | succ m ih =>
      have hk : n - (m + 1) < n := by omega
      have hrecm := hrec ⟨n - (m + 1), hk⟩
      have hsucc : (⟨n - (m + 1), hk⟩ : Fin n).succ = ⟨n - m, by omega⟩ := by
        ext; simp; omega
      rw [hsucc, ih (by omega), smul_zero] at hrecm
      have hnz : ((2 * (n - (n - (m + 1))) + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have h1 : (((2 * (n - (n - (m + 1))) + 1 : ℕ) : ℚ)⁻¹ •
          ((2 * (n - (n - (m + 1))) + 1 : ℕ) • c (Fin.castSucc ⟨n - (m + 1), hk⟩))) = 0 := by
        rw [← hrecm, smul_zero]
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hnz, one_smul] at h1
      exact h1
  have hc0 : c = 0 := by
    ext ⟨k, hk⟩
    have h := hdown (n - k) (by omega)
    simpa [show n - (n - k) = k by omega] using h
  refine ⟨hc0, ?_⟩
  rw [hc0, ospSymmetricPotential_def]
  exact Finset.sum_eq_zero fun k _ ↦ by simp

/-- **Uniqueness of $\mathfrak{osp}(1|2M)$-invariant degree-$(2M+1)$ potentials**: a degree-$(2M+1)$
`Sp(2M)`-invariant potential `ospSymmetricPotential R M M c` over a `ℚ`-algebra `R` is annihilated
by every element of `ospSubmodule R M` if and only if its coefficients match `ospPowerPotential R M`
up to scaling by `c 0`. -/
theorem ospSymmetricPotential_mem_ospInvariant_iff [Algebra ℚ R] (M : ℕ) (c : Fin (M + 1) → R) :
    (∀ D ∈ ospSubmodule R M, D (ospSymmetricPotential R M M c) = 0) ↔
      ∀ k : Fin (M + 1),
        c k = (Ring.choose (((2 * M + 1 : ℕ) : ℚ) / 2) k.1 * (2 : ℚ) ^ k.1) • c 0 := by
  constructor
  · intro hD
    have hrec := (ospSymmetricPotential_coeff_recurrence (le_refl M) fun i ↦
      hD (ospOddQ (R := R) i) (by
        rw [ospSubmodule_def]; apply Submodule.mem_sup_right; rw [ospOddSubmodule_def]
        exact Submodule.subset_span ⟨i, Or.inl rfl⟩)).1
    have hind : ∀ m : ℕ, ∀ hm : m < M + 1,
        c ⟨m, hm⟩ = (Ring.choose (((2 * M + 1 : ℕ) : ℚ) / 2) m * (2 : ℚ) ^ m) • c 0 := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hrm := hrec ⟨m, by omega⟩
        have ih_m := ih (by omega)
        have hchoose := (rat_choose_half_odd_recurrence M m).resolve_right (by omega)
        have hnz : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hsolve : (((m + 1 : ℕ) : ℚ)⁻¹ •
              ((m + 1 : ℕ) • c (Fin.succ ⟨m, by omega⟩))) =
            (((m + 1 : ℕ) : ℚ)⁻¹ •
              ((2 * (M - m) + 1 : ℕ) • c (Fin.castSucc ⟨m, by omega⟩))) := by
          simpa using congrArg (((m + 1 : ℕ) : ℚ)⁻¹ • ·) hrm
        have hq : ((m + 1 : ℕ) : ℚ)⁻¹ * (((2 * (M - m) + 1 : ℕ) : ℚ) *
              (Ring.choose (((2 * M + 1 : ℕ) : ℚ) / 2) m * (2 : ℚ) ^ m)) =
            Ring.choose (((2 * M + 1 : ℕ) : ℚ) / 2) (m + 1) * (2 : ℚ) ^ (m + 1) := by
          rw [← hchoose, ← mul_assoc, inv_mul_cancel₀ hnz, one_mul]
        rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hnz, one_smul,
          ← Nat.cast_smul_eq_nsmul ℚ, show (Fin.castSucc ⟨m, by omega⟩ : Fin (M + 1)) =
            ⟨m, by omega⟩ from rfl, ih_m, smul_smul, smul_smul, mul_assoc, hq] at hsolve
        simpa [Fin.succ] using hsolve
    exact fun k ↦ hind k.1 k.2
  · intro hcoeff D hD
    have heq : ospSymmetricPotential R M M c = c 0 • ospPowerPotential R M := by
      rw [ospSymmetricPotential_def, ospPowerPotential_def, ospSymmetricPotential_def,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hcoeff k, smul_smul, Algebra.mul_smul_comm, mul_one]
    rw [heq, map_smul, apply_ospPowerPotential_eq_zero M hD, smul_zero]

/-- If `ospSymmetricPotential R M M c` is $\mathfrak{osp}(1|2M)$-invariant over a `ℚ`-algebra `R`,
then `ospSymmetricPotential R M M c = c 0 • ospPowerPotential R M`. -/
theorem ospSymmetricPotential_eq_smul_ospPowerPotential [Algebra ℚ R] {M : ℕ}
    {c : Fin (M + 1) → R} (hD : ∀ D ∈ ospSubmodule R M, D (ospSymmetricPotential R M M c) = 0) :
    ospSymmetricPotential R M M c = c 0 • ospPowerPotential R M := by
  have hcoeff := (ospSymmetricPotential_mem_ospInvariant_iff M c).mp hD
  rw [ospSymmetricPotential_def, ospPowerPotential_def, ospSymmetricPotential_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hcoeff k, smul_smul, Algebra.mul_smul_comm, mul_one]

end OspInvariantPotentials

/-! ### Non-degenerate domain witnesses under standard Lean axioms -/

section OspWitnesses

/-- Concrete non-degenerate $\mathfrak{osp}(1|2)$ witness over `ℚ`: `ospPowerPotential ℚ 1` is
nonzero, squares to `ospQuadInvariant ℚ 1 ^ 3`, expands to `σ ^ 3 + 3 • (σ * θ₀ θ̄₀)`, and is
annihilated by every `D ∈ ospSubmodule ℚ 1`, while `ospOddQ 0 (ospSigma ℚ 1) ≠ 0`. -/
theorem exists_osp_one_two_witness :
    ospPowerPotential ℚ 1 ≠ 0 ∧
      ospPowerPotential ℚ 1 ^ 2 = ospQuadInvariant ℚ 1 ^ 3 ∧
      ospPowerPotential ℚ 1 = ospSigma ℚ 1 ^ 3 + 3 • (ospSigma ℚ 1 * grassmannPairSum 1) ∧
      (∀ D ∈ ospSubmodule ℚ 1, D (ospPowerPotential ℚ 1) = 0) ∧
      ospOddQ (R := ℚ) 0 (ospSigma ℚ 1) ≠ 0 := by
  refine ⟨ospPowerPotential_ne_zero 1, ospPowerPotential_sq 1, ?_,
    fun D hD ↦ apply_ospPowerPotential_eq_zero 1 hD, fun h0 ↦ ?_⟩
  · rw [ospPowerPotential_def, ospSymmetricPotential_def, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.sub_self, mul_zero, zero_add,
      pow_zero, pow_one, mul_one, Ring.choose_zero_right, Ring.choose_one_right, one_smul]
    have h3 : ((((2 * 1 + 1 : ℕ) : ℚ) / 2) * (2 : ℚ)) • (1 : ℚ) = ((3 : ℕ) : ℚ) := by
      norm_num
    rw [h3, Nat.cast_smul_eq_nsmul]
  · have hb := congrArg (coeffSigmaSlice (R := ℚ) (ι₁ := Fin 1 ⊕ Fin 1) 0) h0
    rw [ospOddQ_sigma, map_zero, ospTheta_def, oddGen_def, coeffSigmaSlice_tmul,
      show ((1 : MvPolynomial Unit ℚ).coeff (Finsupp.single () 0)) = 1 by simp,
      one_smul] at hb
    have h1 := congrArg (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℚ _))
      (Finsupp.lapply (Sum.inl (0 : Fin 1)))) hb
    rw [CliffordAlgebra.contractLeft_ι (0 : QuadraticForm ℚ _), Finsupp.lapply_apply,
      Finsupp.single_eq_same, map_one, map_zero] at h1
    exact one_ne_zero h1

/-- Concrete non-degenerate $\mathfrak{osp}(1|4)$ witness over `ℚ`: `ospPowerPotential ℚ 2` is
nonzero, squares to `ospQuadInvariant ℚ 2 ^ 5`, and is $\mathfrak{osp}(1|4)$-invariant, whereas
every invariant cubic `ospSymmetricPotential ℚ 2 1 c` vanishes (`c = 0`), witnessed negatively by
the nonzero `Sp(4)`-invariant cubic `(1, 3)`. -/
theorem exists_osp_one_four_witness :
    ospPowerPotential ℚ 2 ≠ 0 ∧
      ospPowerPotential ℚ 2 ^ 2 = ospQuadInvariant ℚ 2 ^ 5 ∧
      (∀ D ∈ ospSubmodule ℚ 2, D (ospPowerPotential ℚ 2) = 0) ∧
      (∀ c : Fin 2 → ℚ, (∀ D ∈ ospSubmodule ℚ 2, D (ospSymmetricPotential ℚ 2 1 c) = 0) →
        c = 0) ∧
      ospSymmetricPotential ℚ 2 1 ![1, 3] ≠ 0 ∧
      ospOddQ (R := ℚ) 0 (ospSymmetricPotential ℚ 2 1 ![1, 3]) ≠ 0 := by
  refine ⟨ospPowerPotential_ne_zero 2, ospPowerPotential_sq 2,
    fun D hD ↦ apply_ospPowerPotential_eq_zero 2 hD,
    fun c hD ↦ (ospSymmetricPotential_subcritical_eq_zero (by decide : 1 < 2) fun i ↦
      hD (ospOddQ (R := ℚ) i) (by
        rw [ospSubmodule_def]; apply Submodule.mem_sup_right; rw [ospOddSubmodule_def]
        exact Submodule.subset_span ⟨i, Or.inl rfl⟩)).1, ?_, ?_⟩
  · intro h0
    have hbody := congrArg (semiFreeBodyProj ℚ Unit (Fin 2 ⊕ Fin 2)) h0
    rw [ospSymmetricPotential_def, Fin.sum_univ_two, map_add, map_smul, map_smul, map_zero]
      at hbody
    have hy : semiFreeBodyProj ℚ Unit (Fin 2 ⊕ Fin 2)
        (grassmannPairSum (R := ℚ) (ι₀ := Unit) 2) = 0 := by
      rw [grassmannPairSum_def, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [map_mul, semiFreeBodyProj_oddGen, zero_mul]
    simp [map_mul, map_pow, ospSigma_def, semiFreeBodyProj_evenGen, hy] at hbody
  · intro h0
    have hid := ospOddQ_symmetricPotential_eq (R := ℚ) (M := 2) (n := 1) (by decide) ![1, 3] 0
    rw [h0] at hid
    have hslice := congrArg (coeffSigmaSlice (R := ℚ) (ι₁ := Fin 2 ⊕ Fin 2) 0) hid.symm
    rw [map_zero, map_add, map_sum] at hslice
    have hsum0 : (∑ j : Fin 1, coeffSigmaSlice (R := ℚ) (ι₁ := Fin 2 ⊕ Fin 2) 0
        (((2 * (1 - j.1) + 1 : ℕ) • (![1, 3] : Fin 2 → ℚ) j.castSucc -
          (j.1 + 1 : ℕ) • (![1, 3] : Fin 2 → ℚ) j.succ) •
          (ospSigma ℚ 2 ^ (2 * (1 - j.1)) *
            (grassmannPairSum (R := ℚ) (ι₀ := Unit) 2 ^ j.1 * ospTheta 0)))) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [map_smul, grassmannPairSum_pow_mul_theta_eq_one_tmul, coeffSigmaSlice_sigma_pow_mul,
        ite_eq_right_iff.mpr (by have := j.2; omega), smul_zero]
    rw [hsum0, zero_add, map_smul, grassmannPairSum_pow_mul_theta_eq_one_tmul,
      coeffSigmaSlice_zero_one_tmul, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))] at hslice
    have hfac :=
      pairSumExt_pow_mul_theta_eval (by decide : 1 < 2) ((![1, 3] : Fin 2 → ℚ) (Fin.last 1)) hslice
    norm_num at hfac

end OspWitnesses

end LieSuperalgebra
