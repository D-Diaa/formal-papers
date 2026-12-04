module

public import PaperLib.Analysis.CoronaCauchyBeltrami.DyadicSplitting
public import PaperLib.Analysis.CoronaCauchyBeltrami.HoffmanDisc

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Order.Zorn
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle

/-!
# Hoffman Splitting Lemma and Compactness of the Trivial Gleason Locus

This module proves Hoffman's interpolating Blaschke zero characterization of non-trivial Gleason
parts and deduces the compactness of the trivial Gleason locus $X_{\mathrm{triv}}$:

1. **Non-vanishing factors do not vanish on non-trivial parts**
   (`nonvanishing_ne_zero_of_inSameGleasonPart`): via holomorphic $k$-th roots
   (`TauCeti.exists_differentiableOn_pow_eq`) and the Gleason contraction
   (`Complex.exists_lt_one_of_inSameGleasonPart`).
2. **Irreducible vanishing sub-products and uniform spectral gap**
   (`exists_irreducible_vanishing_subset`, `exists_gap_of_irreducible_vanishing`): maximizing the
   cardinality of pairwise disjoint vanishing sub-products isolates an irreducible vanishing set
   $S \subseteq \mathbb{N}$ whose non-vanishing subsets are bounded below by $\delta_0 > 0$.
3. **Fiber-halving separation and dyadic discrepancy extraction**
   (`exists_separated_vanishing_subset`,
   `Complex.exists_interpolatingBlaschkeElement_apply_eq_zero`):
   combining maximal $r$-separated nets, fiber-halving with $\le 2$-to-$1$ pairing, and
   `Complex.exists_discrepancy_split_of_separated` produces a non-constant interpolating Blaschke
   product $b$ vanishing at $\varphi$ for every $\varphi \notin X_{\mathrm{triv}}$.
4. **Compactness of $X_{\mathrm{triv}}$** (`Complex.isCompact_trivialGleasonLocus_pure`):
   `Complex.notMem_trivialGleasonLocus_of_norm_lt_of_isInterpolatingBlaschkeElement` exhibits
   an open neighborhood of every $\varphi \notin X_{\mathrm{triv}}$ inside $X_{\mathrm{triv}}^c$,
   so $X_{\mathrm{triv}}$ is closed in the compact Gelfand character space.
-/

@[expose] public section

open Set Metric Filter WeakDual
open scoped ComplexConjugate Topology

namespace Complex

/-! ### 1. Non-vanishing factors and reduction to Blaschke sequences -/

section NonvanishingAndBlaschkeReduction

private lemma nonvanishing_ne_zero_of_inSameGleasonPart
    {φ ψ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))}
    (hpart : InSameGleasonPart φ ψ)
    {g : HInftyBanachAlg (ball (0 : ℂ) 1)} (hg_norm : ‖g‖ ≤ 1)
    (hgnz : ∀ w : ball (0 : ℂ) 1, g.1 w ≠ 0) (hψg : ψ g ≠ 0) :
    φ g ≠ 0 := by
  obtain ⟨ρ, hρ0, hρ1, hcontr⟩ := exists_lt_one_of_inSameGleasonPart hpart
  intro hφg
  have hψ_pos : 0 < ‖ψ g‖ := norm_pos_iff.mpr hψg
  have hψ_le1 : ‖ψ g‖ ≤ 1 := (norm_character_apply_le ψ g).trans hg_norm
  obtain ⟨k, hk_lt⟩ := exists_pow_lt_of_lt_one hψ_pos hρ1
  have hk_ne : k ≠ 0 := by
    intro hk0
    rw [hk0, pow_zero] at hk_lt
    linarith
  have hsc : IsSimplyConnected (ball (0 : ℂ) 1) := by
    have : ContractibleSpace (ball (0 : ℂ) 1) :=
      (convex_ball (0 : ℂ) 1).contractibleSpace (nonempty_ball.mpr zero_lt_one)
    exact SimplyConnectedSpace.ofContractible _
  have h0_notMem : (0 : ℂ) ∉ bcfZeroExtend g.1 '' ball (0 : ℂ) 1 := by
    rintro ⟨w, hw, h0⟩
    rw [bcfZeroExtend_of_mem g.1 hw] at h0
    exact hgnz ⟨w, hw⟩ h0
  obtain ⟨h, hh_hol, hh_pow⟩ := TauCeti.exists_differentiableOn_pow_eq hsc isOpen_ball
    (isBoundedHolomorphicOn_bcfZeroExtend g).1 h0_notMem hk_ne
  have hh_le1 : ∀ w ∈ ball (0 : ℂ) 1, ‖h w‖ ≤ 1 := by
    intro w hw
    by_contra hgt
    have h1 : 1 < ‖h w‖ := not_le.mp hgt
    have hpow_gt : 1 < ‖h w‖ ^ k := one_lt_pow₀ h1 hk_ne
    have hpow_eq : ‖h w‖ ^ k = ‖g.1 ⟨w, hw⟩‖ := by
      have hhk : h w ^ k = g.1 ⟨w, hw⟩ := by
        simpa [bcfZeroExtend_of_mem g.1 hw] using hh_pow hw
      rw [← norm_pow, hhk]
    have hle : ‖g.1 ⟨w, hw⟩‖ ≤ 1 :=
      (BoundedContinuousFunction.norm_coe_le_norm g.1 ⟨w, hw⟩).trans hg_norm
    linarith
  let H : HInftyBanachAlg (ball (0 : ℂ) 1) :=
    toHInftyBanachAlg ⟨hh_hol, 1, zero_le_one, hh_le1⟩
  have hH_norm : ‖H‖ ≤ 1 :=
    (BoundedContinuousFunction.norm_le zero_le_one).mpr fun w ↦ hh_le1 w.1 w.2
  have hH_pow : H ^ k = g := by
    apply Subtype.ext; ext w
    change (H.1 w) ^ k = g.1 w
    have h1 := hh_pow w.2
    rwa [bcfZeroExtend_of_mem g.1 w.2] at h1
  have hφH : φ H = 0 := by
    have h1 : (φ H) ^ k = 0 := by rw [← map_pow, hH_pow, hφg]
    exact eq_zero_of_pow_eq_zero h1
  have hψH_le : ‖ψ H‖ ≤ ρ := hcontr H hH_norm hφH
  have hψ_eq : ‖ψ g‖ = ‖ψ H‖ ^ k := by rw [← hH_pow, map_pow, norm_pow]
  have hpow_le : ‖ψ H‖ ^ k ≤ ρ ^ k := pow_le_pow_left₀ (norm_nonneg _) hψH_le k
  linarith

private lemma finiteBlaschkeHInfty_eq_zero_exists_singleton
    (φ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)))
    (u : Circle) {A : Multiset ℂ} (hA : ∀ a ∈ A, ‖a‖ < 1)
    (hφ : φ (finiteBlaschkeHInfty u hA) = 0) :
    ∃ a : ℂ, ∃ ha : ‖a‖ < 1,
      φ (finiteBlaschkeHInfty 1 (A := {a}) (by simpa using ha)) = 0 := by
  induction A using Multiset.induction_on with
  | empty =>
    exfalso
    have hconst : finiteBlaschkeHInfty u hA =
        algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ) := by
      apply Subtype.ext; ext w
      simp [coe_finiteBlaschkeHInfty_apply, blaschkeProduct_def,
        Algebra.algebraMap_eq_smul_one]
    rw [hconst, AlgHomClass.commutes, Algebra.algebraMap_self, RingHom.id_apply] at hφ
    exact Circle.coe_ne_zero u hφ
  | @cons a t ih =>
    have ha : ‖a‖ < 1 := hA a (Multiset.mem_cons_self a t)
    have ht : ∀ b ∈ t, ‖b‖ < 1 := fun b hb ↦ hA b (Multiset.mem_cons_of_mem hb)
    have hfac : finiteBlaschkeHInfty u hA =
        finiteBlaschkeHInfty 1 (A := {a}) (by simpa using ha) * finiteBlaschkeHInfty u ht := by
      apply Subtype.ext; ext w
      change blaschkeProduct u (a ::ₘ t) w.1 =
        blaschkeProduct 1 {a} w.1 * blaschkeProduct u t w.1
      rw [blaschkeProduct_cons, blaschkeProduct_singleton, Circle.coe_one, one_mul]
    rw [hfac, map_mul, mul_eq_zero] at hφ
    rcases hφ with ha0 | ht0
    · exact ⟨a, ha, ha0⟩
    · exact ih ht ht0

private lemma exists_singleton_or_blaschkeSeq_of_notMem_trivialGleasonLocus
    {φ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))}
    (hφ : φ ∉ trivialGleasonLocus) :
    (∃ b : HInftyBanachAlg (ball (0 : ℂ) 1),
        IsInterpolatingBlaschkeElement b ∧ (∃ w₀ : ball (0 : ℂ) 1, b.1 w₀ = 0) ∧ φ b = 0) ∨
      ∃ (ψ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)))
        (z : ℕ → ℂ) (hz : IsBlaschkeSeq z),
        InSameGleasonPart φ ψ ∧
          φ (blaschkeSubProd 1 hz Set.univ) = 0 ∧
          ψ (blaschkeSubProd 1 hz Set.univ) ≠ 0 := by
  have hex : ∃ ψ, InSameGleasonPart φ ψ ∧ ψ ≠ φ := by
    by_contra hno
    apply hφ
    intro ψ hpart
    by_contra hne
    exact hno ⟨ψ, hpart, hne⟩
  obtain ⟨ψ, hpart, hne⟩ := hex
  have hex_f : ∃ f₀ : HInftyBanachAlg (ball (0 : ℂ) 1), φ f₀ ≠ ψ f₀ := by
    by_contra hall
    apply hne
    ext f₀
    by_contra hdiff
    exact hall ⟨f₀, Ne.symm hdiff⟩
  obtain ⟨f₀, hf₀⟩ := hex_f
  let f₁ : HInftyBanachAlg (ball (0 : ℂ) 1) :=
    f₀ - algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (φ f₀)
  have hφf₁ : φ f₁ = 0 := by
    simp [f₁, AlgHomClass.commutes]
  have hψf₁ : ψ f₁ ≠ 0 := by
    simp only [f₁, map_sub, AlgHomClass.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    exact sub_ne_zero.mpr (Ne.symm hf₀)
  have hf₁_ne : f₁ ≠ 0 := fun h0 ↦ hψf₁ (by rw [h0, map_zero])
  have hf₁_pos : 0 < ‖f₁‖ := norm_pos_iff.mpr hf₁_ne
  let f : HInftyBanachAlg (ball (0 : ℂ) 1) := (‖f₁‖⁻¹ : ℂ) • f₁
  have hf_norm : ‖f‖ = 1 := by
    dsimp only [f]
    rw [norm_smul, norm_inv, Complex.norm_of_nonneg hf₁_pos.le, inv_mul_cancel₀ hf₁_pos.ne']
  have hf_ne : f ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hf_norm; norm_num at hf_norm
  have hφf : φ f = 0 := by simp [f, hφf₁]
  have hψf : ψ f ≠ 0 := by
    simp only [f, map_smul, smul_eq_mul]
    refine mul_ne_zero ?_ hψf₁
    exact_mod_cast (inv_pos.mpr hf₁_pos).ne'
  obtain ⟨B, g, hB, hfg, hgnz, hg_le, _⟩ := exists_blaschke_mul_nonvanishing hf_ne
  have hψ_mul : ψ B * ψ g = ψ f := by rw [← map_mul, ← hfg]
  have hψB : ψ B ≠ 0 := left_ne_zero_of_mul (hψ_mul.symm ▸ hψf)
  have hψg : ψ g ≠ 0 := right_ne_zero_of_mul (hψ_mul.symm ▸ hψf)
  have hφg : φ g ≠ 0 := nonvanishing_ne_zero_of_inSameGleasonPart hpart (hg_le.trans hf_norm.le)
    hgnz hψg
  have hφB : φ B = 0 := by
    have hmul : φ B * φ g = 0 := by rw [← map_mul, ← hfg, hφf]
    exact (mul_eq_zero.mp hmul).resolve_right hφg
  rcases hB with ⟨u, A, hA, rfl⟩ | ⟨u, z, hz, rfl⟩
  · left
    obtain ⟨a, ha, ha0⟩ := finiteBlaschkeHInfty_eq_zero_exists_singleton φ u hA hφB
    let b := finiteBlaschkeHInfty 1 (A := {a}) (by simpa using ha)
    refine ⟨b, Or.inl ⟨1, {a}, by simpa using ha, rfl⟩,
      ⟨⟨a, mem_ball_zero_iff.mpr ha⟩, ?_⟩, ha0⟩
    change blaschkeProduct 1 {a} a = 0
    rw [blaschkeProduct_singleton, blaschkeFactor_self, mul_zero]
  · right
    have hu_eq : blaschkeSeqHInfty u hz =
        algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ) *
          blaschkeSubProd 1 hz Set.univ := by
      rw [blaschkeSubProd_univ]
      apply Subtype.ext; ext w
      change blaschkeSeqMap u z w.1 = (u : ℂ) * blaschkeSeqMap 1 z w.1
      simp [blaschkeSeqMap_def]
    rw [hu_eq, map_mul, AlgHomClass.commutes, Algebra.algebraMap_self, RingHom.id_apply]
      at hφB hψB
    exact ⟨ψ, z, hz, hpart, (mul_eq_zero.mp hφB).resolve_left (Circle.coe_ne_zero u),
      right_ne_zero_of_mul hψB⟩

end NonvanishingAndBlaschkeReduction

/-! ### 2. Irreducible vanishing subset and uniform spectral gap -/

section IrreducibleVanishingAndGap

private lemma norm_blaschkeSubProd_le_one {ι : Type*} {z : ι → ℂ} (hz : IsBlaschkeSeq z)
    (A : Set ι) : ‖blaschkeSubProd 1 hz A‖ ≤ 1 := by
  refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun w ↦ ?_
  change ‖(blaschkeSubProd 1 hz A).1 w‖ ≤ 1
  rw [norm_blaschkeSubProd_apply]
  have hm := multipliable_pseudoHyperbolicExpr (hz.subtype A) w.2
  refine le_of_tendsto hm.hasProd (Eventually.of_forall fun s ↦ ?_)
  exact Finset.prod_le_one₀ (fun j _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg w.1 (z j.1))
    (fun j _ ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
      (mem_ball_zero_iff.mp w.2) (mem_ball_zero_iff.mp (hz.1 j.1))).le)

private lemma exists_irreducible_vanishing_subset
    {φ ψ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))}
    (hpart : InSameGleasonPart φ ψ)
    {z : ℕ → ℂ} (hz : IsBlaschkeSeq z)
    (hφ : φ (blaschkeSubProd 1 hz Set.univ) = 0)
    (hψ : ψ (blaschkeSubProd 1 hz Set.univ) ≠ 0) :
    ∃ S : Set ℕ,
      φ (blaschkeSubProd 1 hz S) = 0 ∧
      ∀ A C : Set ℕ, A ⊆ S → C ⊆ S → Disjoint A C →
        φ (blaschkeSubProd 1 hz A) = 0 → φ (blaschkeSubProd 1 hz C) ≠ 0 := by
  classical
  obtain ⟨ρ, hρ0, hρ1, hcontr⟩ := exists_lt_one_of_inSameGleasonPart hpart
  have hc_pos : 0 < ‖ψ (blaschkeSubProd 1 hz Set.univ)‖ := norm_pos_iff.mpr hψ
  have hc_le1 : ‖ψ (blaschkeSubProd 1 hz Set.univ)‖ ≤ 1 :=
    (norm_character_apply_le ψ _).trans (norm_blaschkeSubProd_le_one hz Set.univ)
  obtain ⟨N, hN_lt⟩ := exists_pow_lt_of_lt_one hc_pos hρ1
  have hN_pos : 1 ≤ N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, pow_zero] at hN_lt
    linarith
  let P : ℕ → Prop := fun n ↦
    ∃ E : Fin n → Set ℕ, Pairwise (fun i j ↦ Disjoint (E i) (E j)) ∧
      ∀ i : Fin n, φ (blaschkeSubProd 1 hz (E i)) = 0
  have hP1 : P 1 := ⟨fun _ ↦ Set.univ, fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
    fun _ ↦ hφ⟩
  have hnotPN : ¬ P N := by
    rintro ⟨E, hdisj, hvan⟩
    let U : Set ℕ := ⋃ i ∈ (Finset.univ : Finset (Fin N)), E i
    have hprod_U : blaschkeSubProd 1 hz U = ∏ i : Fin N, blaschkeSubProd 1 hz (E i) := by
      have h := blaschkeSubProd_finset_biUnion 1 hz (Finset.univ : Finset (Fin N)) E
        (fun i _ j _ hij ↦ hdisj hij)
      simpa [U] using h
    have huniv : blaschkeSubProd 1 hz Set.univ =
        blaschkeSubProd 1 hz U * blaschkeSubProd 1 hz Uᶜ := by
      rw [blaschkeSubProd_univ]
      exact blaschkeSubProd_compl 1 hz U
    have hnorm_le : ‖ψ (blaschkeSubProd 1 hz Set.univ)‖ ≤ ρ ^ N := by
      rw [huniv, hprod_U, map_mul, map_prod, norm_mul, norm_prod]
      have hfac : ∏ i : Fin N, ‖ψ (blaschkeSubProd 1 hz (E i))‖ ≤ ∏ _i : Fin N, ρ :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
          hcontr _ (norm_blaschkeSubProd_le_one hz (E i)) (hvan i)
      have hcompl : ‖ψ (blaschkeSubProd 1 hz Uᶜ)‖ ≤ 1 :=
        (norm_character_apply_le ψ _).trans (norm_blaschkeSubProd_le_one hz Uᶜ)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hfac
      nlinarith [pow_nonneg hρ0 N, norm_nonneg (ψ (blaschkeSubProd 1 hz Uᶜ))]
    linarith
  let m : ℕ := Nat.findGreatest P N
  have hm_ge1 : 1 ≤ m := Nat.le_findGreatest hN_pos hP1
  have hm_leN : m ≤ N := Nat.findGreatest_le N
  have hPm : P m := Nat.findGreatest_spec hN_pos hP1
  have hm_ltN : m < N := lt_of_le_of_ne hm_leN fun heq ↦ hnotPN (heq ▸ hPm)
  have hnotPm1 : ¬ P (m + 1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self m) hm_ltN
  obtain ⟨E, hdisj, hvan⟩ := hPm
  let i₀ : Fin m := ⟨0, by omega⟩
  refine ⟨E i₀, hvan i₀, fun A C hAS hCS hAC hφA hφC ↦ hnotPm1 ?_⟩
  let E' : Fin (m + 1) → Set ℕ := fun j ↦
    if hj0 : j.1 = 0 then A
    else if hjm : j.1 < m then E ⟨j.1, hjm⟩
    else C
  refine ⟨E', ?_, ?_⟩
  · intro j₁ j₂ hne
    have hne_val : j₁.1 ≠ j₂.1 := fun h ↦ hne (Fin.ext h)
    dsimp only [Function.onFun, E']
    by_cases h10 : j₁.1 = 0 <;> by_cases h20 : j₂.1 = 0
    · omega
    · simp only [h10, h20, ↓reduceDIte]
      by_cases h2m : j₂.1 < m
      · simp only [h2m, ↓reduceDIte]
        have hne2 : i₀ ≠ ⟨j₂.1, h2m⟩ := fun h ↦ h20 (congrArg Fin.val h).symm
        exact (hdisj hne2).mono_left hAS
      · simp only [h2m, ↓reduceDIte]; exact hAC
    · simp only [h10, h20, ↓reduceDIte]
      by_cases h1m : j₁.1 < m
      · simp only [h1m, ↓reduceDIte]
        have hne1 : ⟨j₁.1, h1m⟩ ≠ i₀ := fun h ↦ h10 (congrArg Fin.val h)
        exact (hdisj hne1).mono_right hAS
      · simp only [h1m, ↓reduceDIte]; exact hAC.symm
    · simp only [h10, h20, ↓reduceDIte]
      by_cases h1m : j₁.1 < m <;> by_cases h2m : j₂.1 < m
      · simp only [h1m, h2m, ↓reduceDIte]
        exact hdisj (fun h ↦ hne_val (by simpa using congrArg Fin.val h))
      · simp only [h1m, h2m, ↓reduceDIte]
        have hne1 : ⟨j₁.1, h1m⟩ ≠ i₀ := fun h ↦ h10 (congrArg Fin.val h)
        exact (hdisj hne1).mono_right hCS
      · simp only [h1m, h2m, ↓reduceDIte]
        have hne2 : i₀ ≠ ⟨j₂.1, h2m⟩ := fun h ↦ h20 (congrArg Fin.val h).symm
        exact (hdisj hne2).mono_left hCS
      · omega
  · intro j
    dsimp only [E']
    by_cases hj0 : j.1 = 0
    · simp only [hj0, ↓reduceDIte]; exact hφA
    · by_cases hjm : j.1 < m
      · simp only [hj0, hjm, ↓reduceDIte]; exact hvan ⟨j.1, hjm⟩
      · simp only [hj0, hjm, ↓reduceDIte]; exact hφC

private lemma exists_gap_of_irreducible_vanishing
    {φ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))}
    {z : ℕ → ℂ} (hz : IsBlaschkeSeq z) {S : Set ℕ}
    (hirr : ∀ A C : Set ℕ, A ⊆ S → C ⊆ S → Disjoint A C →
      φ (blaschkeSubProd 1 hz A) = 0 → φ (blaschkeSubProd 1 hz C) ≠ 0) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ A : Set ℕ, A ⊆ S → φ (blaschkeSubProd 1 hz A) ≠ 0 →
        δ₀ ≤ ‖φ (blaschkeSubProd 1 hz A)‖ := by
  by_contra hno
  have hsmall : ∀ δ : ℝ, 0 < δ → ∃ A : Set ℕ, A ⊆ S ∧
      φ (blaschkeSubProd 1 hz A) ≠ 0 ∧ ‖φ (blaschkeSubProd 1 hz A)‖ < δ := by
    intro δ hδ
    let δ' := min δ 1
    have hδ'0 : 0 < δ' := lt_min hδ zero_lt_one
    have hδ'1 : δ' ≤ 1 := min_le_right δ 1
    by_contra hall
    apply hno
    refine ⟨δ', hδ'0, hδ'1, fun A hAS hAne ↦ ?_⟩
    by_contra hlt
    exact hall ⟨A, hAS, hAne, (not_le.mp hlt).trans_le (min_le_left δ 1)⟩
  have hstep : ∀ U : Set ℕ, U ⊆ S → φ (blaschkeSubProd 1 hz U) ≠ 0 →
      ∃ E : Set ℕ, E ⊆ S ∧ Disjoint U E ∧ φ (blaschkeSubProd 1 hz (U ∪ E)) ≠ 0 ∧
        ‖φ (blaschkeSubProd 1 hz E)‖ < 1 / 2 := by
    intro U hUS hUne
    set t : ℝ := ‖φ (blaschkeSubProd 1 hz U)‖
    have ht_pos : 0 < t := norm_pos_iff.mpr hUne
    obtain ⟨A, hAS, hAne, hAlt⟩ := hsmall (t / 2) (by positivity)
    let E : Set ℕ := A \ U
    have hES : E ⊆ S := Set.sdiff_subset.trans hAS
    have hUE_disj : Disjoint U E := disjoint_sdiff_self_right
    have hA_eq : A = (A ∩ U) ∪ E := (Set.inter_union_sdiff A U).symm
    have hA_prod : blaschkeSubProd 1 hz A =
        blaschkeSubProd 1 hz (A ∩ U) * blaschkeSubProd 1 hz E := by
      conv_lhs => rw [hA_eq]
      exact blaschkeSubProd_union_disjoint 1 hz
        (disjoint_sdiff_self_right.mono_left Set.inter_subset_right)
    have hU_eq : U = (A ∩ U) ∪ (U \ A) := by
      ext x; simp [and_comm]; tauto
    have hU_prod : blaschkeSubProd 1 hz U =
        blaschkeSubProd 1 hz (A ∩ U) * blaschkeSubProd 1 hz (U \ A) := by
      conv_lhs => rw [hU_eq]
      exact blaschkeSubProd_union_disjoint 1 hz
        (disjoint_sdiff_self_right.mono_left Set.inter_subset_left)
    have ht_le : t ≤ ‖φ (blaschkeSubProd 1 hz (A ∩ U))‖ := by
      dsimp only [t]
      rw [hU_prod, map_mul, norm_mul]
      have hle1 : ‖φ (blaschkeSubProd 1 hz (U \ A))‖ ≤ 1 :=
        (norm_character_apply_le φ _).trans (norm_blaschkeSubProd_le_one hz (U \ A))
      nlinarith [norm_nonneg (φ (blaschkeSubProd 1 hz (A ∩ U)))]
    have hEne : φ (blaschkeSubProd 1 hz E) ≠ 0 := by
      intro h0
      apply hAne
      rw [hA_prod, map_mul, h0, mul_zero]
    have hUE_ne : φ (blaschkeSubProd 1 hz (U ∪ E)) ≠ 0 := by
      rw [blaschkeSubProd_union_disjoint 1 hz hUE_disj, map_mul]
      exact mul_ne_zero hUne hEne
    have hE_lt : ‖φ (blaschkeSubProd 1 hz E)‖ < 1 / 2 := by
      have hmul : ‖φ (blaschkeSubProd 1 hz (A ∩ U))‖ * ‖φ (blaschkeSubProd 1 hz E)‖ < t / 2 := by
        rwa [← norm_mul, ← map_mul, ← hA_prod]
      nlinarith [norm_nonneg (φ (blaschkeSubProd 1 hz E))]
    exact ⟨E, hES, hUE_disj, hUE_ne, hE_lt⟩
  let State := {U : Set ℕ // U ⊆ S ∧ φ (blaschkeSubProd 1 hz U) ≠ 0}
  have hinit : State := ⟨∅, Set.empty_subset S, by
    rw [blaschkeSubProd_empty, AlgHomClass.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      Circle.coe_one]
    exact one_ne_zero⟩
  let next : State → State × Set ℕ := fun st ↦
    let hex := hstep st.1 st.2.1 st.2.2
    let E := Classical.choose hex
    have hE := Classical.choose_spec hex
    (⟨st.1 ∪ E, Set.union_subset st.2.1 hE.1, hE.2.2.1⟩, E)
  let seq : ℕ → State × Set ℕ := Nat.rec (hinit, ∅) (fun _ prev ↦ next prev.1)
  let U : ℕ → Set ℕ := fun n ↦ (seq n).1.1
  let E : ℕ → Set ℕ := fun n ↦ (seq (n + 1)).2
  have hE_props : ∀ n : ℕ, E n ⊆ S ∧ Disjoint (U n) (E n) ∧ U (n + 1) = U n ∪ E n ∧
      ‖φ (blaschkeSubProd 1 hz (E n))‖ < 1 / 2 := fun n ↦ by
    have hspec := Classical.choose_spec (hstep (seq n).1.1 (seq n).1.2.1 (seq n).1.2.2)
    exact ⟨hspec.1, hspec.2.1, rfl, hspec.2.2.2⟩
  have hU_mono : ∀ m n : ℕ, m ≤ n → U m ⊆ U n := by
    intro m n hmn
    induction hmn with
    | refl => exact Subset.rfl
    | @step k _ ih =>
      exact ih.trans (by rw [(hE_props k).2.2.1]; exact Set.subset_union_left)
  have hE_sub_U : ∀ k n : ℕ, k < n → E k ⊆ U n := fun k n hkn ↦
    (by rw [(hE_props k).2.2.1]; exact Set.subset_union_right : E k ⊆ U (k + 1)).trans
      (hU_mono (k + 1) n hkn)
  have hE_disj : Pairwise (fun m n ↦ Disjoint (E m) (E n)) := by
    intro m n hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hE_props n).2.1.mono_left (hE_sub_U m n hlt)
    · exact (hE_props m).2.1.symm.mono_right (hE_sub_U n m hgt)
  let E_even : Set ℕ := ⋃ k : ℕ, E (2 * k)
  let E_odd : Set ℕ := ⋃ k : ℕ, E (2 * k + 1)
  have hvan_union : ∀ f : ℕ → ℕ, Function.Injective f →
      φ (blaschkeSubProd 1 hz (⋃ k : ℕ, E (f k))) = 0 := by
    intro f hf
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    let T : Set ℕ := ⋃ k ∈ Finset.range N, E (f k)
    have hT_sub : T ⊆ ⋃ k : ℕ, E (f k) :=
      Set.iUnion₂_subset fun k _ ↦ Set.subset_iUnion (fun k ↦ E (f k)) k
    have hsplit : blaschkeSubProd 1 hz (⋃ k : ℕ, E (f k)) =
        blaschkeSubProd 1 hz T * blaschkeSubProd 1 hz ((⋃ k : ℕ, E (f k)) \ T) := by
      conv_lhs => rw [← Set.union_sdiff_cancel hT_sub]
      exact blaschkeSubProd_union_disjoint 1 hz disjoint_sdiff_self_right
    have hT_prod : blaschkeSubProd 1 hz T =
        ∏ k ∈ Finset.range N, blaschkeSubProd 1 hz (E (f k)) := by
      have h := blaschkeSubProd_finset_biUnion 1 hz (Finset.range N) (fun k ↦ E (f k))
        (fun i _ j _ hij ↦ hE_disj (fun h ↦ hij (hf h)))
      simpa [T] using h
    have hle_pow : ‖φ (blaschkeSubProd 1 hz (⋃ k : ℕ, E (f k)))‖ ≤ (1 / 2 : ℝ) ^ N := by
      rw [hsplit, hT_prod, map_mul, map_prod, norm_mul, norm_prod]
      have h1 : ∏ k ∈ Finset.range N, ‖φ (blaschkeSubProd 1 hz (E (f k)))‖ ≤
          ∏ _k ∈ Finset.range N, (1 / 2 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ (hE_props (f k)).2.2.2.le
      have h2 : ‖φ (blaschkeSubProd 1 hz ((⋃ k : ℕ, E (f k)) \ T))‖ ≤ 1 :=
        (norm_character_apply_le φ _).trans (norm_blaschkeSubProd_le_one hz _)
      simp only [Finset.prod_const, Finset.card_range] at h1
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N,
        norm_nonneg (φ (blaschkeSubProd 1 hz ((⋃ k : ℕ, E (f k)) \ T)))]
    linarith
  have hE_even_sub : E_even ⊆ S := Set.iUnion_subset fun k ↦ (hE_props (2 * k)).1
  have hE_odd_sub : E_odd ⊆ S := Set.iUnion_subset fun k ↦ (hE_props (2 * k + 1)).1
  have hE_eo_disj : Disjoint E_even E_odd := by
    rw [Set.disjoint_iUnion_left]
    intro k
    rw [Set.disjoint_iUnion_right]
    intro j
    exact hE_disj (show 2 * k ≠ 2 * j + 1 by omega)
  exact hirr E_even E_odd hE_even_sub hE_odd_sub hE_eo_disj
    (hvan_union (fun k ↦ 2 * k) fun _ _ h ↦ by dsimp only at h; omega)
    (hvan_union (fun k ↦ 2 * k + 1) fun _ _ h ↦ by dsimp only at h; omega)

end IrreducibleVanishingAndGap

/-! ### 3. Fiber-halving separation and dyadic discrepancy extraction -/

section FiberHalvingAndDiscrepancy

private lemma tsum_le_two_mul_tsum_of_atMostTwoToOne {α β : Type*}
    {f : α → ℝ} {g : β → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg_nn : ∀ b, 0 ≤ g b) (hf_sum : Summable f) (hg_sum : Summable g)
    (π : α → β) (hle : ∀ a, f a ≤ C * g (π a))
    (h2to1 : ∀ a₁ a₂ a₃ : α, π a₁ = π a₂ → π a₂ = π a₃ → a₁ = a₂ ∨ a₁ = a₃ ∨ a₂ = a₃) :
    (∑' a : α, f a) ≤ 2 * C * (∑' b : β, g b) := by
  classical
  refine hf_sum.tsum_le_of_sum_le fun s ↦ ?_
  calc ∑ a ∈ s, f a
      ≤ ∑ a ∈ s, C * g (π a) := Finset.sum_le_sum fun a _ ↦ hle a
    _ = ∑ b ∈ s.image π, ∑ a ∈ s with π a = b, C * g (π a) :=
        (Finset.sum_fiberwise_of_maps_to (fun a ha ↦ Finset.mem_image_of_mem π ha) _).symm
    _ ≤ ∑ b ∈ s.image π, 2 * (C * g b) := by
        refine Finset.sum_le_sum fun b _ ↦ ?_
        have hcard : (s.filter fun a ↦ π a = b).card ≤ 2 := by
          by_contra hgt
          obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, h12, h13, h23⟩ :=
            Finset.two_lt_card.mp (not_le.mp hgt)
          have hb1 : π a₁ = b := (Finset.mem_filter.mp ha₁).2
          have hb2 : π a₂ = b := (Finset.mem_filter.mp ha₂).2
          have hb3 : π a₃ = b := (Finset.mem_filter.mp ha₃).2
          rcases h2to1 a₁ a₂ a₃ (hb1.trans hb2.symm) (hb2.trans hb3.symm) with rfl | rfl | rfl
          · exact h12 rfl
          · exact h13 rfl
          · exact h23 rfl
        calc ∑ a ∈ s with π a = b, C * g (π a)
            = ∑ _a ∈ s.filter (fun a ↦ π a = b), C * g b :=
              Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
          _ = ((s.filter fun a ↦ π a = b).card : ℝ) * (C * g b) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * (C * g b) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg hC (hg_nn b))
    _ = 2 * C * ∑ b ∈ s.image π, g b := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ by ring
    _ ≤ 2 * C * ∑' b : β, g b :=
        mul_le_mul_of_nonneg_left (hg_sum.sum_le_tsum (s.image π) fun b _ ↦ hg_nn b) (by positivity)

private lemma norm_blaschkeSubProd_le_factor {ι : Type*} {z : ι → ℂ} (hz : IsBlaschkeSeq z)
    {F : Set ι} (w : ball (0 : ℂ) 1) (t : F) :
    ‖(blaschkeSubProd 1 hz F).1 w‖ ≤ TauCeti.pseudoHyperbolicExpr w.1 (z t.1) := by
  rw [norm_blaschkeSubProd_apply]
  have hm := multipliable_pseudoHyperbolicExpr (hz.subtype F) w.2
  have hle : (∏' j : F, TauCeti.pseudoHyperbolicExpr w.1 (z j.1)) ≤
      ∏ j ∈ ({t} : Finset F), TauCeti.pseudoHyperbolicExpr w.1 (z j.1) := by
    refine le_of_tendsto hm.hasProd ?_
    filter_upwards [Filter.eventually_ge_atTop ({t} : Finset F)] with s hs
    exact Finset.prod_le_prod_of_subset_of_le_one₀ hs
      (fun j _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg w.1 (z j.1))
      (fun j _ _ ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
        (mem_ball_zero_iff.mp w.2) (mem_ball_zero_iff.mp (hz.1 j.1))).le)
  simpa using hle

private lemma not_vanish_of_paired_subset
    {φ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))}
    {z : ℕ → ℂ} (hz : IsBlaschkeSeq z) {S : Set ℕ} {δ₀ : ℝ}
    (hδ₀_pos : 0 < δ₀) (hδ₀_le1 : δ₀ ≤ 1)
    (hgap : ∀ A : Set ℕ, A ⊆ S → φ (blaschkeSubProd 1 hz A) ≠ 0 →
      δ₀ ≤ ‖φ (blaschkeSubProd 1 hz A)‖)
    (hirr : ∀ A C : Set ℕ, A ⊆ S → C ⊆ S → Disjoint A C →
      φ (blaschkeSubProd 1 hz A) = 0 → φ (blaschkeSubProd 1 hz C) ≠ 0)
    {E F : Set ℕ} (hES : E ⊆ S) (hFS : F ⊆ S) (hEF : Disjoint E F)
    (π : E → F)
    (hclose : ∀ s : E, TauCeti.pseudoHyperbolicExpr (z s.1) (z (π s).1) ≤
      2 * min (δ₀ / 8) (1 / 4))
    (h2to1 : ∀ a₁ a₂ a₃ : E, π a₁ = π a₂ → π a₂ = π a₃ → a₁ = a₂ ∨ a₁ = a₃ ∨ a₂ = a₃) :
    φ (blaschkeSubProd 1 hz E) ≠ 0 := by
  intro hφE
  set r : ℝ := min (δ₀ / 8) (1 / 4)
  have hr_pos : 0 < r := lt_min (by positivity) (by norm_num)
  have hr_le_d : r ≤ δ₀ / 8 := min_le_left _ _
  have hr_le_4 : r ≤ 1 / 4 := min_le_right _ _
  have h2r_lt1 : 2 * r < 1 := by linarith
  have hFne : φ (blaschkeSubProd 1 hz F) ≠ 0 := hirr E F hES hFS hEF hφE
  have hFge : δ₀ ≤ ‖φ (blaschkeSubProd 1 hz F)‖ := hgap F hFS hFne
  obtain ⟨U, hU⟩ := exists_ultrafilter_evalCharacter_tendsto φ
  set L : ℝ := 2 * Real.log (2 / δ₀)
  set M : ℝ := 6 * L
  have hF_ev : ∀ᶠ w : ball (0 : ℂ) 1 in (U : Filter (ball (0 : ℂ) 1)),
      δ₀ / 2 < ‖(blaschkeSubProd 1 hz F).1 w‖ := by
    have ht : Tendsto (fun w : ball (0 : ℂ) 1 ↦ ‖(blaschkeSubProd 1 hz F).1 w‖)
        (U : Filter (ball (0 : ℂ) 1)) (𝓝 ‖φ (blaschkeSubProd 1 hz F)‖) :=
      continuous_norm.continuousAt.tendsto.comp
        (((WeakDual.eval_continuous (blaschkeSubProd 1 hz F)).comp
          continuous_subtype_val).continuousAt.tendsto.comp hU)
    exact ht.eventually (lt_mem_nhds (by linarith))
  have hE_ev : ∀ᶠ w : ball (0 : ℂ) 1 in (U : Filter (ball (0 : ℂ) 1)),
      ‖(blaschkeSubProd 1 hz E).1 w‖ < Real.exp (-(M / (2 * r ^ 2))) := by
    have ht : Tendsto (fun w : ball (0 : ℂ) 1 ↦ ‖(blaschkeSubProd 1 hz E).1 w‖)
        (U : Filter (ball (0 : ℂ) 1)) (𝓝 ‖φ (blaschkeSubProd 1 hz E)‖) :=
      continuous_norm.continuousAt.tendsto.comp
        (((WeakDual.eval_continuous (blaschkeSubProd 1 hz E)).comp
          continuous_subtype_val).continuousAt.tendsto.comp hU)
    rw [hφE, norm_zero] at ht
    exact ht.eventually (gt_mem_nhds (Real.exp_pos _))
  obtain ⟨w, hwF, hwE⟩ := (hF_ev.and hE_ev).exists
  have hw1 : ‖w.1‖ < 1 := mem_ball_zero_iff.mp w.2
  have hwF_ne : (blaschkeSubProd 1 hz F).1 w ≠ 0 :=
    norm_pos_iff.mp ((by positivity : (0 : ℝ) < δ₀ / 2).trans hwF)
  have hsumF_le : (∑' t : F, (1 - TauCeti.pseudoHyperbolicExpr w.1 (z t.1) ^ 2)) ≤ L := by
    have h1 : (∑' t : F, (1 - TauCeti.pseudoHyperbolicExpr w.1 (z t.1) ^ 2)) ≤
        2 * Real.log (1 / ‖(blaschkeSubProd 1 hz F).1 w‖) :=
      tsum_one_sub_pseudoHyperbolicExpr_sq_le_two_mul_log 1 (hz.subtype F) hwF_ne
    have hlog : Real.log (1 / ‖(blaschkeSubProd 1 hz F).1 w‖) ≤ Real.log (2 / δ₀) :=
      Real.log_le_log (div_pos one_pos (norm_pos_iff.mpr hwF_ne))
        (by rw [div_le_div_iff₀ (norm_pos_iff.mpr hwF_ne) hδ₀_pos]; linarith)
    dsimp only [L]; linarith
  have hsumE_le : (∑' s : E, (1 - TauCeti.pseudoHyperbolicExpr w.1 (z s.1) ^ 2)) ≤ M := by
    have hfac3 : (1 + 2 * r) / (1 - 2 * r) ≤ 3 := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - 2 * r)]; linarith
    have hpt : ∀ s : E, 1 - TauCeti.pseudoHyperbolicExpr w.1 (z s.1) ^ 2 ≤
        3 * (1 - TauCeti.pseudoHyperbolicExpr w.1 (z (π s).1) ^ 2) := fun s ↦ by
      have h1 := one_sub_pseudoHyperbolicExpr_sq_le_mul hw1
        (mem_ball_zero_iff.mp (hz.1 (π s).1)) (mem_ball_zero_iff.mp (hz.1 s.1))
        h2r_lt1 (by rw [TauCeti.pseudoHyperbolicExpr_comm]; exact hclose s)
      have hnn : 0 ≤ 1 - TauCeti.pseudoHyperbolicExpr w.1 (z (π s).1) ^ 2 := by
        have hlt := TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hw1
          (mem_ball_zero_iff.mp (hz.1 (π s).1))
        nlinarith [TauCeti.pseudoHyperbolicExpr_nonneg w.1 (z (π s).1)]
      exact h1.trans (mul_le_mul_of_nonneg_right hfac3 hnn)
    have h2 := tsum_le_two_mul_tsum_of_atMostTwoToOne (by norm_num : (0 : ℝ) ≤ 3)
      (fun t ↦ by
        have hlt := TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hw1
          (mem_ball_zero_iff.mp (hz.1 t.1))
        nlinarith [TauCeti.pseudoHyperbolicExpr_nonneg w.1 (z t.1)])
      (summable_one_sub_pseudoHyperbolicExpr_sq (hz.subtype E) w.2)
      (summable_one_sub_pseudoHyperbolicExpr_sq (hz.subtype F) w.2)
      π hpt h2to1
    dsimp only [M]; linarith
  have hex_close : ∃ s₀ : E, TauCeti.pseudoHyperbolicExpr w.1 (z s₀.1) < r := by
    by_contra hfar
    have hall : ∀ s : E, r ≤ TauCeti.pseudoHyperbolicExpr w.1 (z s.1) := fun s ↦
      not_lt.mp fun hlt ↦ hfar ⟨s, hlt⟩
    have hlb : Real.exp (-(M / (2 * r ^ 2))) ≤ ‖(blaschkeSubProd 1 hz E).1 w‖ :=
      exp_le_norm_blaschkeSeqHInfty_of_tsum_le 1 (hz.subtype E) hr_pos hall hsumE_le
    linarith
  obtain ⟨s₀, hs₀⟩ := hex_close
  have htri : TauCeti.pseudoHyperbolicExpr w.1 (z (π s₀).1) < δ₀ / 2 := by
    have h1 := TauCeti.pseudoHyperbolicExpr_triangle hw1
      (mem_ball_zero_iff.mp (hz.1 (π s₀).1)) (mem_ball_zero_iff.mp (hz.1 s₀.1))
    have h2 := hclose s₀
    linarith
  have hF_le := norm_blaschkeSubProd_le_factor hz w (π s₀)
  linarith

private lemma exists_separated_vanishing_subset
    {φ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))}
    {z : ℕ → ℂ} (hz : IsBlaschkeSeq z) {S : Set ℕ} {δ₀ : ℝ}
    (hδ₀_pos : 0 < δ₀) (hδ₀_le1 : δ₀ ≤ 1)
    (hφS : φ (blaschkeSubProd 1 hz S) = 0)
    (hgap : ∀ A : Set ℕ, A ⊆ S → φ (blaschkeSubProd 1 hz A) ≠ 0 →
      δ₀ ≤ ‖φ (blaschkeSubProd 1 hz A)‖)
    (hirr : ∀ A C : Set ℕ, A ⊆ S → C ⊆ S → Disjoint A C →
      φ (blaschkeSubProd 1 hz A) = 0 → φ (blaschkeSubProd 1 hz C) ≠ 0) :
    ∃ G₀ : Set ℕ, G₀ ⊆ S ∧ φ (blaschkeSubProd 1 hz G₀) = 0 ∧
      ∀ i ∈ G₀, ∀ j ∈ G₀, i ≠ j →
        min (δ₀ / 8) (1 / 4) ≤ TauCeti.pseudoHyperbolicExpr (z i) (z j) := by
  classical
  set r : ℝ := min (δ₀ / 8) (1 / 4)
  have hr_pos : 0 < r := lt_min (by positivity) (by norm_num)
  have hr_le_4 : r ≤ 1 / 4 := min_le_right _ _
  -- Step 1: Zorn's lemma gives a maximal `r`-separated subset `G ⊆ S`.
  let C : Set (Set ℕ) :=
    {G : Set ℕ | G ⊆ S ∧ ∀ i ∈ G, ∀ j ∈ G, i ≠ j → r ≤ TauCeti.pseudoHyperbolicExpr (z i) (z j)}
  have hchain : ∀ c ⊆ C, IsChain (· ⊆ ·) c → ∃ ub ∈ C, ∀ G ∈ c, G ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun G hGc ↦ (hc hGc).1, ?_⟩,
      fun G hGc ↦ Set.subset_sUnion_of_mem hGc⟩
    rintro i ⟨G₁, hG₁c, hi⟩ j ⟨G₂, hG₂c, hj⟩ hij
    rcases hch.total hG₁c hG₂c with h12 | h21
    · exact (hc hG₂c).2 i (h12 hi) j hj hij
    · exact (hc hG₁c).2 i hi j (h21 hj) hij
  obtain ⟨G, hGC, hGmax⟩ := zorn_subset C hchain
  have hGS : G ⊆ S := hGC.1
  have hGsep : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → r ≤ TauCeti.pseudoHyperbolicExpr (z i) (z j) := hGC.2
  -- Step 2: Every `s ∈ S` has a `parent s ∈ G` at pseudo-hyperbolic distance `< r`.
  have hex_parent : ∀ s : S, ∃ g : G, TauCeti.pseudoHyperbolicExpr (z s.1) (z g.1) < r := by
    intro s
    by_cases hsG : s.1 ∈ G
    · exact ⟨⟨s.1, hsG⟩, by rw [TauCeti.pseudoHyperbolicExpr_self]; exact hr_pos⟩
    · by_contra hfar
      have hG'_mem : insert s.1 G ∈ C := by
        refine ⟨Set.insert_subset s.2 hGS, fun i hi j hj hij ↦ ?_⟩
        rcases hi with rfl | hiG <;> rcases hj with rfl | hjG
        · exact absurd rfl hij
        · exact not_lt.mp fun hlt ↦ hfar ⟨⟨j, hjG⟩, hlt⟩
        · rw [TauCeti.pseudoHyperbolicExpr_comm]
          exact not_lt.mp fun hlt ↦ hfar ⟨⟨i, hiG⟩, hlt⟩
        · exact hGsep i hiG j hjG hij
      have hsub := hGmax hG'_mem (Set.subset_insert s.1 G)
      exact hsG (hsub (Set.mem_insert s.1 G))
  let parent : S → G := fun s ↦
    if hsG : s.1 ∈ G then ⟨s.1, hsG⟩ else Classical.choose (hex_parent s)
  have hparent_dist : ∀ s : S, TauCeti.pseudoHyperbolicExpr (z s.1) (z (parent s).1) < r := by
    intro s
    dsimp only [parent]
    split_ifs with hsG
    · rw [TauCeti.pseudoHyperbolicExpr_self]; exact hr_pos
    · exact Classical.choose_spec (hex_parent s)
  have hparent_self : ∀ g : G, parent ⟨g.1, hGS g.2⟩ = g := fun g ↦ by
    simp only [parent, g.2, ↓reduceDIte]
  -- Step 3: Every fiber `fib g = {s : S | parent s = g}` is finite.
  have hfib_fin : ∀ g : G, ({s : S | parent s = g}).Finite := by
    intro g
    have hg1 : ‖z g.1‖ < 1 := mem_ball_zero_iff.mp (hz.1 g.1)
    let c : ℝ := ((1 - r) / (1 + r)) * (1 - ‖z g.1‖)
    have hc_pos : 0 < c := mul_pos (div_pos (by linarith) (by linarith)) (sub_pos.mpr hg1)
    have hfin_nat : ({n : ℕ | c ≤ 1 - ‖z n‖}).Finite := by
      have hev := hz.2.tendsto_cofinite_zero.eventually (gt_mem_nhds hc_pos)
      rw [Filter.eventually_cofinite] at hev
      exact hev.subset fun n hn ↦ not_lt.mpr hn
    have hsub : {s : S | parent s = g} ⊆ Subtype.val ⁻¹' {n : ℕ | c ≤ 1 - ‖z n‖} := by
      intro s hs
      have hdist : TauCeti.pseudoHyperbolicExpr (z s.1) (z g.1) < r := hs ▸ hparent_dist s
      have hs1 : ‖z s.1‖ < 1 := mem_ball_zero_iff.mp (hz.1 s.1)
      have hrev := TauCeti.abs_sub_div_one_sub_mul_le_pseudoHyperbolicExpr_of_norm_lt_one hs1 hg1
      have hden_pos : 0 < 1 - ‖z s.1‖ * ‖z g.1‖ := by
        nlinarith [norm_nonneg (z s.1), norm_nonneg (z g.1)]
      have hdiff_le : ‖z s.1‖ - ‖z g.1‖ ≤ r * (1 - ‖z s.1‖ * ‖z g.1‖) := by
        have h1 : |‖z s.1‖ - ‖z g.1‖| ≤ r * (1 - ‖z s.1‖ * ‖z g.1‖) :=
          (div_le_iff₀ hden_pos).mp (hrev.trans hdist.le)
        exact (le_abs_self _).trans h1
      have hprod_le : 1 - ‖z s.1‖ * ‖z g.1‖ ≤ (1 - ‖z s.1‖) + (1 - ‖z g.1‖) := by
        nlinarith [norm_nonneg (z s.1), norm_nonneg (z g.1)]
      change c ≤ 1 - ‖z s.1‖
      dsimp only [c]
      rw [mul_comm, ← mul_div_assoc, div_le_iff₀ (by linarith : 0 < 1 + r)]
      nlinarith
    exact (hfin_nat.preimage Subtype.val_injective.injOn).subset hsub
  let fibFin : G → Finset S := fun g ↦ (hfib_fin g).toFinset
  have hmem_fib : ∀ g : G, ∀ s : S, s ∈ fibFin g ↔ parent s = g := fun g s ↦
    (hfib_fin g).mem_toFinset
  have hself_mem_fib : ∀ g : G, ⟨g.1, hGS g.2⟩ ∈ fibFin g := fun g ↦
    (hmem_fib g _).mpr (hparent_self g)
  let fibEquiv : ∀ g : G, Fin (fibFin g).card ≃ fibFin g := fun g ↦
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe])
  let idxOf : ∀ s : S, Fin (fibFin (parent s)).card := fun s ↦
    (fibEquiv (parent s)).symm ⟨s, (hmem_fib (parent s) s).mpr rfl⟩
  let ofIdx : ∀ g : G, Fin (fibFin g).card → fibFin g := fun g ↦
    (fibEquiv g).toFun
  have hidx_ofIdx : ∀ (g : G) (j : Fin (fibFin g).card),
      parent (ofIdx g j).1 = g ∧
      ∀ (_ : parent (ofIdx g j).1 = g),
        (idxOf (ofIdx g j).1).1 = j.1 := by
    intro g j
    have hp : parent (ofIdx g j).1 = g := (hmem_fib g (ofIdx g j).1).mp (ofIdx g j).2
    refine ⟨hp, fun _ ↦ ?_⟩
    dsimp only [idxOf, ofIdx]
    have hcast : ∀ (g' : G) (_ : g' = g) (x : fibFin g') (y : fibFin g),
        x.1 = y.1 → ((fibEquiv g').symm x).1 = ((fibEquiv g).symm y).1 := by
      rintro _ rfl x y hxy
      rw [Subtype.ext hxy]
    rw [hcast (parent (ofIdx g j).1) hp ⟨(ofIdx g j).1, _⟩ (ofIdx g j) rfl]
    simp [ofIdx]
  -- Step 4: Partition `S` into singleton-fiber centers `G₀` and two paired halves `E₀, E₁`.
  let G₀ : Set ℕ := {n : ℕ | ∃ h : n ∈ S, (fibFin (parent ⟨n, h⟩)).card = 1}
  let E₀ : Set ℕ := {n : ℕ | ∃ h : n ∈ S, 2 ≤ (fibFin (parent ⟨n, h⟩)).card ∧
    (idxOf ⟨n, h⟩).1 % 2 = 0}
  let E₁ : Set ℕ := {n : ℕ | ∃ h : n ∈ S, 2 ≤ (fibFin (parent ⟨n, h⟩)).card ∧
    (idxOf ⟨n, h⟩).1 % 2 = 1}
  have hG₀_sub_G : G₀ ⊆ G := by
    rintro n ⟨hnS, hcard1⟩
    set g := parent ⟨n, hnS⟩
    have hm1 : ⟨n, hnS⟩ ∈ fibFin g := (hmem_fib g _).mpr rfl
    have hm2 : ⟨g.1, hGS g.2⟩ ∈ fibFin g := hself_mem_fib g
    have heq : (⟨n, hnS⟩ : S) = ⟨g.1, hGS g.2⟩ :=
      Finset.card_le_one.mp hcard1.le _ hm1 _ hm2
    have hng : n = g.1 := congrArg (Subtype.val : S → ℕ) heq
    exact hng ▸ g.2
  have hG₀S : G₀ ⊆ S := hG₀_sub_G.trans hGS
  have hE₀S : E₀ ⊆ S := fun _ ⟨h, _⟩ ↦ h
  have hE₁S : E₁ ⊆ S := fun _ ⟨h, _⟩ ↦ h
  have hG₀E₀ : Disjoint G₀ E₀ := Set.disjoint_left.mpr fun n ⟨h1, hc1⟩ ⟨h2, hc2, _⟩ ↦ by omega
  have hG₀E₁ : Disjoint G₀ E₁ := Set.disjoint_left.mpr fun n ⟨h1, hc1⟩ ⟨h2, hc2, _⟩ ↦ by omega
  have hE₀E₁ : Disjoint E₀ E₁ := Set.disjoint_left.mpr fun n ⟨h1, _, hm0⟩ ⟨h2, _, hm1⟩ ↦ by omega
  have hS_union : S = G₀ ∪ (E₀ ∪ E₁) := by
    ext n; constructor
    · intro hnS
      have hpos : 1 ≤ (fibFin (parent ⟨n, hnS⟩)).card :=
        Finset.card_pos.mpr ⟨⟨n, hnS⟩, (hmem_fib _ _).mpr rfl⟩
      by_cases h1 : (fibFin (parent ⟨n, hnS⟩)).card = 1
      · exact Or.inl ⟨hnS, h1⟩
      · right
        have h2 : 2 ≤ (fibFin (parent ⟨n, hnS⟩)).card := by omega
        rcases Nat.mod_two_eq_zero_or_one (idxOf ⟨n, hnS⟩).1 with h0 | h1'
        · exact Or.inl ⟨hnS, h2, h0⟩
        · exact Or.inr ⟨hnS, h2, h1'⟩
    · rintro (h | h | h)
      · exact hG₀S h
      · exact hE₀S h
      · exact hE₁S h
  -- Step 5: Construct ≤2-to-1 pairing `π₀ : E₀ → E₁` and injective pairing `π₁ : E₁ → E₀`.
  let pairIdx₀ : ∀ (m : ℕ), 2 ≤ m → Fin m → Fin m := fun m hm i ↦
    if h : i.1 + 1 < m then ⟨i.1 + 1, h⟩ else ⟨1, by omega⟩
  let π₀ : E₀ → E₁ := fun s ↦
    have hsS : s.1 ∈ S := hE₀S s.2
    have hcard2 : 2 ≤ (fibFin (parent ⟨s.1, hsS⟩)).card := s.2.choose_spec.1
    have hmod0 : (idxOf ⟨s.1, hsS⟩).1 % 2 = 0 := s.2.choose_spec.2
    let g := parent ⟨s.1, hsS⟩
    let j := pairIdx₀ (fibFin g).card hcard2 (idxOf ⟨s.1, hsS⟩)
    let t := ofIdx g j
    ⟨t.1.1, t.1.2, by
      have hp := (hidx_ofIdx g j).1
      have hj_eq := (hidx_ofIdx g j).2 hp
      refine ⟨by rw [hp]; exact hcard2, ?_⟩
      rw [hj_eq]
      by_cases h : (idxOf ⟨s.1, hsS⟩).1 + 1 < (fibFin g).card
      · simp only [j, pairIdx₀, h, ↓reduceDIte]; omega
      · simp only [j, pairIdx₀, h, ↓reduceDIte]⟩
  have hπ₀_parent : ∀ s : E₀, parent ⟨(π₀ s).1, hE₁S (π₀ s).2⟩ = parent ⟨s.1, hE₀S s.2⟩ := fun s ↦
    (hidx_ofIdx _ _).1
  have hπ₀_close : ∀ s : E₀, TauCeti.pseudoHyperbolicExpr (z s.1) (z (π₀ s).1) ≤ 2 * r := by
    intro s
    have h1 := TauCeti.pseudoHyperbolicExpr_triangle
      (mem_ball_zero_iff.mp (hz.1 s.1)) (mem_ball_zero_iff.mp (hz.1 (π₀ s).1))
      (mem_ball_zero_iff.mp (hz.1 (parent ⟨s.1, hE₀S s.2⟩).1))
    have hd1 := hparent_dist ⟨s.1, hE₀S s.2⟩
    have hd2 := hparent_dist ⟨(π₀ s).1, hE₁S (π₀ s).2⟩
    rw [hπ₀_parent s, TauCeti.pseudoHyperbolicExpr_comm] at hd2
    linarith
  have hπ₀_2to1 : ∀ a₁ a₂ a₃ : E₀, π₀ a₁ = π₀ a₂ → π₀ a₂ = π₀ a₃ →
      a₁ = a₂ ∨ a₁ = a₃ ∨ a₂ = a₃ := by
    intro a₁ a₂ a₃ h12 h23
    have hp12 : parent ⟨a₁.1, hE₀S a₁.2⟩ = parent ⟨a₂.1, hE₀S a₂.2⟩ := by
      rw [← hπ₀_parent a₁, ← hπ₀_parent a₂, h12]
    have hp23 : parent ⟨a₂.1, hE₀S a₂.2⟩ = parent ⟨a₃.1, hE₀S a₃.2⟩ := by
      rw [← hπ₀_parent a₂, ← hπ₀_parent a₃, h23]
    set g := parent ⟨a₁.1, hE₀S a₁.2⟩
    have hj_eq : ∀ a : E₀, (ha : parent ⟨a.1, hE₀S a.2⟩ = g) →
        (idxOf ⟨(π₀ a).1, hE₁S (π₀ a).2⟩).1 =
          if (idxOf ⟨a.1, hE₀S a.2⟩).1 + 1 < (fibFin g).card then
            (idxOf ⟨a.1, hE₀S a.2⟩).1 + 1
          else 1 := by
      intro a ha
      have hspec := (hidx_ofIdx (parent ⟨a.1, hE₀S a.2⟩)
        (pairIdx₀ (fibFin (parent ⟨a.1, hE₀S a.2⟩)).card a.2.choose_spec.1
          (idxOf ⟨a.1, hE₀S a.2⟩)))
      have hval := hspec.2 hspec.1
      change (idxOf ⟨(π₀ a).1, hE₁S (π₀ a).2⟩).1 = _ at hval
      rw [hval]
      dsimp only [pairIdx₀]
      have hc : (fibFin (parent ⟨a.1, hE₀S a.2⟩)).card = (fibFin g).card :=
        congrArg (fun x ↦ (fibFin x).card) ha
      split_ifs with h1 h2 h2
      · rfl
      · omega
      · omega
      · rfl
    have he1 : (idxOf ⟨(π₀ a₁).1, hE₁S (π₀ a₁).2⟩).1 = (idxOf ⟨(π₀ a₂).1, hE₁S (π₀ a₂).2⟩).1 := by
      rw [h12]
    have he2 : (idxOf ⟨(π₀ a₂).1, hE₁S (π₀ a₂).2⟩).1 = (idxOf ⟨(π₀ a₃).1, hE₁S (π₀ a₃).2⟩).1 := by
      rw [h23]
    rw [hj_eq a₁ rfl, hj_eq a₂ hp12.symm] at he1
    rw [hj_eq a₂ hp12.symm, hj_eq a₃ (hp12.trans hp23).symm] at he2
    have hlt1 : (idxOf ⟨a₁.1, hE₀S a₁.2⟩).1 < (fibFin g).card := (idxOf ⟨a₁.1, hE₀S a₁.2⟩).2
    have hlt2 : (idxOf ⟨a₂.1, hE₀S a₂.2⟩).1 < (fibFin g).card := by
      have h1 := (idxOf ⟨a₂.1, hE₀S a₂.2⟩).2
      have hc : (fibFin (parent ⟨a₂.1, hE₀S a₂.2⟩)).card = (fibFin g).card :=
        congrArg (fun x ↦ (fibFin x).card) hp12.symm
      omega
    have hlt3 : (idxOf ⟨a₃.1, hE₀S a₃.2⟩).1 < (fibFin g).card := by
      have h1 := (idxOf ⟨a₃.1, hE₀S a₃.2⟩).2
      have hc : (fibFin (parent ⟨a₃.1, hE₀S a₃.2⟩)).card = (fibFin g).card :=
        congrArg (fun x ↦ (fibFin x).card) (hp12.trans hp23).symm
      omega
    have hidx_inj : ∀ a b : E₀, parent ⟨a.1, hE₀S a.2⟩ = parent ⟨b.1, hE₀S b.2⟩ →
        (idxOf ⟨a.1, hE₀S a.2⟩).1 = (idxOf ⟨b.1, hE₀S b.2⟩).1 → a = b := by
      intro a b hpab hiab
      apply Subtype.ext
      have hfin : ∀ (g₁ g₂ : G) (_ : g₁ = g₂) (x : fibFin g₁) (y : fibFin g₂),
          ((fibEquiv g₁).symm x).1 = ((fibEquiv g₂).symm y).1 → x.1 = y.1 := by
        rintro _ _ rfl x y hxy
        exact congrArg Subtype.val ((fibEquiv _).symm.injective (Fin.ext hxy))
      have hS_eq := hfin _ _ hpab ⟨⟨a.1, hE₀S a.2⟩, (hmem_fib _ _).mpr rfl⟩
        ⟨⟨b.1, hE₀S b.2⟩, (hmem_fib _ _).mpr rfl⟩ hiab
      exact congrArg (Subtype.val : S → ℕ) hS_eq
    have hcases : (idxOf ⟨a₁.1, hE₀S a₁.2⟩).1 = (idxOf ⟨a₂.1, hE₀S a₂.2⟩).1 ∨
        (idxOf ⟨a₁.1, hE₀S a₁.2⟩).1 = (idxOf ⟨a₃.1, hE₀S a₃.2⟩).1 ∨
        (idxOf ⟨a₂.1, hE₀S a₂.2⟩).1 = (idxOf ⟨a₃.1, hE₀S a₃.2⟩).1 := by
      split_ifs at he1 he2 <;> omega
    rcases hcases with h | h | h
    · exact Or.inl (hidx_inj a₁ a₂ hp12 h)
    · exact Or.inr (Or.inl (hidx_inj a₁ a₃ (hp12.trans hp23) h))
    · exact Or.inr (Or.inr (hidx_inj a₂ a₃ hp23 h))
  let π₁ : E₁ → E₀ := fun s ↦
    have hsS : s.1 ∈ S := hE₁S s.2
    have hcard2 : 2 ≤ (fibFin (parent ⟨s.1, hsS⟩)).card := s.2.choose_spec.1
    have hmod1 : (idxOf ⟨s.1, hsS⟩).1 % 2 = 1 := s.2.choose_spec.2
    let g := parent ⟨s.1, hsS⟩
    let j : Fin (fibFin g).card := ⟨(idxOf ⟨s.1, hsS⟩).1 - 1, by
      have hlt : (idxOf ⟨s.1, hsS⟩).1 < (fibFin g).card := (idxOf ⟨s.1, hsS⟩).2
      omega⟩
    let t := ofIdx g j
    ⟨t.1.1, t.1.2, by
      have hp := (hidx_ofIdx g j).1
      have hj_eq := (hidx_ofIdx g j).2 hp
      refine ⟨by rw [hp]; exact hcard2, ?_⟩
      rw [hj_eq]
      dsimp only [j]
      omega⟩
  have hπ₁_parent : ∀ s : E₁, parent ⟨(π₁ s).1, hE₀S (π₁ s).2⟩ = parent ⟨s.1, hE₁S s.2⟩ := fun s ↦
    (hidx_ofIdx _ _).1
  have hπ₁_close : ∀ s : E₁, TauCeti.pseudoHyperbolicExpr (z s.1) (z (π₁ s).1) ≤ 2 * r := by
    intro s
    have h1 := TauCeti.pseudoHyperbolicExpr_triangle
      (mem_ball_zero_iff.mp (hz.1 s.1)) (mem_ball_zero_iff.mp (hz.1 (π₁ s).1))
      (mem_ball_zero_iff.mp (hz.1 (parent ⟨s.1, hE₁S s.2⟩).1))
    have hd1 := hparent_dist ⟨s.1, hE₁S s.2⟩
    have hd2 := hparent_dist ⟨(π₁ s).1, hE₀S (π₁ s).2⟩
    rw [hπ₁_parent s, TauCeti.pseudoHyperbolicExpr_comm] at hd2
    linarith
  have hπ₁_2to1 : ∀ a₁ a₂ a₃ : E₁, π₁ a₁ = π₁ a₂ → π₁ a₂ = π₁ a₃ →
      a₁ = a₂ ∨ a₁ = a₃ ∨ a₂ = a₃ := by
    intro a₁ a₂ _ h12 _
    left
    have hp12 : parent ⟨a₁.1, hE₁S a₁.2⟩ = parent ⟨a₂.1, hE₁S a₂.2⟩ := by
      rw [← hπ₁_parent a₁, ← hπ₁_parent a₂, h12]
    have hval1 := (hidx_ofIdx (parent ⟨a₁.1, hE₁S a₁.2⟩)
      ⟨(idxOf ⟨a₁.1, hE₁S a₁.2⟩).1 - 1, by have := (idxOf ⟨a₁.1, hE₁S a₁.2⟩).2; omega⟩)
    have hval2 := (hidx_ofIdx (parent ⟨a₂.1, hE₁S a₂.2⟩)
      ⟨(idxOf ⟨a₂.1, hE₁S a₂.2⟩).1 - 1, by have := (idxOf ⟨a₂.1, hE₁S a₂.2⟩).2; omega⟩)
    have he1 : (idxOf ⟨(π₁ a₁).1, hE₀S (π₁ a₁).2⟩).1 = (idxOf ⟨a₁.1, hE₁S a₁.2⟩).1 - 1 :=
      hval1.2 hval1.1
    have he2 : (idxOf ⟨(π₁ a₂).1, hE₀S (π₁ a₂).2⟩).1 = (idxOf ⟨a₂.1, hE₁S a₂.2⟩).1 - 1 :=
      hval2.2 hval2.1
    have hsub_eq : (idxOf ⟨a₁.1, hE₁S a₁.2⟩).1 - 1 = (idxOf ⟨a₂.1, hE₁S a₂.2⟩).1 - 1 := by
      rw [← he1, ← he2, h12]
    have hm1 := a₁.2.choose_spec.2
    have hm2 := a₂.2.choose_spec.2
    have hi_eq : (idxOf ⟨a₁.1, hE₁S a₁.2⟩).1 = (idxOf ⟨a₂.1, hE₁S a₂.2⟩).1 := by omega
    apply Subtype.ext
    have hfin : ∀ (g₁ g₂ : G) (_ : g₁ = g₂) (x : fibFin g₁) (y : fibFin g₂),
        ((fibEquiv g₁).symm x).1 = ((fibEquiv g₂).symm y).1 → x.1 = y.1 := by
      rintro _ _ rfl x y hxy
      exact congrArg Subtype.val ((fibEquiv _).symm.injective (Fin.ext hxy))
    exact congrArg (Subtype.val : S → ℕ) (hfin _ _ hp12 ⟨⟨a₁.1, hE₁S a₁.2⟩, (hmem_fib _ _).mpr rfl⟩
      ⟨⟨a₂.1, hE₁S a₂.2⟩, (hmem_fib _ _).mpr rfl⟩ hi_eq)
  -- Step 6: Neither `E₀` nor `E₁` can vanish at `φ`, hence `G₀` must vanish at `φ`.
  have hE₀_ne : φ (blaschkeSubProd 1 hz E₀) ≠ 0 :=
    not_vanish_of_paired_subset hz hδ₀_pos hδ₀_le1 hgap hirr hE₀S hE₁S hE₀E₁ π₀ hπ₀_close hπ₀_2to1
  have hE₁_ne : φ (blaschkeSubProd 1 hz E₁) ≠ 0 :=
    not_vanish_of_paired_subset hz hδ₀_pos hδ₀_le1 hgap hirr hE₁S hE₀S hE₀E₁.symm π₁ hπ₁_close
      hπ₁_2to1
  have hG₀_van : φ (blaschkeSubProd 1 hz G₀) = 0 := by
    have hprod : blaschkeSubProd 1 hz S =
        blaschkeSubProd 1 hz G₀ * (blaschkeSubProd 1 hz E₀ * blaschkeSubProd 1 hz E₁) := by
      conv_lhs => rw [hS_union]
      rw [blaschkeSubProd_union_disjoint 1 hz (Disjoint.union_right hG₀E₀ hG₀E₁),
        blaschkeSubProd_union_disjoint 1 hz hE₀E₁]
    rw [hprod, map_mul, map_mul] at hφS
    exact (mul_eq_zero.mp hφS).resolve_right (mul_ne_zero hE₀_ne hE₁_ne)
  exact ⟨G₀, hG₀S, hG₀_van, fun i hi j hj hij ↦ hGsep i (hG₀_sub_G hi) j (hG₀_sub_G hj) hij⟩

private lemma tsum_subtype_le_of_subset {ι : Type*} {f : ι → ℝ} (hf_nn : ∀ i, 0 ≤ f i)
    (hf_sum : Summable f) {A B : Set ι} (hAB : A ⊆ B) :
    (∑' j : A, f j.1) ≤ ∑' j : B, f j.1 := by
  classical
  refine (hf_sum.subtype (· ∈ A)).tsum_le_of_sum_le fun s ↦ ?_
  let emb : A ↪ B :=
    ⟨fun x ↦ ⟨x.1, hAB x.2⟩, fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  calc ∑ j ∈ s, f j.1
      = ∑ j ∈ s.map emb, f j.1 := (Finset.sum_map s emb fun x : B ↦ f x.1).symm
    _ ≤ ∑' j : B, f j.1 := (hf_sum.subtype (· ∈ B)).sum_le_tsum (s.map emb) fun j _ ↦ hf_nn j.1

private lemma exists_interpolating_vanishing_of_discrepancy_pair
    {φ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))}
    {z : ℕ → ℂ} (hz : IsBlaschkeSeq z) {A₁ A₂ : Set ℕ} {r δ₀ C : ℝ}
    (hr_pos : 0 < r) (hr_le_4 : r ≤ 1 / 4) (hδ₀_pos : 0 < δ₀) (hδ₀_le1 : δ₀ ≤ 1)
    (hC_nn : 0 ≤ C)
    (hA₁sep : ∀ i ∈ A₁, ∀ j ∈ A₁, i ≠ j → r ≤ TauCeti.pseudoHyperbolicExpr (z i) (z j))
    (hφA₁ : φ (blaschkeSubProd 1 hz A₁) = 0)
    (hA₂_ge : δ₀ ≤ ‖φ (blaschkeSubProd 1 hz A₂)‖)
    (hdiscA : ∀ w ∈ ball (0 : ℂ) 1,
      (∑' j : A₁, (1 - TauCeti.pseudoHyperbolicExpr w (z j.1) ^ 2)) ≤
        (∑' j : A₂, (1 - TauCeti.pseudoHyperbolicExpr w (z j.1) ^ 2)) + C) :
    ∃ b : HInftyBanachAlg (ball (0 : ℂ) 1),
      IsInterpolatingBlaschkeElement b ∧ (∃ w₀ : ball (0 : ℂ) 1, b.1 w₀ = 0) ∧ φ b = 0 := by
  classical
  set M₁ : ℝ := 2 * Real.log (2 / δ₀) + C
  have hM₁_nn : 0 ≤ M₁ := by
    have hlog_nn : 0 ≤ Real.log (2 / δ₀) :=
      Real.log_nonneg (by rw [one_le_div hδ₀_pos]; linarith)
    dsimp only [M₁]; linarith
  obtain ⟨A_int, hA_int_eq⟩ : ∃ S : Set ℕ, S = {k ∈ A₁ |
      (∑' j : ↑(A₁ \ {k}), (1 - TauCeti.pseudoHyperbolicExpr (z k) (z j.1) ^ 2)) ≤ 3 * M₁} :=
    ⟨_, rfl⟩
  have hmem_Aint : ∀ k, k ∈ A_int ↔ k ∈ A₁ ∧
      (∑' j : ↑(A₁ \ {k}), (1 - TauCeti.pseudoHyperbolicExpr (z k) (z j.1) ^ 2)) ≤ 3 * M₁ := by
    intro k; rw [hA_int_eq]; rfl
  have hAint_sub : A_int ⊆ A₁ := fun k hk ↦ ((hmem_Aint k).mp hk).1
  have hAint_unif : IsUniformlySeparatedSeq (fun j : A_int ↦ z j.1) := by
    refine ⟨fun j ↦ hz.1 j.1, Real.exp (-(3 * M₁ / (2 * r ^ 2))), Real.exp_pos _, fun k ↦ ?_⟩
    have hf_nn : ∀ n : ℕ, 0 ≤ 1 - TauCeti.pseudoHyperbolicExpr (z k.1) (z n) ^ 2 := fun n ↦ by
      have hlt := TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
        (mem_ball_zero_iff.mp (hz.1 k.1)) (mem_ball_zero_iff.mp (hz.1 n))
      nlinarith [TauCeti.pseudoHyperbolicExpr_nonneg (z k.1) (z n)]
    have hf_sum : Summable (fun n : ℕ ↦ 1 - TauCeti.pseudoHyperbolicExpr (z k.1) (z n) ^ 2) :=
      summable_one_sub_pseudoHyperbolicExpr_sq hz (hz.1 k.1)
    have hsum_k : Summable (fun j : {j : A_int // j ≠ k} ↦
        1 - TauCeti.pseudoHyperbolicExpr (z k.1) (z j.1.1) ^ 2) :=
      hf_sum.comp_injective
        (show Function.Injective (fun j : {j : A_int // j ≠ k} ↦ j.1.1) from
          fun _ _ h ↦ Subtype.ext (Subtype.ext h))
    have hsum_big : Summable (fun j : ↑(A₁ \ {k.1}) ↦
        1 - TauCeti.pseudoHyperbolicExpr (z k.1) (z j.1) ^ 2) :=
      hf_sum.subtype (· ∈ A₁ \ {k.1})
    have hsum_le : (∑' j : {j : A_int // j ≠ k},
        (1 - TauCeti.pseudoHyperbolicExpr (z k.1) (z j.1.1) ^ 2)) ≤ 3 * M₁ := by
      let emb : {j : A_int // j ≠ k} ↪ ↑(A₁ \ {k.1}) :=
        ⟨fun j ↦ ⟨j.1.1, hAint_sub j.1.2, fun h ↦ j.2 (Subtype.ext h)⟩,
          fun _ _ hab ↦ Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hab))⟩
      have hle_big : (∑' j : {j : A_int // j ≠ k},
            (1 - TauCeti.pseudoHyperbolicExpr (z k.1) (z j.1.1) ^ 2)) ≤
          ∑' j : ↑(A₁ \ {k.1}), (1 - TauCeti.pseudoHyperbolicExpr (z k.1) (z j.1) ^ 2) := by
        refine hsum_k.tsum_le_of_sum_le fun s ↦ ?_
        calc ∑ j ∈ s, (1 - TauCeti.pseudoHyperbolicExpr (z k.1) (z j.1.1) ^ 2)
            = ∑ j ∈ s.map emb, (1 - TauCeti.pseudoHyperbolicExpr (z k.1) (z j.1) ^ 2) :=
              (Finset.sum_map s emb fun x : ↑(A₁ \ {k.1}) ↦
                1 - TauCeti.pseudoHyperbolicExpr (z k.1) (z x.1) ^ 2).symm
          _ ≤ ∑' j : ↑(A₁ \ {k.1}), (1 - TauCeti.pseudoHyperbolicExpr (z k.1) (z j.1) ^ 2) :=
              hsum_big.sum_le_tsum (s.map emb) fun j _ ↦ hf_nn j.1
      exact hle_big.trans ((hmem_Aint k.1).mp k.2).2
    have hsep_k : ∀ j : {j : A_int // j ≠ k},
        r ≤ TauCeti.pseudoHyperbolicExpr (z k.1) (z j.1.1) := fun j ↦
      hA₁sep k.1 (hAint_sub k.2) j.1.1 (hAint_sub j.1.2)
        (fun h ↦ j.2 (Subtype.ext h.symm))
    have hprod := @exp_le_tprod_pseudoHyperbolicExpr_of_tsum_le
      {j : A_int // j ≠ k} (fun j ↦ z j.1.1) (z k.1) r (3 * M₁)
      (mem_ball_zero_iff.mp (hz.1 k.1)) (fun j ↦ mem_ball_zero_iff.mp (hz.1 j.1.1))
      hr_pos hsep_k hsum_k hsum_le
    have hcomm : (fun j : {j : A_int // j ≠ k} ↦
          TauCeti.pseudoHyperbolicExpr (z j.1.1) (z k.1)) =
        (fun j : {j : A_int // j ≠ k} ↦
          TauCeti.pseudoHyperbolicExpr (z k.1) (z j.1.1)) := by
      ext j; exact TauCeti.pseudoHyperbolicExpr_comm _ _
    rw [hcomm]
    exact hprod
  have hφAint : φ (blaschkeSubProd 1 hz A_int) = 0 := by
    by_contra hne_int
    let A_bad : Set ℕ := A₁ \ A_int
    have hA₁_split : blaschkeSubProd 1 hz A₁ =
        blaschkeSubProd 1 hz A_int * blaschkeSubProd 1 hz A_bad := by
      conv_lhs => rw [← Set.union_sdiff_cancel hAint_sub]
      exact blaschkeSubProd_union_disjoint 1 hz disjoint_sdiff_self_right
    have hφBad : φ (blaschkeSubProd 1 hz A_bad) = 0 := by
      rw [hA₁_split, map_mul] at hφA₁
      exact (mul_eq_zero.mp hφA₁).resolve_left hne_int
    obtain ⟨U, hU⟩ := exists_ultrafilter_evalCharacter_tendsto φ
    have hA₂_ev : ∀ᶠ w : ball (0 : ℂ) 1 in (U : Filter (ball (0 : ℂ) 1)),
        δ₀ / 2 < ‖(blaschkeSubProd 1 hz A₂).1 w‖ := by
      have ht : Tendsto (fun w : ball (0 : ℂ) 1 ↦ ‖(blaschkeSubProd 1 hz A₂).1 w‖)
          (U : Filter (ball (0 : ℂ) 1)) (𝓝 ‖φ (blaschkeSubProd 1 hz A₂)‖) :=
        continuous_norm.continuousAt.tendsto.comp
          (((WeakDual.eval_continuous (blaschkeSubProd 1 hz A₂)).comp
            continuous_subtype_val).continuousAt.tendsto.comp hU)
      exact ht.eventually (lt_mem_nhds (by linarith))
    have hBad_ev : ∀ᶠ w : ball (0 : ℂ) 1 in (U : Filter (ball (0 : ℂ) 1)),
        ‖(blaschkeSubProd 1 hz A_bad).1 w‖ < Real.exp (-(M₁ / (2 * r ^ 2))) := by
      have ht : Tendsto (fun w : ball (0 : ℂ) 1 ↦ ‖(blaschkeSubProd 1 hz A_bad).1 w‖)
          (U : Filter (ball (0 : ℂ) 1)) (𝓝 ‖φ (blaschkeSubProd 1 hz A_bad)‖) :=
        continuous_norm.continuousAt.tendsto.comp
          (((WeakDual.eval_continuous (blaschkeSubProd 1 hz A_bad)).comp
            continuous_subtype_val).continuousAt.tendsto.comp hU)
      rw [hφBad, norm_zero] at ht
      exact ht.eventually (gt_mem_nhds (Real.exp_pos _))
    obtain ⟨w, hwA₂, hwBad⟩ := (hA₂_ev.and hBad_ev).exists
    have hw1 : ‖w.1‖ < 1 := mem_ball_zero_iff.mp w.2
    have hwA₂_ne : (blaschkeSubProd 1 hz A₂).1 w ≠ 0 :=
      norm_pos_iff.mp ((by positivity : (0 : ℝ) < δ₀ / 2).trans hwA₂)
    have hsumA₂_le : (∑' j : A₂, (1 - TauCeti.pseudoHyperbolicExpr w.1 (z j.1) ^ 2)) ≤
        2 * Real.log (2 / δ₀) := by
      have h1 : (∑' j : A₂, (1 - TauCeti.pseudoHyperbolicExpr w.1 (z j.1) ^ 2)) ≤
          2 * Real.log (1 / ‖(blaschkeSubProd 1 hz A₂).1 w‖) :=
        tsum_one_sub_pseudoHyperbolicExpr_sq_le_two_mul_log 1 (hz.subtype A₂) hwA₂_ne
      have hlog : Real.log (1 / ‖(blaschkeSubProd 1 hz A₂).1 w‖) ≤ Real.log (2 / δ₀) :=
        Real.log_le_log (div_pos one_pos (norm_pos_iff.mpr hwA₂_ne))
          (by rw [div_le_div_iff₀ (norm_pos_iff.mpr hwA₂_ne) hδ₀_pos]; linarith)
      linarith
    have hsumA₁_le : (∑' j : A₁, (1 - TauCeti.pseudoHyperbolicExpr w.1 (z j.1) ^ 2)) ≤ M₁ := by
      have hd := hdiscA w.1 w.2
      dsimp only [M₁]; linarith
    have hsumBad_le : (∑' j : A_bad, (1 - TauCeti.pseudoHyperbolicExpr w.1 (z j.1) ^ 2)) ≤ M₁ :=
      (tsum_subtype_le_of_subset
        (fun j ↦ by
          have hlt := TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hw1
            (mem_ball_zero_iff.mp (hz.1 j))
          nlinarith [TauCeti.pseudoHyperbolicExpr_nonneg w.1 (z j)])
        (summable_one_sub_pseudoHyperbolicExpr_sq hz w.2) Set.sdiff_subset).trans hsumA₁_le
    have hex_k : ∃ k : A_bad, TauCeti.pseudoHyperbolicExpr w.1 (z k.1) < r := by
      by_contra hfar
      have hall : ∀ k : A_bad, r ≤ TauCeti.pseudoHyperbolicExpr w.1 (z k.1) := fun k ↦
        not_lt.mp fun hlt ↦ hfar ⟨k, hlt⟩
      have hlb : Real.exp (-(M₁ / (2 * r ^ 2))) ≤ ‖(blaschkeSubProd 1 hz A_bad).1 w‖ :=
        exp_le_norm_blaschkeSeqHInfty_of_tsum_le 1 (hz.subtype A_bad) hr_pos hall hsumBad_le
      linarith
    obtain ⟨k, hk_close⟩ := hex_k
    have hfac3 : (1 + r) / (1 - r) ≤ 3 := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - r)]; linarith
    have hsum_k_le : (∑' j : ↑(A₁ \ {k.1}),
        (1 - TauCeti.pseudoHyperbolicExpr (z k.1) (z j.1) ^ 2)) ≤ 3 * M₁ := by
      have hsum_lhs := summable_one_sub_pseudoHyperbolicExpr_sq (hz.subtype (A₁ \ {k.1})) (hz.1 k.1)
      have hsum_rhs := summable_one_sub_pseudoHyperbolicExpr_sq (hz.subtype (A₁ \ {k.1})) w.2
      have hpt : ∀ j : ↑(A₁ \ {k.1}),
          1 - TauCeti.pseudoHyperbolicExpr (z k.1) (z j.1) ^ 2 ≤
            3 * (1 - TauCeti.pseudoHyperbolicExpr w.1 (z j.1) ^ 2) := fun j ↦ by
        have h1 := one_sub_pseudoHyperbolicExpr_sq_le_mul (mem_ball_zero_iff.mp (hz.1 j.1))
          hw1 (mem_ball_zero_iff.mp (hz.1 k.1)) (by linarith : r < 1) hk_close.le
        rw [TauCeti.pseudoHyperbolicExpr_comm (z j.1) (z k.1),
          TauCeti.pseudoHyperbolicExpr_comm (z j.1) w.1] at h1
        have hnn : 0 ≤ 1 - TauCeti.pseudoHyperbolicExpr w.1 (z j.1) ^ 2 := by
          have hlt := TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hw1
            (mem_ball_zero_iff.mp (hz.1 j.1))
          nlinarith [TauCeti.pseudoHyperbolicExpr_nonneg w.1 (z j.1)]
        exact h1.trans (mul_le_mul_of_nonneg_right hfac3 hnn)
      have hle1 : (∑' j : ↑(A₁ \ {k.1}),
            (1 - TauCeti.pseudoHyperbolicExpr (z k.1) (z j.1) ^ 2)) ≤
          3 * ∑' j : ↑(A₁ \ {k.1}), (1 - TauCeti.pseudoHyperbolicExpr w.1 (z j.1) ^ 2) := by
        rw [← tsum_mul_left]
        exact hsum_lhs.tsum_le_tsum hpt (hsum_rhs.mul_left 3)
      have hle2 : (∑' j : ↑(A₁ \ {k.1}), (1 - TauCeti.pseudoHyperbolicExpr w.1 (z j.1) ^ 2)) ≤
          ∑' j : A₁, (1 - TauCeti.pseudoHyperbolicExpr w.1 (z j.1) ^ 2) :=
        tsum_subtype_le_of_subset
          (fun j ↦ by
            have hlt := TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hw1
              (mem_ball_zero_iff.mp (hz.1 j))
            nlinarith [TauCeti.pseudoHyperbolicExpr_nonneg w.1 (z j)])
          (summable_one_sub_pseudoHyperbolicExpr_sq hz w.2) Set.sdiff_subset
      linarith
    exact k.2.2 ((hmem_Aint k.1).mpr ⟨k.2.1, hsum_k_le⟩)
  have hAint_nonempty : A_int.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, blaschkeSubProd_empty, AlgHomClass.commutes,
      Algebra.algebraMap_self, RingHom.id_apply, Circle.coe_one] at hφAint
    exact one_ne_zero hφAint
  obtain ⟨k₀, hk₀⟩ := hAint_nonempty
  refine ⟨blaschkeSubProd 1 hz A_int,
    isInterpolatingBlaschkeElement_blaschkeSeqHInfty 1 hAint_unif,
    ⟨⟨z k₀, hz.1 k₀⟩, ?_⟩, hφAint⟩
  exact (coe_blaschkeSeqHInfty_eq_zero_iff 1 (hz.subtype A_int) ⟨z k₀, hz.1 k₀⟩).mpr
    ⟨⟨k₀, hk₀⟩, rfl⟩

/-- **Hoffman's Interpolating Blaschke Characterization of Non-Trivial Gleason Parts**:
every character $\varphi \notin X_{\mathrm{triv}}$ lies in the zero set of a non-constant
interpolating Blaschke product $b$ (with at least one interior zero in $B(0, 1)$). -/
theorem exists_interpolatingBlaschkeElement_apply_eq_zero
    {φ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))}
    (hφ : φ ∉ trivialGleasonLocus) :
    ∃ b : HInftyBanachAlg (ball (0 : ℂ) 1),
      IsInterpolatingBlaschkeElement b ∧ (∃ w₀ : ball (0 : ℂ) 1, b.1 w₀ = 0) ∧ φ b = 0 := by
  rcases exists_singleton_or_blaschkeSeq_of_notMem_trivialGleasonLocus hφ with hsing |
    ⟨ψ, z, hz, hpart, hφ_univ, hψ_univ⟩
  · exact hsing
  obtain ⟨S, hφS, hirr⟩ := exists_irreducible_vanishing_subset hpart hz hφ_univ hψ_univ
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le1, hgap⟩ := exists_gap_of_irreducible_vanishing hz hirr
  obtain ⟨G₀, hG₀S, hφG₀, hG₀sep⟩ :=
    exists_separated_vanishing_subset hz hδ₀_pos hδ₀_le1 hφS hgap hirr
  set r : ℝ := min (δ₀ / 8) (1 / 4)
  have hr_pos : 0 < r := lt_min (by positivity) (by norm_num)
  have hr_le_4 : r ≤ 1 / 4 := min_le_right _ _
  -- Apply dyadic discrepancy splitting to `z|_{G₀}`.
  obtain ⟨I₁, I₂, C, hI_union, hI_disj, hC_nn, hdisc⟩ :=
    exists_discrepancy_split_of_separated hr_pos (by linarith : r ≤ 1 / 2) (hz.subtype G₀)
      (fun i j hij ↦ hG₀sep i.1 i.2 j.1 j.2 fun heq ↦ hij (Subtype.ext heq))
  let B₁ : Set ℕ := Subtype.val '' I₁
  let B₂ : Set ℕ := Subtype.val '' I₂
  have hB₁_sub : B₁ ⊆ G₀ := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hB₂_sub : B₂ ⊆ G₀ := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hB_union : B₁ ∪ B₂ = G₀ := by
    ext n; constructor
    · rintro (h | h)
      · exact hB₁_sub h
      · exact hB₂_sub h
    · intro hn
      have : (⟨n, hn⟩ : G₀) ∈ I₁ ∪ I₂ := hI_union.symm ▸ Set.mem_univ _
      rcases this with h1 | h2
      · exact Or.inl ⟨⟨n, hn⟩, h1, rfl⟩
      · exact Or.inr ⟨⟨n, hn⟩, h2, rfl⟩
  have hB_disj : Disjoint B₁ B₂ := Set.disjoint_left.mpr fun n ⟨x, hx1, hx⟩ ⟨y, hy2, hy⟩ ↦ by
    have hxy : x = y := Subtype.ext (hx.trans hy.symm)
    exact Set.disjoint_left.mp hI_disj hx1 (hxy ▸ hy2)
  have htsum_push : ∀ (I : Set G₀) (w : ℂ),
      (∑' j : ↑(Subtype.val '' I), (1 - TauCeti.pseudoHyperbolicExpr w (z j.1) ^ 2)) =
        ∑' j : I, (1 - TauCeti.pseudoHyperbolicExpr w (z j.1.1) ^ 2) := fun I w ↦ by
    have hkG : ∀ k : ↑(Subtype.val '' I), k.1 ∈ G₀ := fun k ↦ by
      rcases k.2 with ⟨x, _, hxk⟩; exact hxk ▸ x.2
    let eqv : I ≃ ↑(Subtype.val '' I) :=
      { toFun := fun j ↦ ⟨j.1.1, ⟨j.1, j.2, rfl⟩⟩
        invFun := fun k ↦ ⟨⟨k.1, hkG k⟩, by
          rcases k.2 with ⟨x, hx, hxk⟩
          have hxeq : x = ⟨k.1, hkG k⟩ := Subtype.ext hxk
          exact hxeq ▸ hx⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact (eqv.tsum_eq fun k : ↑(Subtype.val '' I) ↦
      1 - TauCeti.pseudoHyperbolicExpr w (z k.1) ^ 2).symm
  have hB_prod : blaschkeSubProd 1 hz G₀ = blaschkeSubProd 1 hz B₁ * blaschkeSubProd 1 hz B₂ := by
    conv_lhs => rw [← hB_union]
    exact blaschkeSubProd_union_disjoint 1 hz hB_disj
  have hB_zero : φ (blaschkeSubProd 1 hz B₁) = 0 ∨ φ (blaschkeSubProd 1 hz B₂) = 0 := by
    rw [hB_prod, map_mul] at hφG₀
    exact mul_eq_zero.mp hφG₀
  have hA_pair : ∃ A₁ A₂ : Set ℕ, A₁ ⊆ G₀ ∧ A₂ ⊆ G₀ ∧ Disjoint A₁ A₂ ∧
      φ (blaschkeSubProd 1 hz A₁) = 0 ∧ φ (blaschkeSubProd 1 hz A₂) ≠ 0 ∧
      ∀ w ∈ ball (0 : ℂ) 1,
        (∑' j : A₁, (1 - TauCeti.pseudoHyperbolicExpr w (z j.1) ^ 2)) ≤
          (∑' j : A₂, (1 - TauCeti.pseudoHyperbolicExpr w (z j.1) ^ 2)) + C := by
    rcases hB_zero with h1 | h2
    · refine ⟨B₁, B₂, hB₁_sub, hB₂_sub, hB_disj, h1,
        hirr B₁ B₂ (hB₁_sub.trans hG₀S) (hB₂_sub.trans hG₀S) hB_disj h1, fun w hw ↦ ?_⟩
      have hd := hdisc w hw
      rw [← htsum_push I₁ w, ← htsum_push I₂ w] at hd
      linarith [(abs_le.mp hd).2]
    · refine ⟨B₂, B₁, hB₂_sub, hB₁_sub, hB_disj.symm, h2,
        hirr B₂ B₁ (hB₂_sub.trans hG₀S) (hB₁_sub.trans hG₀S) hB_disj.symm h2, fun w hw ↦ ?_⟩
      have hd := hdisc w hw
      rw [← htsum_push I₁ w, ← htsum_push I₂ w] at hd
      linarith [(abs_le.mp hd).1]
  obtain ⟨A₁, A₂, hA₁G, hA₂G, _, hφA₁, hφA₂, hdiscA⟩ := hA_pair
  exact exists_interpolating_vanishing_of_discrepancy_pair hz hr_pos hr_le_4 hδ₀_pos hδ₀_le1 hC_nn
    (fun i hi j hj hij ↦ hG₀sep i (hA₁G hi) j (hA₁G hj) hij)
    hφA₁ (hgap A₂ (hA₂G.trans hG₀S) hφA₂) hdiscA

/-- **Compactness of the trivial Gleason locus** (Hoffman 1967): $X_{\mathrm{triv}}$ is closed,
hence compact, in the Gelfand character space $\mathfrak{M}(H^\infty_b(B(0, 1)))$. -/
theorem isCompact_trivialGleasonLocus_pure : IsCompact trivialGleasonLocus := by
  have hopen : IsOpen trivialGleasonLocusᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro φ hφ
    obtain ⟨b, hb, hzero, hφb⟩ := exists_interpolatingBlaschkeElement_apply_eq_zero hφ
    obtain ⟨η, hη, havoid⟩ :=
      notMem_trivialGleasonLocus_of_norm_lt_of_isInterpolatingBlaschkeElement hb hzero
    let U : Set (characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))) :=
      {χ | ‖χ b‖ < η}
    have hU_open : IsOpen U :=
      isOpen_lt (continuous_norm.comp ((WeakDual.eval_continuous b).comp continuous_subtype_val))
        continuous_const
    have hφU : φ ∈ U := by change ‖φ b‖ < η; rw [hφb, norm_zero]; exact hη
    exact Filter.mem_of_superset (hU_open.mem_nhds hφU) fun χ hχ ↦ havoid χ hχ
  exact (isOpen_compl_iff.mp hopen).isCompact

end FiberHalvingAndDiscrepancy

end Complex
