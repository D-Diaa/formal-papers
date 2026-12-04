module

public import PaperLib.LinearAlgebra.RootSystem.RestrictedRoot.Coefficients
public import PaperLib.LinearAlgebra.RootSystem.Subsystem
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Irreducible
import TauCeti.LinearAlgebra.RootSystem.InvariantForm.Hom
import TauCeti.LinearAlgebra.RootSystem.InvariantForm.SquaredLength
import TauCeti.LinearAlgebra.RootSystem.RootLength

/-!
# Adjoint Simple Roots, Orthogonal Subsystems, and Primitivity of `Θ̄^∨`

This module formalizes parts `(1)` and `(2)`:

* **Adjoint simple roots and orthogonal subsystem `(1)`**:
  `RootPairing.Base.exists_support_pairingIn_highestRoot_eq_one`,
  `RootPairing.Base.highestRoot_ne_neg_tfae`, and
  `RootPairing.Base.stronglyOrthogonal_and_leviComp_of_highestRoot_ne_neg`.
* **Primitivity of `Θ̄^∨` and `2 Θ̄^∨` `(2)`**:
  `RootPairing.Base.exists_support_pairingIn_restrictedRoot_highestRoot_eq_one`,
  `RootPairing.Base.restrictedCoroot_highestRoot_indivisible_coweightLattice`, and
  `RootPairing.Base.two_smul_restrictedCoroot_highestRoot_indivisible_coweightLattice`.
-/

public section

open Function Module Set Submodule
open scoped IsDomain

noncomputable section

namespace RootPairing

namespace Base

/-! ### 1. Adjoint Simple Roots and Orthogonal Subsystem (`Φ^⊥`) -/

section AdjointAndOrthogonal

variable {ι K M N : Type*} [Field K] [CharZero K] [Finite ι] [Nonempty ι]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {P : RootPairing ι K M N} [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
  (b : P.Base)

omit [Finite ι] [Nonempty ι] [P.IsReduced] [P.IsIrreducible] in
private lemma pairingIn_neg_right (i j : ι) :
    let := P.indexNeg
    P.pairingIn ℤ i (-j) = -P.pairingIn ℤ i j := by
  let := P.indexNeg
  apply Int.cast_injective (α := K)
  have hcn : P.coroot (-j) = -P.coroot j := P.flip.root_neg_index j
  simp only [Int.cast_neg, ← Int.coe_castRingHom, ← algebraMap_int_eq, P.algebraMap_pairingIn,
    ← P.root_coroot_eq_pairing, hcn, map_neg]

omit [Finite ι] [Nonempty ι] [P.IsReduced] [P.IsIrreducible] in
private lemma pairingIn_neg_left (i j : ι) :
    let := P.indexNeg
    P.pairingIn ℤ (-i) j = -P.pairingIn ℤ i j := by
  let := P.indexNeg
  apply Int.cast_injective (α := K)
  simp only [Int.cast_neg, ← Int.coe_castRingHom, ← algebraMap_int_eq, P.algebraMap_pairingIn,
    ← P.root_coroot_eq_pairing, P.root_neg_index, map_neg, LinearMap.neg_apply]

/-- **Existence of an adjoint simple root (`thm:restricted-root-primitivity-minimality` (1))**:
when `(P, B)` is not of Cartan type `A₁` (equivalently `2 ≤ b.support.card`), there exists a
simple root `α_adj ∈ b.support` pairing to `1` with `Θ^∨`. -/
theorem exists_support_pairingIn_highestRoot_eq_one (hcard : 2 ≤ b.support.card) :
    ∃ k ∈ b.support, P.pairingIn ℤ k b.highestRoot = 1 := by
  obtain ⟨f, hf_pos, hf_eq⟩ := b.exists_root_highestRoot_eq_sum_nat
  have hht_ge2 : 2 ≤ b.height b.highestRoot := by
    rw [b.height_eq_sum (f := fun k ↦ (f k : ℤ)) (by simpa [natCast_zsmul] using hf_eq)]
    calc (2 : ℤ) ≤ (b.support.card : ℤ) := by exact_mod_cast hcard
      _ = ∑ _ ∈ b.support, (1 : ℤ) := by simp
      _ ≤ ∑ k ∈ b.support, (f k : ℤ) :=
          Finset.sum_le_sum fun k hk ↦ by exact_mod_cast hf_pos k hk
  have hθ_not_supp : b.highestRoot ∉ b.support := fun h ↦ by
    have h1 := b.height_one_of_mem_support h
    omega
  have hsum2 : ∑ k ∈ b.support, (f k : ℤ) * P.pairingIn ℤ k b.highestRoot = 2 := by
    have h2 : P.pairingIn ℤ b.highestRoot b.highestRoot = 2 := P.pairingIn_same ℤ b.highestRoot
    rwa [P.pairingIn_eq_sum_of_root_eq_sum (f := fun k ↦ (f k : ℤ))
      (by simpa [natCast_zsmul] using hf_eq)] at h2
  by_contra! hnot
  have hle0 : ∑ k ∈ b.support, (f k : ℤ) * P.pairingIn ℤ k b.highestRoot ≤ 0 :=
    Finset.sum_nonpos fun k hk ↦ by
      have hne : k ≠ b.highestRoot := fun heq ↦ hθ_not_supp (heq ▸ hk)
      rcases b.pairingIn_highestRoot_right_eq_zero_or_eq_one (b.isPos_of_mem_support hk) hne
          with h0 | h1
      · simp [h0]
      · exact absurd h1 (hnot k hk)
  omega

/-- **Three-way criterion for `σ(Θ) ≠ -Θ` (`thm:restricted-root-primitivity-minimality` (1a))**:
for an adjoint simple root `α_adj ∈ b.support` (`⟨α_adj, Θ^∨⟩ = 1`) and a split normal root
involution `σ` with `Δ₁ ≠ ∅`, `σ(Θ) ≠ -Θ`, `σ(α_adj) = α_adj`, and `⟨α_{σ(Θ)}, Θ^∨⟩ = 0` are
equivalent. -/
theorem highestRoot_ne_neg_tfae {σ : P.Aut}
    (hnorm : P.IsNormalInvolution σ) (hsplit : b.IsSplitInvolution σ)
    (hne : (b.splitSimpleSet σ).Nonempty) {α_adj : ι}
    (hadj_supp : α_adj ∈ b.support) (hadj_pair : P.pairingIn ℤ α_adj b.highestRoot = 1) :
    List.TFAE
      [P.root (σ.indexEquiv b.highestRoot) ≠ -P.root b.highestRoot,
       σ.indexEquiv α_adj = α_adj,
       P.pairingIn ℤ (σ.indexEquiv b.highestRoot) b.highestRoot = 0] := by
  classical
  have hΘ_nf : b.highestRoot ∈ P.nonFixedRoots σ := b.highestRoot_mem_nonFixedRoots hsplit hne
  have hΘ_neg_pos : ¬ b.IsPos (σ.indexEquiv b.highestRoot) :=
    (b.fixedRoots_eq_leviSet_and_not_isPos_of_isSplitInvolution hsplit).2
      b.highestRoot b.isPos_highestRoot hΘ_nf
  have hσΘ_le0 : P.pairingIn ℤ (σ.indexEquiv b.highestRoot) b.highestRoot ≤ 0 := by
    let := P.indexNeg
    have hpos : b.IsPos (-(σ.indexEquiv b.highestRoot)) :=
      (IsPos.neg_iff_not b _).mpr hΘ_neg_pos
    have hnn := b.pairingIn_highestRoot_right_nonneg hpos
    rw [pairingIn_neg_left] at hnn
    omega
  tfae_have 1 → 3 := fun hne_neg ↦ by
    let : Fintype ι := Fintype.ofFinite ι
    let B₀ := P.posRootForm ℤ
    have hmul := B₀.pairingIn_mul_eq_pairingIn_mul_swap (S := ℤ) b.highestRoot
      (σ.indexEquiv b.highestRoot)
    have hpos1 := B₀.rootLength_pos b.highestRoot
    have hpos2 := B₀.rootLength_pos (σ.indexEquiv b.highestRoot)
    rcases P.trichotomy_of_isNormalInvolution hnorm hΘ_nf with ⟨h, _⟩ | ⟨_, h0⟩ | ⟨_, h1⟩
    · exact absurd h hne_neg
    · nlinarith
    · nlinarith
  tfae_have 3 → 1 := fun h0 hneg ↦ by
    let := P.indexNeg
    have hidx : σ.indexEquiv b.highestRoot = -b.highestRoot :=
      P.root.injective (by rw [hneg, P.root_neg_index])
    rw [hidx, pairingIn_neg_left, P.pairingIn_same] at h0
    omega
  tfae_have 2 → 1 := fun hfix hneg ↦ by
    have h1 := Hom.pairingIn_indexEquiv σ.toHom ℤ α_adj b.highestRoot
    rw [hfix] at h1
    let := P.indexNeg
    have hidx : σ.indexEquiv b.highestRoot = -b.highestRoot :=
      P.root.injective (by rw [hneg, P.root_neg_index])
    rw [hidx, pairingIn_neg_right, hadj_pair] at h1
    omega
  tfae_have 1 → 2 := fun hne_neg ↦ by
    have h0 : P.pairingIn ℤ (σ.indexEquiv b.highestRoot) b.highestRoot = 0 :=
      tfae_1_to_3 hne_neg
    by_contra hne_fix
    have hadj_split : α_adj ∈ b.splitSimpleSet σ := b.mem_splitSimpleSet.mpr ⟨hadj_supp, hne_fix⟩
    set σbar := b.satakeDiagramAut σ
    obtain ⟨hbased, -, -⟩ := b.satakeDiagramAut_mem_basedAut hsplit
    obtain ⟨-, hmaps, -⟩ := b.satakeDiagramAut_mapsTo_and_expansion hsplit
    have hbar_split : σbar.indexEquiv α_adj ∈ b.splitSimpleSet σ := hmaps hadj_split
    have hbar_supp : σbar.indexEquiv α_adj ∈ b.support := (b.mem_splitSimpleSet.mp hbar_split).1
    have hbar_Θ : σbar.indexEquiv b.highestRoot = b.highestRoot :=
      b.indexEquiv_highestRoot σbar fun k hk ↦ by
        rw [← Finset.mem_coe, ← b.mem_basedAut_iff.mp hbased]; exact ⟨k, hk, rfl⟩
    have hbar_pair : P.pairingIn ℤ (σbar.indexEquiv α_adj) b.highestRoot = 1 := by
      have h1 := Hom.pairingIn_indexEquiv σbar.toHom ℤ α_adj b.highestRoot
      rw [hbar_Θ] at h1
      exact h1.trans hadj_pair
    let J := b.compactSimpleSubtype σ
    let wL := b.leviLongestElement J
    have hcomm_neg_wL : Commute P.negAut (wL : P.Aut) := P.commute_negAut _
    have hwL_sq : (wL : P.Aut) ^ 2 = 1 := by
      rw [← Subgroup.coe_pow, b.leviLongestElement_sq, Subgroup.coe_one]
    have hrel : P.negAut * σ = (wL : P.Aut) * σbar := by
      symm
      rw [show σbar = b.satakeDiagramAut σ from rfl, b.satakeDiagramAut_def, hcomm_neg_wL.eq,
        ← mul_assoc (wL : P.Aut) ((wL : P.Aut) * P.negAut),
        ← mul_assoc (wL : P.Aut) (wL : P.Aut), ← sq, hwL_sq, one_mul]
    let := P.indexNeg
    have hneg_σΘ : -(σ.indexEquiv b.highestRoot) = P.weylGroupToPerm wL b.highestRoot := by
      have hp : (P.negAut * σ).indexEquiv b.highestRoot =
          ((wL : P.Aut) * σbar).indexEquiv b.highestRoot := by rw [hrel]
      change P.negAut.indexEquiv (σ.indexEquiv b.highestRoot) =
        P.weylGroupToPerm wL (σbar.indexEquiv b.highestRoot) at hp
      rw [P.negAut_indexEquiv_apply] at hp
      change -(σ.indexEquiv b.highestRoot) = P.weylGroupToPerm wL (σbar.indexEquiv b.highestRoot)
        at hp
      rwa [hbar_Θ] at hp
    obtain ⟨f, hf_pos, hf_eq⟩ := b.exists_root_highestRoot_eq_sum_nat
    obtain ⟨g, -, hg_eq⟩ := TauCeti.exists_root_eq_sum_nat_of_mem_posRoots P b
      ((TauCeti.mem_posRoots P b _).mpr ((IsPos.neg_iff_not b _).mpr hΘ_neg_pos))
    have hdiff_levi : P.root (-(σ.indexEquiv b.highestRoot)) - P.root b.highestRoot ∈
        span K (P.root '' b.compactSimpleSet σ) := by
      rw [hneg_σΘ, ← P.weylGroup_apply_root]
      have hwL_mem := b.leviLongestElement_mem_parabolic J
      obtain ⟨ω, hω, hω_eq⟩ :=
        (TauCeti.weylCoxeterSystem P b).exists_wordProd_eq_of_mem_parabolic hwL_mem
      dsimp only [wL]; rw [← hω_eq]
      clear hwL_mem hω_eq
      induction ω with
      | nil => simp
      | cons s ω ih =>
        rw [CoxeterSystem.wordProd_cons, mul_smul]
        set y := (TauCeti.weylCoxeterSystem P b).wordProd ω • P.root b.highestRoot
        have hstep : (TauCeti.weylCoxeterSystem P b).simple s • y - y ∈
            span K (P.root '' b.compactSimpleSet σ) := by
          rw [TauCeti.weylCoxeterSystem_simple]
          change P.reflection s.1 y - y ∈ _
          rw [reflection_apply, sub_sub_cancel_left, ← neg_smul]
          exact Submodule.smul_mem (span K (P.root '' b.compactSimpleSet σ)) _
            (subset_span ⟨s.1, b.mem_compactSimpleSet.mpr
              ⟨s.2, b.mem_compactSimpleSubtype.mp (hω s List.mem_cons_self)⟩, rfl⟩)
        have hadd := Submodule.add_mem (span K (P.root '' b.compactSimpleSet σ)) hstep
          (ih fun k hk ↦ hω k (List.mem_cons_of_mem s hk))
        rwa [sub_add_sub_cancel] at hadd
    have hcoeff_eq : g (σbar.indexEquiv α_adj) = f (σbar.indexEquiv α_adj) := by
      have hsub : ∑ k : b.support, ((g k.1 : K) - (f k.1 : K)) • P.root k.1 ∈
          span K (P.root '' b.compactSimpleSet σ) := by
        have h1 : ∑ k : b.support, ((g k.1 : K) - (f k.1 : K)) • P.root k.1 =
            P.root (-(σ.indexEquiv b.highestRoot)) - P.root b.highestRoot := by
          simp_rw [sub_smul, Finset.sum_sub_distrib, Finset.sum_coe_sort b.support
            (fun k ↦ (g k : K) • P.root k),
            Finset.sum_coe_sort b.support (fun k ↦ (f k : K) • P.root k),
            Nat.cast_smul_eq_nsmul K]
          rw [← hg_eq, ← hf_eq]
        rwa [h1]
      have h0 : (g (σbar.indexEquiv α_adj) : K) - (f (σbar.indexEquiv α_adj) : K) = 0 := by
        have himg : P.root '' b.compactSimpleSet σ =
            (fun k : b.support ↦ P.root k.1) '' b.compactSimpleSubtype σ := by
          ext x
          simp only [mem_image, b.mem_compactSimpleSet, b.mem_compactSimpleSubtype]
          exact ⟨fun ⟨k, ⟨hks, hkf⟩, h⟩ ↦ ⟨⟨k, hks⟩, hkf, h⟩,
            fun ⟨k, hkf, h⟩ ↦ ⟨k.1, ⟨k.2, hkf⟩, h⟩⟩
        rw [himg, Finsupp.mem_span_image_iff_linearCombination] at hsub
        obtain ⟨l, hl_supp, hl_eq⟩ := hsub
        have hsum_lin : Finsupp.linearCombination K (fun k : b.support ↦ P.root k.1)
            ((Finsupp.linearEquivFunOnFinite K K b.support).symm
              fun k ↦ (g k.1 : K) - (f k.1 : K)) =
            ∑ k : b.support, ((g k.1 : K) - (f k.1 : K)) • P.root k.1 := by
          rw [Finsupp.linearCombination_eq_fintype_linearCombination_apply,
            Fintype.linearCombination_apply]
        have hfun := b.linearIndepOn_root (hl_eq.trans hsum_lin.symm)
        have hval := congrArg (fun u : b.support →₀ K ↦ u ⟨σbar.indexEquiv α_adj, hbar_supp⟩) hfun
        have hnot_mem :
            (⟨σbar.indexEquiv α_adj, hbar_supp⟩ : b.support) ∉ l.support := fun hmem ↦
          (b.mem_splitSimpleSet.mp hbar_split).2 (b.mem_compactSimpleSubtype.mp (hl_supp hmem))
        rw [Finsupp.notMem_support_iff.mp hnot_mem] at hval
        simpa [Finsupp.linearEquivFunOnFinite] using hval.symm
      exact Nat.cast_injective (sub_eq_zero.mp h0)
    have hpos_pair : 0 < P.pairingIn ℤ (-(σ.indexEquiv b.highestRoot)) b.highestRoot := by
      rw [P.pairingIn_eq_sum_of_root_eq_sum (f := fun k ↦ (g k : ℤ))
        (by simpa [natCast_zsmul] using hg_eq),
        ← Finset.add_sum_erase _ _ hbar_supp, hcoeff_eq, hbar_pair, mul_one]
      refine add_pos_of_pos_of_nonneg (by exact_mod_cast hf_pos _ hbar_supp)
        (Finset.sum_nonneg fun k hk ↦ mul_nonneg (Nat.cast_nonneg _)
          (b.pairingIn_highestRoot_right_nonneg
            (b.isPos_of_mem_support (Finset.mem_of_mem_erase hk))))
    rw [pairingIn_neg_left, h0, neg_zero] at hpos_pair
    omega
  tfae_finish

omit [Nonempty ι] [P.IsIrreducible] in
private lemma exists_support_mem_sum_nat_connected {s : ι} (hs : b.IsPos s)
    {f : ι → ℕ} (hf : P.root s = ∑ k ∈ b.support, f k • P.root k)
    (S : Set b.support) (hfS : ∀ k : b.support, 0 < f k.1 → k ∈ S) :
    ∃ k₀ : S, 0 < f k₀.1.1 ∧
      ∀ k : S, 0 < f k.1.1 →
        (TauCeti.diagramGraph
          (b.cartanMatrix.submatrix (Subtype.val : S → b.support) Subtype.val)).Reachable
            k₀ k := by
  classical
  have hht : 1 ≤ b.height s := (b.isPos_iff).mp hs
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ b.height s - 1)
  clear hht
  induction n using Nat.strong_induction_on generalizing s f with
  | _ n ih =>
    by_cases hn0 : n = 0
    · have hht1 : b.height s = 1 := by omega
      have hs_supp : s ∈ b.support := (b.height_eq_one_iff).mp hht1
      have hfs_one : ∀ k : b.support, f k.1 = if k.1 = s then 1 else 0 := fun k ↦ by
        have hlin :
            ∑ u : b.support, ((f u.1 : K) - if u.1 = s then 1 else 0) • P.root u.1 = 0 := by
          simp_rw [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul]
          rw [Finset.sum_coe_sort b.support (fun u ↦ (f u : K) • P.root u)]
          simp_rw [Nat.cast_smul_eq_nsmul K]
          rw [← hf, Finset.sum_coe_sort b.support (fun u ↦ if u = s then P.root u else 0),
            Finset.sum_ite_eq']
          simp [hs_supp]
        have hk0 := Fintype.linearIndependent_iff.mp b.linearIndepOn_root _ hlin k
        exact Nat.cast_injective (by simpa using sub_eq_zero.mp hk0)
      have hfs1 : 0 < f s := by rw [hfs_one ⟨s, hs_supp⟩]; simp
      refine ⟨⟨⟨s, hs_supp⟩, hfS ⟨s, hs_supp⟩ hfs1⟩, hfs1, fun k hk ↦ ?_⟩
      rw [hfs_one k.1] at hk
      by_cases hks : k.1.1 = s
      · have : k = ⟨⟨s, hs_supp⟩, hfS ⟨s, hs_supp⟩ hfs1⟩ := Subtype.ext (Subtype.ext hks)
        subst this; exact SimpleGraph.Reachable.refl _
      · simp [hks] at hk
    · have hht2 : 2 ≤ b.height s := by omega
      obtain ⟨r, hr_supp, hr_pos⟩ := hs.exists_mem_support_pos_pairingIn
      have hne_sr : s ≠ r := fun heq ↦ by
        rw [heq, b.height_one_of_mem_support hr_supp] at hht2; omega
      obtain ⟨t, ht⟩ :=
        P.root_sub_root_mem_of_pairingIn_pos ((P.zero_lt_pairingIn_iff' ℤ).mp hr_pos) hne_sr
      have ht_pos : b.IsPos t := by
        rw [b.isPos_iff]; have := b.height_sub ht
        rw [b.height_one_of_mem_support hr_supp] at this; omega
      have hht_t : b.height t - 1 = ↑(n - 1) := by
        have := b.height_sub ht; rw [b.height_one_of_mem_support hr_supp] at this; omega
      obtain ⟨g, -, hg_eq⟩ := TauCeti.exists_root_eq_sum_nat_of_mem_posRoots P b
        ((TauCeti.mem_posRoots P b t).mpr ht_pos)
      have hf_eq_g : ∀ k ∈ b.support, f k = g k + if k = r then 1 else 0 := fun k hk ↦ by
        have hlin : ∑ u : b.support,
            ((f u.1 : K) - ((g u.1 : K) + if u.1 = r then 1 else 0)) • P.root u.1 = 0 := by
          simp_rw [sub_smul, add_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib,
            Finset.sum_add_distrib]
          rw [Finset.sum_coe_sort b.support (fun u ↦ (f u : K) • P.root u),
            Finset.sum_coe_sort b.support (fun u ↦ (g u : K) • P.root u),
            Finset.sum_coe_sort b.support (fun u ↦ if u = r then P.root u else 0)]
          simp_rw [Nat.cast_smul_eq_nsmul K]
          rw [← hf, ← hg_eq, Finset.sum_ite_eq']
          simp only [hr_supp, ↓reduceIte]
          rw [ht, sub_add_cancel, sub_self]
        have hu0 := Fintype.linearIndependent_iff.mp b.linearIndepOn_root _ hlin ⟨k, hk⟩
        exact Nat.cast_injective (by push_cast; exact sub_eq_zero.mp hu0)
      have hgS : ∀ k : b.support, 0 < g k.1 → k ∈ S := fun k hgk ↦
        hfS k (by rw [hf_eq_g k.1 k.2]; omega)
      have hrS : ⟨r, hr_supp⟩ ∈ S := hfS ⟨r, hr_supp⟩ (by rw [hf_eq_g r hr_supp]; simp)
      obtain ⟨k₀, hk₀_pos, hk₀_reach⟩ := ih (n - 1) (by omega) ht_pos hg_eq hgS hht_t
      have hr_reach : (TauCeti.diagramGraph
          (b.cartanMatrix.submatrix (Subtype.val : S → b.support) Subtype.val)).Reachable
            k₀ ⟨⟨r, hr_supp⟩, hrS⟩ := by
        by_cases hgr : 0 < g r
        · exact hk₀_reach ⟨⟨r, hr_supp⟩, hrS⟩ hgr
        · have hgr0 : g r = 0 := by omega
          have htr_notMem : P.root t - P.root r ∉ range P.root := by
            rintro ⟨w, hw⟩
            rcases b.exists_root_eq_sum_nat_or_neg w with ⟨h, _, hw_eq | hw_eq⟩
            · have hlin : ∑ u : b.support,
                  ((h u.1 : K) - ((g u.1 : K) - if u.1 = r then 1 else 0)) • P.root u.1 = 0 := by
                simp_rw [sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib]
                rw [Finset.sum_coe_sort b.support (fun u ↦ (h u : K) • P.root u),
                  Finset.sum_coe_sort b.support (fun u ↦ (g u : K) • P.root u),
                  Finset.sum_coe_sort b.support (fun u ↦ if u = r then P.root u else 0)]
                simp_rw [Nat.cast_smul_eq_nsmul K]
                rw [← hw_eq, ← hg_eq, Finset.sum_ite_eq']
                simp only [hr_supp, ↓reduceIte, ← hw]
                abel
              have hhr := Fintype.linearIndependent_iff.mp b.linearIndepOn_root _ hlin ⟨r, hr_supp⟩
              have h0 : (h r : K) = (g r : K) - 1 := sub_eq_zero.mp (by simpa using hhr)
              have hZ := Int.cast_injective (α := K)
                (by push_cast; exact h0 : ((h r : ℤ) : K) = (((g r : ℤ) - 1 : ℤ) : K))
              omega
            · obtain ⟨u, hu_supp, hgu⟩ : ∃ u ∈ b.support, 0 < g u := by
                by_contra! H
                exact P.ne_zero t (hg_eq.trans (Finset.sum_eq_zero fun u hu ↦ by
                  rw [Nat.le_zero.mp (H u hu), zero_smul]))
              have hur : u ≠ r := fun heq ↦ by subst heq; omega
              have hlin : ∑ x : b.support,
                  ((h x.1 : K) + ((g x.1 : K) - if x.1 = r then 1 else 0)) • P.root x.1 = 0 := by
                simp_rw [add_smul, sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_add_distrib,
                  Finset.sum_sub_distrib]
                rw [Finset.sum_coe_sort b.support (fun x ↦ (h x : K) • P.root x),
                  Finset.sum_coe_sort b.support (fun x ↦ (g x : K) • P.root x),
                  Finset.sum_coe_sort b.support (fun x ↦ if x = r then P.root x else 0)]
                simp_rw [Nat.cast_smul_eq_nsmul K]
                have hw_neg : ∑ x ∈ b.support, h x • P.root x = -P.root w := by
                  rw [hw_eq, neg_neg]
                rw [hw_neg, ← hg_eq, Finset.sum_ite_eq']
                simp only [hr_supp, ↓reduceIte, ← hw]
                abel
              have hhu := Fintype.linearIndependent_iff.mp b.linearIndepOn_root _ hlin ⟨u, hu_supp⟩
              have h0 : (h u : K) + (g u : K) = 0 := by simpa [hur] using hhu
              have hZ : (h u : ℤ) + (g u : ℤ) = 0 :=
                Int.cast_injective (α := K) (by push_cast; exact h0)
              omega
          have hpair_eq : P.pairingIn ℤ s r = P.pairingIn ℤ t r + 2 := by
            have heq : P.root s = P.root t + P.root r := by rw [ht, sub_add_cancel]
            apply Int.cast_injective (α := K)
            simp only [← Int.coe_castRingHom, ← algebraMap_int_eq, P.algebraMap_pairingIn,
              ← P.root_coroot_eq_pairing, heq, map_add, LinearMap.add_apply, P.root_coroot_two,
              Int.cast_add, Int.cast_ofNat]
          have htr_lt : P.pairingIn ℤ t r < 0 := by
            by_contra! hge
            by_cases hgt : 0 < P.pairingIn ℤ t r
            · have hne_tr : t ≠ r := fun heq ↦ by
                have hnot2 : P.root s ≠ (2 : K) • P.root r := fun h2 ↦
                  P.two_smul_root_notMem_range r ⟨s, h2⟩
                have hs_eq : P.root s = P.root t + P.root r := eq_add_of_sub_eq ht.symm
                have hsum2 : P.root s = (2 : K) • P.root r := by rw [hs_eq, heq, two_smul]
                exact hnot2 hsum2
              exact htr_notMem (P.root_sub_root_mem_of_pairingIn_pos hgt hne_tr)
            · have htr0 : P.pairingIn ℤ t r = 0 := by omega
              have hsr2 : P.pairingIn ℤ s r = 2 := by omega
              refine htr_notMem ⟨P.reflectionPerm r s, ?_⟩
              rw [P.root_reflectionPerm, P.reflection_apply, P.root_coroot'_eq_pairing,
                ← P.algebraMap_pairingIn ℤ, hsr2, algebraMap_int_eq, ht]
              module
          have hsum_tr : P.pairingIn ℤ t r =
              ∑ u ∈ b.support, (g u : ℤ) * P.pairingIn ℤ u r :=
            P.pairingIn_eq_sum_of_root_eq_sum (f := fun u ↦ (g u : ℤ))
              (by simpa using hg_eq) r
          obtain ⟨u, hu_supp, hu_neg⟩ : ∃ u ∈ b.support, (g u : ℤ) * P.pairingIn ℤ u r < 0 := by
            by_contra! hnn
            have h0 := Finset.sum_nonneg (fun u hu ↦ hnn u hu)
            omega
          have hgu : 0 < g u := by
            by_contra! h0; have : g u = 0 := by omega
            simp [this] at hu_neg
          have hur : u ≠ r := fun heq ↦ by subst heq; omega
          have hadj : (TauCeti.diagramGraph
              (b.cartanMatrix.submatrix (Subtype.val : S → b.support) Subtype.val)).Adj
                ⟨⟨u, hu_supp⟩, hgS ⟨u, hu_supp⟩ hgu⟩ ⟨⟨r, hr_supp⟩, hrS⟩ := by
            rw [TauCeti.diagramGraph_adj, Matrix.submatrix_apply, Matrix.submatrix_apply]
            have hne_sub : (⟨⟨u, hu_supp⟩, hgS ⟨u, hu_supp⟩ hgu⟩ : S) ≠
                ⟨⟨r, hr_supp⟩, hrS⟩ := fun h ↦ hur (congrArg (fun x : S ↦ x.1.1) h)
            have hcm_ur : b.cartanMatrix ⟨u, hu_supp⟩ ⟨r, hr_supp⟩ ≠ 0 := by
              change P.pairingIn ℤ u r ≠ 0
              intro h0; simp [h0] at hu_neg
            have hcm_ru : b.cartanMatrix ⟨r, hr_supp⟩ ⟨u, hu_supp⟩ ≠ 0 := fun h0 ↦
              hcm_ur (b.cartanMatrix_apply_eq_zero_iff_symm.mp h0)
            exact ⟨hne_sub, hcm_ur, hcm_ru⟩
          exact (hk₀_reach ⟨⟨u, hu_supp⟩, hgS ⟨u, hu_supp⟩ hgu⟩ hgu).trans hadj.reachable
      refine ⟨k₀, by rw [hf_eq_g k₀.1.1 k₀.1.2]; omega, fun k hk ↦ ?_⟩
      rw [hf_eq_g k.1.1 k.1.2] at hk
      by_cases hkr : k.1.1 = r
      · have : k = ⟨⟨r, hr_supp⟩, hrS⟩ := Subtype.ext (Subtype.ext hkr)
        rw [this]; exact hr_reach
      · simp only [hkr, ite_false, add_zero] at hk
        exact hk₀_reach k hk

private lemma isLongRoot_highestRoot_pair {σ : P.Aut}
    (hsplit : b.IsSplitInvolution σ)
    {S : Type*} [CommRing S] [LinearOrder S] [IsStrictOrderedRing S] [Algebra S K]
    [FaithfulSMul S K] [Module S M] [IsScalarTower S K M] [P.IsValuedIn S]
    (B : P.RootPositiveForm S) :
    P.IsLongRoot B b.highestRoot ∧ P.IsLongRoot B (σ.indexEquiv b.highestRoot) := by
  refine ⟨b.isLongRoot_highestRoot B, ?_⟩
  set σbar := b.satakeDiagramAut σ
  obtain ⟨hbased, -, -⟩ := b.satakeDiagramAut_mem_basedAut hsplit
  have hbar_Θ : σbar.indexEquiv b.highestRoot = b.highestRoot :=
    b.indexEquiv_highestRoot σbar fun k hk ↦ by
      rw [← Finset.mem_coe, ← b.mem_basedAut_iff.mp hbased]; exact ⟨k, hk, rfl⟩
  let wL := b.leviLongestElement (b.compactSimpleSubtype σ)
  have hcomm_neg_wL : Commute P.negAut (wL : P.Aut) := P.commute_negAut _
  have hwL_sq : (wL : P.Aut) ^ 2 = 1 := by
    rw [← Subgroup.coe_pow, b.leviLongestElement_sq, Subgroup.coe_one]
  have hrel : P.negAut * σ = (wL : P.Aut) * σbar := by
    symm
    rw [show σbar = b.satakeDiagramAut σ from rfl, b.satakeDiagramAut_def, hcomm_neg_wL.eq,
      ← mul_assoc (wL : P.Aut) ((wL : P.Aut) * P.negAut),
      ← mul_assoc (wL : P.Aut) (wL : P.Aut), ← sq, hwL_sq, one_mul]
  let := P.indexNeg
  have hneg_σΘ : -(σ.indexEquiv b.highestRoot) = P.weylGroupToPerm wL b.highestRoot := by
    have hp : (P.negAut * σ).indexEquiv b.highestRoot =
        ((wL : P.Aut) * σbar).indexEquiv b.highestRoot := by rw [hrel]
    change P.negAut.indexEquiv (σ.indexEquiv b.highestRoot) =
      P.weylGroupToPerm wL (σbar.indexEquiv b.highestRoot) at hp
    rw [P.negAut_indexEquiv_apply, hbar_Θ] at hp
    exact hp
  have hlen_neg : B.rootLength (-(σ.indexEquiv b.highestRoot)) =
      B.rootLength (σ.indexEquiv b.highestRoot) :=
    FaithfulSMul.algebraMap_injective S K <| by
      simp only [RootPositiveForm.algebraMap_rootLength, P.root_neg_index, map_neg,
        LinearMap.neg_apply, neg_neg]
  rw [P.isLongRoot_def]
  intro j
  rw [← hlen_neg, hneg_σΘ, P.rootLength_weylGroupToPerm]
  exact (P.isLongRoot_def B b.highestRoot).mp (b.isLongRoot_highestRoot B) j

/-- **Strong orthogonality and orthogonal Levi component
(`thm:restricted-root-primitivity-minimality` (1b))**: whenever `σ(Θ) ≠ -Θ`, `Θ` and `σ(Θ)`
(and `-σ(Θ)`) are strongly orthogonal long roots, and `-σ(Θ)` belongs to `Φ^⊥`, pairs nonnegatively
with `S^⊥`, and is the highest root of its connected component of `Φ^⊥`. -/
theorem stronglyOrthogonal_and_leviComp_of_highestRoot_ne_neg {σ : P.Aut}
    (hnorm : P.IsNormalInvolution σ) (hsplit : b.IsSplitInvolution σ)
    (hne : (b.splitSimpleSet σ).Nonempty)
    (hne_neg : P.root (σ.indexEquiv b.highestRoot) ≠ -P.root b.highestRoot) :
    let := P.indexNeg
    let j₀ := -(σ.indexEquiv b.highestRoot)
    let S_perp : Set ι := {k ∈ (b.support : Set ι) | P.pairingIn ℤ k b.highestRoot = 0}
    P.AreStronglyOrthogonal b.highestRoot (σ.indexEquiv b.highestRoot) ∧
    P.AreStronglyOrthogonal b.highestRoot j₀ ∧
    (∀ {S : Type*} [CommRing S] [LinearOrder S] [IsStrictOrderedRing S] [Algebra S K]
        [FaithfulSMul S K] [Module S M] [IsScalarTower S K M] [P.IsValuedIn S]
        (B : P.RootPositiveForm S),
      P.IsLongRoot B b.highestRoot ∧ P.IsLongRoot B (σ.indexEquiv b.highestRoot)) ∧
    j₀ ∈ P.leviSet S_perp ∧
    (∀ k ∈ S_perp, 0 ≤ P.pairingIn ℤ k j₀) ∧
    (∃ (C : Finset ι) (hC_supp : (C : Set ι) ⊆ b.support),
      (C : Set ι) ⊆ S_perp ∧
      C.Nonempty ∧
      j₀ ∈ P.leviSet (C : Set ι) ∧
      (∀ u (hu : u ∈ C) v (hv : v ∈ b.support), P.pairingIn ℤ v b.highestRoot = 0 →
        b.cartanMatrix ⟨u, hC_supp hu⟩ ⟨v, hv⟩ ≠ 0 → v ∈ C) ∧
      (let hCompl := P.isPerfectCompl_subrootSpan_subcorootSpan (P.leviSet (C : Set ι))
       (P.subsystem (b.isReflectionClosed_leviSet hC_supp) hCompl).IsIrreducible ∧
       ∀ β ∈ P.leviSet (C : Set ι),
         P.root j₀ - P.root β ∈ AddSubmonoid.closure (P.root '' (C : Set ι)))) := by
  classical
  let := P.indexNeg
  let j₀ := -(σ.indexEquiv b.highestRoot)
  let S_perp : Set ι := {k ∈ (b.support : Set ι) | P.pairingIn ℤ k b.highestRoot = 0}
  have hΘ_nf : b.highestRoot ∈ P.nonFixedRoots σ := b.highestRoot_mem_nonFixedRoots hsplit hne
  have hj₀_pos : b.IsPos j₀ :=
    (IsPos.neg_iff_not b _).mpr ((b.fixedRoots_eq_leviSet_and_not_isPos_of_isSplitInvolution
      hsplit).2 b.highestRoot b.isPos_highestRoot hΘ_nf)
  have hσΘ_ne_pos : ¬ b.IsPos (σ.indexEquiv b.highestRoot) := (IsPos.neg_iff_not b _).mp hj₀_pos
  have hpair_σΘ : P.pairingIn ℤ (σ.indexEquiv b.highestRoot) b.highestRoot = 0 := by
    let : Fintype ι := Fintype.ofFinite ι
    let B₀ := P.posRootForm ℤ
    have hmul := B₀.pairingIn_mul_eq_pairingIn_mul_swap (S := ℤ) b.highestRoot
      (σ.indexEquiv b.highestRoot)
    have hpos1 := B₀.rootLength_pos b.highestRoot
    have hpos2 := B₀.rootLength_pos (σ.indexEquiv b.highestRoot)
    have hnn := b.pairingIn_highestRoot_right_nonneg hj₀_pos
    rw [pairingIn_neg_left] at hnn
    rcases P.trichotomy_of_isNormalInvolution hnorm hΘ_nf with ⟨h, _⟩ | ⟨_, h0⟩ | ⟨_, h1⟩
    · exact absurd h hne_neg
    · nlinarith
    · nlinarith
  have hso_pos : P.AreStronglyOrthogonal b.highestRoot (σ.indexEquiv b.highestRoot) := by
    rw [P.areStronglyOrthogonal_def]
    refine ⟨((P.isNormalInvolution_def σ).mp hnorm).2 b.highestRoot, ?_, fun heq ↦ ?_,
      fun heq ↦ hne_neg (neg_eq_iff_eq_neg.mp heq.symm)⟩
    · rintro ⟨m, hm⟩
      have hm' : P.root m = P.root b.highestRoot + P.root j₀ := by
        rw [hm, P.root_neg_index]; abel
      have hh := b.height_add hm'
      have hm_le := b.height_le_height_highestRoot m
      have hj₀_ht := (b.isPos_iff).mp hj₀_pos
      omega
    · exact hσΘ_ne_pos (P.root.injective heq ▸ b.isPos_highestRoot)
  have hso_neg : P.AreStronglyOrthogonal b.highestRoot j₀ := by
    rw [P.areStronglyOrthogonal_def]
    have hsop := (P.areStronglyOrthogonal_def _ _).mp hso_pos
    refine ⟨?_, ?_, fun heq ↦ ?_, fun heq ↦ ?_⟩
    · rw [P.root_neg_index, ← sub_eq_add_neg]; exact hsop.2.1
    · rw [P.root_neg_index, sub_neg_eq_add]; exact hsop.1
    · rw [P.root_neg_index] at heq
      exact hne_neg (neg_eq_iff_eq_neg.mp heq.symm)
    · rw [P.root_neg_index, neg_neg] at heq
      exact hσΘ_ne_pos (P.root.injective heq ▸ b.isPos_highestRoot)
  obtain ⟨g, -, hg_eq⟩ := TauCeti.exists_root_eq_sum_nat_of_mem_posRoots P b
    ((TauCeti.mem_posRoots P b j₀).mpr hj₀_pos)
  have hg_zero : ∀ k ∈ b.support, 0 < g k → P.pairingIn ℤ k b.highestRoot = 0 := by
    have hsum0 : ∑ k ∈ b.support, (g k : ℤ) * P.pairingIn ℤ k b.highestRoot = 0 := by
      have hp0 : P.pairingIn ℤ j₀ b.highestRoot = 0 := by
        change P.pairingIn ℤ (-(σ.indexEquiv b.highestRoot)) b.highestRoot = 0
        rw [pairingIn_neg_left, hpair_σΘ, neg_zero]
      rwa [P.pairingIn_eq_sum_of_root_eq_sum (f := fun k ↦ (g k : ℤ)) (by simpa using hg_eq)] at hp0
    intro k hk hgk
    have hterm0 : (g k : ℤ) * P.pairingIn ℤ k b.highestRoot = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun u hu ↦ mul_nonneg (Nat.cast_nonneg _)
        (b.pairingIn_highestRoot_right_nonneg (b.isPos_of_mem_support hu))).mp hsum0 k hk
    exact (mul_eq_zero.mp hterm0).resolve_left (by omega)
  have hj₀_levi : j₀ ∈ P.leviSet S_perp := by
    rw [P.mem_leviSet_iff, hg_eq]
    refine sum_mem fun k hk ↦ ?_
    by_cases hgk : 0 < g k
    · have hk_mem : P.root k ∈ P.root '' S_perp := ⟨k, ⟨hk, hg_zero k hk hgk⟩, rfl⟩
      exact nsmul_mem (subset_span hk_mem) _
    · have : g k = 0 := by omega
      rw [this, zero_smul]; exact zero_mem _
  have hnonneg_Sperp : ∀ k ∈ S_perp, 0 ≤ P.pairingIn ℤ k j₀ := fun k ⟨hk_supp, hk0⟩ ↦ by
    have hinv := ((b.isSplitInvolution_def σ).mp hsplit).1
    have hcomm : P.pairingIn ℤ k j₀ = -P.pairingIn ℤ (σ.indexEquiv k) b.highestRoot := by
      change P.pairingIn ℤ k (-(σ.indexEquiv b.highestRoot)) = _
      rw [pairingIn_neg_right, ← Hom.pairingIn_indexEquiv σ.toHom ℤ k (σ.indexEquiv b.highestRoot),
        hinv.indexEquiv_apply_self]
    rw [hcomm]
    by_cases hk_fix : σ.indexEquiv k = k
    · rw [hk_fix, hk0, neg_zero]
    · have hk_neg_pos : b.IsPos (-(σ.indexEquiv k)) := (IsPos.neg_iff_not b _).mpr
        ((b.fixedRoots_eq_leviSet_and_not_isPos_of_isSplitInvolution hsplit).2
          k (b.isPos_of_mem_support hk_supp) (P.mem_nonFixedRoots.mpr hk_fix))
      have hnn := b.pairingIn_highestRoot_right_nonneg hk_neg_pos
      rw [pairingIn_neg_left] at hnn
      omega
  let S_perp_sub : Set b.support := {k : b.support | P.pairingIn ℤ k.1 b.highestRoot = 0}
  obtain ⟨k₀, -, hk₀_reach⟩ :=
    b.exists_support_mem_sum_nat_connected hj₀_pos hg_eq S_perp_sub
      fun k hfk ↦ hg_zero k.1 k.2 hfk
  let Gperp := TauCeti.diagramGraph
    (b.cartanMatrix.submatrix (Subtype.val : S_perp_sub → b.support) Subtype.val)
  let C_sub : Finset S_perp_sub := Finset.univ.filter fun u ↦ Gperp.Reachable k₀ u
  let C : Finset ι := C_sub.image (fun u ↦ u.1.1)
  have hC_supp : (C : Set ι) ⊆ b.support := by
    rintro x hx
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact u.1.2
  have hC_Sperp : (C : Set ι) ⊆ S_perp := by
    rintro x hx
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact ⟨u.1.2, u.2⟩
  have hC_ne : C.Nonempty := ⟨k₀.1.1, Finset.mem_image.mpr ⟨k₀,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩, rfl⟩⟩
  have hj₀_C : j₀ ∈ P.leviSet (C : Set ι) := by
    rw [P.mem_leviSet_iff, hg_eq]
    refine sum_mem fun k hk ↦ ?_
    by_cases hgk : 0 < g k
    · have hkS : (⟨k, hk⟩ : b.support) ∈ S_perp_sub := hg_zero k hk hgk
      have hk_C : k ∈ C := Finset.mem_image.mpr ⟨⟨⟨k, hk⟩, hkS⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀_reach ⟨⟨k, hk⟩, hkS⟩ hgk⟩, rfl⟩
      have hk_mem : P.root k ∈ P.root '' (C : Set ι) := ⟨k, hk_C, rfl⟩
      exact nsmul_mem (subset_span hk_mem) _
    · have : g k = 0 := by omega
      rw [this, zero_smul]; exact zero_mem _
  have hC_closed : ∀ u (hu : u ∈ C), ∀ v (hv : v ∈ b.support), P.pairingIn ℤ v b.highestRoot = 0 →
      b.cartanMatrix ⟨u, hC_supp hu⟩ ⟨v, hv⟩ ≠ 0 → v ∈ C := by
    intro u hu v hv hv0 hadj
    obtain ⟨u', hu'_mem, rfl⟩ := Finset.mem_image.mp hu
    have hu'_reach : Gperp.Reachable k₀ u' := (Finset.mem_filter.mp hu'_mem).2
    let v' : S_perp_sub := ⟨⟨v, hv⟩, hv0⟩
    by_cases huv : u' = v'
    · subst huv; exact hu
    · have hadj' : Gperp.Adj u' v' := by
        rw [TauCeti.diagramGraph_adj, Matrix.submatrix_apply, Matrix.submatrix_apply]
        have h1 : b.cartanMatrix u'.1 v'.1 ≠ 0 := hadj
        have h2 : b.cartanMatrix v'.1 u'.1 ≠ 0 := fun h0 ↦
          h1 (b.cartanMatrix_apply_eq_zero_iff_symm.mp h0)
        exact ⟨huv, h1, h2⟩
      exact Finset.mem_image.mpr ⟨v', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hu'_reach.trans hadj'.reachable⟩, rfl⟩
  let hCompl := P.isPerfectCompl_subrootSpan_subcorootSpan (P.leviSet (C : Set ι))
  let QC := P.subsystem (b.isReflectionClosed_leviSet hC_supp) hCompl
  let bC := b.leviBase hC_supp hCompl
  have hconn_QC : (TauCeti.diagramGraph bC.cartanMatrix).Connected := by
    have : Nonempty bC.support := by
      obtain ⟨x, hx⟩ := hC_ne
      exact ⟨⟨⟨x, P.self_mem_leviSet hx⟩, (Base.mem_support_leviBase_iff b hC_supp hCompl).mpr hx⟩⟩
    refine ⟨fun u v ↦ ?_⟩
    have hu_C : u.1.1 ∈ C := (b.mem_support_leviBase_iff hC_supp hCompl).mp u.2
    have hv_C : v.1.1 ∈ C := (b.mem_support_leviBase_iff hC_supp hCompl).mp v.2
    obtain ⟨u', hu'_mem, hu'_eq⟩ := Finset.mem_image.mp hu_C
    obtain ⟨v', hv'_mem, hv'_eq⟩ := Finset.mem_image.mp hv_C
    have huv_reach : Gperp.Reachable u' v' :=
      ((Finset.mem_filter.mp hu'_mem).2).symm.trans (Finset.mem_filter.mp hv'_mem).2
    obtain ⟨w⟩ := huv_reach
    suffices ∀ (a b' : ↑S_perp_sub) (p : Gperp.Walk a b') (u₀ v₀ : bC.support),
        a ∈ C_sub → a.1.1 = u₀.1.1 → b' ∈ C_sub → b'.1.1 = v₀.1.1 →
        (TauCeti.diagramGraph bC.cartanMatrix).Reachable u₀ v₀ from
      this u' v' w u v hu'_mem hu'_eq hv'_mem hv'_eq
    intro a b' p
    induction p with
    | nil =>
      intro u₀ v₀ _ hua _ hvb
      have : u₀ = v₀ := Subtype.ext (Subtype.ext (hua.symm.trans hvb))
      subst this; exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy _ ih =>
      intro u₀ v₀ hx_C hxu hz_C hzv
      have hu₀_C : u₀.1.1 ∈ C := (b.mem_support_leviBase_iff hC_supp hCompl).mp u₀.2
      have hy_C_sub : y ∈ C_sub := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((Finset.mem_filter.mp hx_C).2).trans hxy.reachable⟩
      have hy_C : y.1.1 ∈ C := Finset.mem_image.mpr ⟨y, hy_C_sub, rfl⟩
      let yC : bC.support := ⟨⟨y.1.1, P.self_mem_leviSet hy_C⟩,
        (b.mem_support_leviBase_iff hC_supp hCompl).mpr hy_C⟩
      have hadj_C : (TauCeti.diagramGraph bC.cartanMatrix).Adj u₀ yC := by
        rw [TauCeti.diagramGraph_adj]
        rw [TauCeti.diagramGraph_adj, Matrix.submatrix_apply, Matrix.submatrix_apply] at hxy
        have hne_uy : u₀ ≠ yC := fun heq ↦ hxy.1 (Subtype.ext (Subtype.ext
          (hxu.trans (congrArg (fun q : bC.support ↦ q.1.1) heq))))
        have hx_sub : x.1 = ⟨u₀.1.1, hC_supp hu₀_C⟩ := Subtype.ext hxu
        have hy_sub : y.1 = ⟨yC.1.1, hC_supp hy_C⟩ := rfl
        refine ⟨hne_uy, ?_, ?_⟩
        · rw [b.leviBase_cartanMatrix_apply hC_supp hCompl]; rw [← hx_sub, ← hy_sub]; exact hxy.2.1
        · rw [b.leviBase_cartanMatrix_apply hC_supp hCompl]; rw [← hx_sub, ← hy_sub]; exact hxy.2.2
      exact hadj_C.reachable.trans (ih yC v₀ hy_C_sub rfl hz_C hzv)
  have hQC_irred : QC.IsIrreducible :=
    RootPairing.isIrreducible_of_connected_diagramGraph_cartanMatrix bC hconn_QC
  have hQC_ne : Nonempty (P.leviSet (C : Set ι)) :=
    ⟨⟨hC_ne.choose, P.self_mem_leviSet hC_ne.choose_spec⟩⟩
  let : Fintype ι := Fintype.ofFinite ι
  let B₀ := P.posRootForm ℤ
  let B_QC : QC.RootPositiveForm ℤ :=
    { form := B₀.form.compl₁₂ (P.subrootSpan K (P.leviSet (C : Set ι))).subtype
        (P.subrootSpan K (P.leviSet (C : Set ι))).subtype
      symm := ⟨fun x y ↦ B₀.symm.eq x.1 y.1⟩
      isOrthogonal_reflection := fun a x y ↦ by
        change B₀.form (QC.reflection a x : M) (QC.reflection a y : M) = B₀.form x.1 y.1
        rw [P.coe_subsystem_reflection_apply, P.coe_subsystem_reflection_apply]
        exact B₀.isOrthogonal_reflection a.1 x.1 y.1
      exists_eq := fun i j ↦ by
        change ∃ s, (algebraMap ℤ K) s = B₀.form (QC.root i : M) (QC.root j : M)
        rw [P.coe_subsystem_root, P.coe_subsystem_root]
        exact B₀.exists_eq i.1 j.1
      exists_pos_eq := fun i ↦ by
        change ∃ s > 0, (algebraMap ℤ K) s = B₀.form (QC.root i : M) (QC.root i : M)
        rw [P.coe_subsystem_root]
        exact B₀.exists_pos_eq i.1 }
  let j₀_QC : P.leviSet (C : Set ι) := ⟨j₀, hj₀_C⟩
  have hj₀_eq_highest : j₀_QC = bC.highestRoot := by
    have h_len_eq : ∀ u : P.leviSet (C : Set ι), B_QC.rootLength u = B₀.rootLength u.1 := fun u ↦ by
      apply Int.cast_injective (α := K)
      change (algebraMap ℤ K) (B_QC.rootLength u) = (algebraMap ℤ K) (B₀.rootLength u.1)
      rw [B_QC.algebraMap_rootLength, B₀.algebraMap_rootLength]
      change B₀.form (QC.root u : M) (QC.root u : M) = B₀.form (P.root u.1) (P.root u.1)
      rw [P.coe_subsystem_root]
    refine bC.eq_of_forall_pairingIn_nonneg_of_rootLength_eq B_QC
      (fun k hk ↦ ?_) (fun k hk ↦ bC.pairingIn_highestRoot_nonneg hk) (le_antisymm ?_ ?_)
    · change 0 ≤ QC.pairingIn ℤ j₀_QC k
      rw [P.subsystem_pairingIn]
      have hk_C : k.1 ∈ C := (b.mem_support_leviBase_iff hC_supp hCompl).mp hk
      have hk_nn := hnonneg_Sperp k.1 (hC_Sperp hk_C)
      have hmul := B₀.pairingIn_mul_eq_pairingIn_mul_swap (S := ℤ) k.1 j₀
      have hpos1 := B₀.rootLength_pos k.1
      have hpos2 := B₀.rootLength_pos j₀
      nlinarith
    · exact (QC.isLongRoot_def B_QC bC.highestRoot).mp (bC.isLongRoot_highestRoot B_QC) j₀_QC
    · rw [h_len_eq bC.highestRoot, h_len_eq j₀_QC]
      have hlong_j₀ : P.IsLongRoot B₀ j₀ := by
        have h1 := (b.isLongRoot_highestRoot_pair hsplit B₀).2
        rw [P.isLongRoot_def] at h1 ⊢
        intro m
        have heq_len : B₀.rootLength j₀ = B₀.rootLength (σ.indexEquiv b.highestRoot) :=
          FaithfulSMul.algebraMap_injective ℤ K <| by
            simp only [RootPositiveForm.algebraMap_rootLength, j₀, P.root_neg_index, map_neg,
              LinearMap.neg_apply, neg_neg]
        rw [heq_len]; exact h1 m
      exact (P.isLongRoot_def B₀ j₀).mp hlong_j₀ bC.highestRoot.1
  have habove : ∀ β ∈ P.leviSet (C : Set ι),
      P.root j₀ - P.root β ∈ AddSubmonoid.closure (P.root '' (C : Set ι)) := fun β hβ ↦ by
    have hcone := bC.root_highestRoot_sub_mem_posRootCone ⟨β, hβ⟩
    rw [← hj₀_eq_highest] at hcone
    obtain ⟨c, hc⟩ := (TauCeti.mem_posRootCone QC bC).mp hcone
    have hval := congrArg Subtype.val hc
    rw [Submodule.coe_sub, P.coe_subsystem_root, P.coe_subsystem_root, Submodule.coe_sum] at hval
    rw [hval]
    refine sum_mem fun s hs ↦ ?_
    rw [AddSubmonoidClass.coe_nsmul, P.coe_subsystem_root]
    have hs_C : s.1 ∈ C := (b.mem_support_leviBase_iff hC_supp hCompl).mp hs
    have hs_mem : P.root s.1 ∈ P.root '' (C : Set ι) := ⟨s.1, hs_C, rfl⟩
    exact nsmul_mem (AddSubmonoid.subset_closure hs_mem) _
  exact ⟨hso_pos, hso_neg, fun B ↦ b.isLongRoot_highestRoot_pair hsplit B, hj₀_levi, hnonneg_Sperp,
    C, hC_supp, hC_Sperp, hC_ne, hj₀_C, fun u hu v hv hv0 hadj ↦ hC_closed u hu v hv hv0 hadj,
    hQC_irred, habove⟩

end AdjointAndOrthogonal

/-! ### 2. Primitivity of `Θ̄^∨` and `2 Θ̄^∨` -/

section Primitivity

variable {ι K M N : Type*} [Field K] [CharZero K] [Finite ι] [Nonempty ι]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {P : RootPairing ι K M N} [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
  [P.IsIrreducible] (b : P.Base)

omit [CharZero K] [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] in
private lemma invariantForm_weylGroup_smul {κ U V : Type*} [AddCommGroup U]
    [Module K U] [AddCommGroup V] [Module K V] {Q : RootPairing κ K U V}
    (BQ : Q.InvariantForm) (w : Q.weylGroup) (x y : U) :
    BQ.form (w • x) (w • y) = BQ.form x y := by
  obtain ⟨w, hw⟩ := w
  induction hw using weylGroup.induction generalizing x y with
  | mem k => exact BQ.isOrthogonal_reflection k x y
  | one => rfl
  | mul a b' ha hb iha ihb =>
    change BQ.form ((⟨a, ha⟩ : Q.weylGroup) • ((⟨b', hb⟩ : Q.weylGroup) • x))
      ((⟨a, ha⟩ : Q.weylGroup) • ((⟨b', hb⟩ : Q.weylGroup) • y)) = BQ.form x y
    rw [iha, ihb]

private lemma exists_divisible_highestRestrictedRoot {σ : P.Aut}
    (hnorm : P.IsNormalInvolution σ) (hsplit : b.IsSplitInvolution σ)
    (hne : (b.splitSimpleSet σ).Nonempty)
    (hnot_red : ¬ (P.restrictedRootPairing hnorm).IsReduced) :
    let PR := P.restrictedRootPairing hnorm
    ∃ η : P.restrictedRootSet σ,
      P.restrictedRoot σ b.highestRoot = (2 : K) • η.1 ∧ PR.IsIndivisibleRoot η := by
  let PR := P.restrictedRootPairing hnorm
  let Qind := PR.indivisiblePairing
  let Qunm := PR.unmultipliablePairing
  let bInd := b.restrictedSimpleBase hnorm hsplit
  let := b.isIrreducible_indivisible_restrictedRootPairing hnorm hsplit hne
  let := b.isIrreducible_unmultipliable_restrictedRootPairing hnorm hsplit hne
  obtain ⟨i₀, hi₀_split, hi₀_pair⟩ :=
    ((b.not_isReduced_restrictedRootPairing_iff hnorm hsplit).out 1 2).mp hnot_red
  have hi₀_nf : i₀ ∈ P.nonFixedRoots σ :=
    P.mem_nonFixedRoots.mpr (b.mem_splitSimpleSet.mp hi₀_split).2
  let vi : bInd.support := ⟨_, b.splitSimple_mk_mem_support hnorm hsplit hi₀_split⟩
  have : Nonempty PR.indivisibleRoots := ⟨vi.1⟩
  have hvi_mult : PR.IsMultipliableRoot vi.1.1 := b.splitSimple_isMultipliableRoot hnorm hsplit
    hi₀_split ((P.two_smul_restrictedRoot_mem_iff hnorm hi₀_nf).mpr hi₀_pair)
  obtain ⟨htype, e_ind, he_ind, hev_ind⟩ :=
    b.restrictedSimpleBase_type_of_isMultipliableRoot hnorm hsplit hne hvi_mult
  have hlac_ind : (TauCeti.classifiedDynkinType bInd).lacingNumber ≤ 2 := by
    rcases htype with hA1 | ⟨r, -, hBr⟩ <;> [rw [hA1]; rw [hBr]] <;> simp
  let : Fintype ι := Fintype.ofFinite ι
  let B₀ := P.posRootForm ℤ
  obtain ⟨B_ind, hB_ind⟩ := inv_restrictedRoot_invariantForm_exists hnorm
  obtain ⟨s, -, hs⟩ := B_ind.exists_range_apply_root_root_eq
    (TauCeti.hasCartanType_classifiedDynkinType bInd) (TauCeti.valid_classifiedDynkinType bInd)
  obtain ⟨u, hu⟩ := Set.mem_range.mp (hs.symm ▸ Set.mem_insert s _)
  let zu : P.rootSpan ℤ := ⟨u.1.1, by
    obtain ⟨j, -, hj⟩ := mem_restrictedRootSet_iff.mp u.1.2
    rw [← hj, restrictedRoot_def]
    exact sub_mem (subset_span ⟨j, rfl⟩) (subset_span ⟨σ.indexEquiv j, rfl⟩)⟩
  have hzu_ne : zu ≠ 0 := fun hz ↦ PR.ne_zero u.1 <| Subtype.ext <| by
    rw [P.coe_restrictedRootPairing_root hnorm]; exact congrArg Subtype.val hz
  let q := B₀.posForm zu zu
  have hq_pos : 0 < q := P.posRootForm_posForm_pos_of_ne_zero ℤ hzu_ne
  have hq_eq : (q : K) = s := by
    rw [← hu, hB_ind u]
    change _ = B₀.form zu.1 zu.1
    rw [← B₀.algebraMap_posForm (x := zu) (y := zu), algebraMap_int_eq, Int.coe_castRingHom]
  have hmem_ind (w : PR.indivisibleRoots) :
      B₀.form w.1.1 w.1.1 = (q : K) ∨
      B₀.form w.1.1 w.1.1 =
        (((TauCeti.classifiedDynkinType bInd).lacingNumber * q : ℤ) : K) := by
    have hw := hs ▸ Set.mem_range_self w
    rw [← hB_ind w]
    simpa [hq_eq] using hw
  have hvi_len_q : B₀.form vi.1.1.1 vi.1.1.1 = (q : K) := by
    rcases hmem_ind vi.1 with h1 | h2
    · exact h1
    · rcases htype with hA1 | ⟨r, hr, hBr⟩
      · have hlac1 : (TauCeti.classifiedDynkinType bInd).lacingNumber = 1 := by rw [hA1]; simp
        simpa [hlac1] using h2
      · exfalso
        have hlac2 : (TauCeti.classifiedDynkinType bInd).lacingNumber = 2 := by rw [hBr]; simp
        rw [hlac2] at h2
        have hrank : (TauCeti.classifiedDynkinType bInd).rank = r := by rw [hBr]; rfl
        have hcm_B (a c : ℕ) (ha : a < (TauCeti.classifiedDynkinType bInd).rank)
            (hc : c < (TauCeti.classifiedDynkinType bInd).rank) :
            (TauCeti.classifiedDynkinType bInd).cartanMatrix ⟨a, ha⟩ ⟨c, hc⟩ =
              (CartanMatrix.B r) ⟨a, by rwa [← hrank]⟩ ⟨c, by rwa [← hrank]⟩ := by
          generalize (TauCeti.classifiedDynkinType bInd) = t at hBr ha hc hrank ⊢
          subst hBr; rw [TauCeti.DynkinType.cartanMatrix_B]; rfl
        let u₁ : bInd.support := e_ind.symm ⟨r - 2, by rw [hrank]; omega⟩
        have hcm1 : bInd.cartanMatrix u₁ vi = -2 := by
          rw [he_ind u₁ vi, Equiv.apply_symm_apply]
          have hev' : e_ind vi = ⟨r - 1, by rw [hrank]; omega⟩ :=
            Fin.ext (hev_ind.trans (congrArg (· - 1) hrank))
          rw [hev', hcm_B (r - 2) (r - 1) (by rw [hrank]; omega) (by rw [hrank]; omega),
            CartanMatrix.B, Matrix.of_apply]
          have hne' : (⟨r - 2, by omega⟩ : Fin r) ≠ ⟨r - 1, by omega⟩ := by
            simp [Fin.ext_iff]; omega
          simp [hne', show r - 2 + 1 = r - 1 by omega]
        have hcm2 : bInd.cartanMatrix vi u₁ = -1 := by
          rw [he_ind vi u₁, Equiv.apply_symm_apply]
          have hev' : e_ind vi = ⟨r - 1, by rw [hrank]; omega⟩ :=
            Fin.ext (hev_ind.trans (congrArg (· - 1) hrank))
          rw [hev', hcm_B (r - 1) (r - 2) (by rw [hrank]; omega) (by rw [hrank]; omega),
            CartanMatrix.B, Matrix.of_apply]
          have hne' : (⟨r - 1, by omega⟩ : Fin r) ≠ ⟨r - 2, by omega⟩ := by
            simp [Fin.ext_iff]; omega
          simp [hne', show ¬ (r - 1) + 1 = r - 2 by omega, show r - 2 + 1 = r - 1 by omega]
        have hswap := B_ind.pairing_mul_eq_pairing_mul_swap u₁.1 vi.1
        have hcu : Qind.pairing u₁.1 vi.1 = -2 := by
          rw [← Qind.algebraMap_pairingIn ℤ]
          have h1 : Qind.pairingIn ℤ u₁.1 vi.1 = -2 := hcm1
          rw [h1]; norm_num
        have hcv : Qind.pairing vi.1 u₁.1 = -1 := by
          rw [← Qind.algebraMap_pairingIn ℤ]
          have h2' : Qind.pairingIn ℤ vi.1 u₁.1 = -1 := hcm2
          rw [h2']; norm_num
        rw [hcu, hcv] at hswap
        have h_u1_eq : B_ind.form (Qind.root u₁.1) (Qind.root u₁.1) =
            2 * B_ind.form (Qind.root vi.1) (Qind.root vi.1) := by
          change (-1 : K) * B_ind.form (Qind.root u₁.1) (Qind.root u₁.1) =
            -2 * B_ind.form (Qind.root vi.1) (Qind.root vi.1) at hswap
          linear_combination -hswap
        rw [hB_ind u₁.1, hB_ind vi.1, h2] at h_u1_eq
        rcases hmem_ind u₁.1 with hu1_1 | hu1_2
        · dsimp only [B₀] at hu1_1; rw [hu1_1] at h_u1_eq
          have : q = 4 * q := Int.cast_injective (α := K) <| by
            push_cast at h_u1_eq ⊢; linear_combination h_u1_eq
          omega
        · rw [hlac2] at hu1_2
          dsimp only [B₀] at hu1_2; rw [hu1_2] at h_u1_eq
          have : 2 * q = 4 * q := Int.cast_injective (α := K) <| by
            push_cast at h_u1_eq ⊢; linear_combination h_u1_eq
          omega
  let u₀ : PR.unmultipliableRoots := b.unmultipliableSimpleMap hnorm hsplit vi
  have hu₀_eq : u₀.1.1 = (2 : K) • vi.1.1.1 := by
    have hroot := b.unmultipliableSimpleMap_root hnorm hsplit vi
    split_ifs at hroot with hm
    · have hval := congrArg (Subtype.val : P.antiFixedWeightSubmodule σ → M) hroot
      rw [PR.unmultipliablePairing_root, P.coe_restrictedRootPairing_root hnorm,
        SetLike.val_smul, P.coe_restrictedRootPairing_root hnorm] at hval
      exact hval
    · exact absurd hvi_mult hm
  have hB₀_u₀ : B₀.form u₀.1.1 u₀.1.1 = ((4 * q : ℤ) : K) := by
    simp only [hu₀_eq, map_smul, LinearMap.smul_apply, smul_eq_mul, hvi_len_q]
    push_cast; ring
  have hΘ_nf := b.highestRoot_mem_nonFixedRoots hsplit hne
  let Θv : P.restrictedRootSet σ :=
    ⟨P.restrictedRoot σ b.highestRoot, mem_restrictedRootSet_iff.mpr ⟨b.highestRoot, hΘ_nf, rfl⟩⟩
  have hΘ_unm : PR.IsUnmultipliableRoot Θv :=
    b.isUnmultipliableRoot_restrictedRoot_highestRoot hnorm hsplit hne
  let Θ_unm : PR.unmultipliableRoots := ⟨Θv, PR.mem_unmultipliableRoots.mpr hΘ_unm⟩
  have : Nonempty PR.unmultipliableRoots := ⟨Θ_unm⟩
  let bUnm := b.unmultipliableSimpleBase hnorm hsplit
  have hΘ_eq_bUnm : Θ_unm = bUnm.highestRoot :=
    Subtype.ext (Subtype.ext (b.highestRoot_unmultipliableSimpleBase_eq hnorm hsplit hne).symm)
  have : HasUniqueDiv (P.antiFixedWeightSubmodule σ) := .of_isTorsionFree K _
  let B_unm : Qunm.InvariantForm :=
    { form := B₀.form.compl₁₂ (P.antiFixedWeightSubmodule σ).subtype
        (P.antiFixedWeightSubmodule σ).subtype
      symm := ⟨fun x y ↦ B₀.symm.eq x.1 y.1⟩
      ne_zero := fun a ↦ by
        obtain ⟨j, hj_nf, hj⟩ := mem_restrictedRootSet_iff.mp a.1.2
        change B₀.form (Qunm.root a : M) (Qunm.root a : M) ≠ 0
        rw [PR.unmultipliablePairing_root, P.coe_restrictedRootPairing_root hnorm, ← hj,
          restrictedRoot_def]
        let z : P.rootSpan ℤ := P.rootSpanMem ℤ j - P.rootSpanMem ℤ (σ.indexEquiv j)
        have hz_ne : z ≠ 0 := fun hz ↦ (P.mem_nonFixedRoots.mp hj_nf) <| P.root.injective <|
          (sub_eq_zero.mp (congrArg Subtype.val hz)).symm
        have hz_pos := P.posRootForm_posForm_pos_of_ne_zero ℤ hz_ne
        rw [show B₀.form (P.root j - P.root (σ.indexEquiv j))
            (P.root j - P.root (σ.indexEquiv j)) = B₀.form z.1 z.1 from rfl,
          ← B₀.algebraMap_posForm (x := z) (y := z), algebraMap_int_eq, Int.coe_castRingHom]
        exact Int.cast_ne_zero.mpr hz_pos.ne'
      isOrthogonal_reflection := fun a x y ↦ by
        obtain ⟨i, hi_nf, hi_eq⟩ := mem_restrictedRootSet_iff.mp a.1.2
        obtain ⟨⟨w, -, -, hw_smul⟩, -⟩ := P.exists_weylGroup_commute_and_smul_restricted hnorm hi_nf
        have hrefl_eq : ∀ z : P.antiFixedWeightSubmodule σ,
            (Qunm.reflection a z : M) = w • (z : M) := fun z ↦ by
          rw [PR.unmultipliablePairing_reflection, PR.reflection_apply, Submodule.coe_sub,
            SetLike.val_smul, P.coe_restrictedRootPairing_root hnorm]
          change (z : M) - (PR.toLinearMap z (PR.coroot a.1)) • a.1.1 = w • (z : M)
          rw [P.restrictedRootPairing_toLinearMap_apply hnorm,
            P.coe_restrictedRootPairing_coroot_of_eq hnorm a.1 hi_nf hi_eq, ← hi_eq,
            hw_smul z.1 z.2]
        change B₀.toInvariantForm.form (Qunm.reflection a x : M) (Qunm.reflection a y : M) =
          B₀.toInvariantForm.form x.1 y.1
        rw [hrefl_eq x, hrefl_eq y, invariantForm_weylGroup_smul B₀.toInvariantForm w x.1 y.1] }
  let : Fintype PR.unmultipliableRoots := Fintype.ofFinite _
  let B₀_unm := Qunm.posRootForm ℤ
  have hprop_supp : ∀ x y : bUnm.support,
      B_unm.form (Qunm.root x.1) (Qunm.root x.1) * (B₀_unm.rootLength y.1 : K) =
        B_unm.form (Qunm.root y.1) (Qunm.root y.1) * (B₀_unm.rootLength x.1 : K) := by
    intro x y
    refine bUnm.induction_on_cartanMatrix
      (fun z ↦ B_unm.form (Qunm.root x.1) (Qunm.root x.1) * (B₀_unm.rootLength z.1 : K) =
        B_unm.form (Qunm.root z.1) (Qunm.root z.1) * (B₀_unm.rootLength x.1 : K))
      (i := x) (j := y) rfl fun a b' hab hcm ↦ ?_
    have hcm_ne : (Qunm.pairingIn ℤ b'.1 a.1 : K) ≠ 0 :=
      Int.cast_ne_zero.mpr fun h0 ↦ hcm h0
    have h1 := B_unm.pairing_mul_eq_pairing_mul_swap a.1 b'.1
    have h2 := B₀_unm.pairingIn_mul_eq_pairingIn_mul_swap (S := ℤ) a.1 b'.1
    have h1' : (Qunm.pairingIn ℤ b'.1 a.1 : K) * B_unm.form (Qunm.root a.1) (Qunm.root a.1) =
        (Qunm.pairingIn ℤ a.1 b'.1 : K) * B_unm.form (Qunm.root b'.1) (Qunm.root b'.1) := by
      change (algebraMap ℤ K) (Qunm.pairingIn ℤ b'.1 a.1) * _ =
        (algebraMap ℤ K) (Qunm.pairingIn ℤ a.1 b'.1) * _
      rw [Qunm.algebraMap_pairingIn ℤ, Qunm.algebraMap_pairingIn ℤ]
      linear_combination h1
    have h2' : (Qunm.pairingIn ℤ b'.1 a.1 : K) * (B₀_unm.rootLength a.1 : K) =
        (Qunm.pairingIn ℤ a.1 b'.1 : K) * (B₀_unm.rootLength b'.1 : K) := by
      exact_mod_cast h2
    have hmul : (Qunm.pairingIn ℤ b'.1 a.1 : K) *
        (B_unm.form (Qunm.root x.1) (Qunm.root x.1) * (B₀_unm.rootLength b'.1 : K)) =
        (Qunm.pairingIn ℤ b'.1 a.1 : K) *
          (B_unm.form (Qunm.root b'.1) (Qunm.root b'.1) * (B₀_unm.rootLength x.1 : K)) := by
      have ha_ne : (B₀_unm.rootLength a.1 : K) ≠ 0 :=
        Int.cast_ne_zero.mpr (B₀_unm.rootLength_pos a.1).ne'
      apply mul_left_cancel₀ ha_ne
      linear_combination (Qunm.pairingIn ℤ b'.1 a.1 : K) * (B₀_unm.rootLength b'.1 : K) * hab +
        (B₀_unm.rootLength b'.1 : K) * (B₀_unm.rootLength x.1 : K) * h1' -
        B_unm.form (Qunm.root b'.1) (Qunm.root b'.1) * (B₀_unm.rootLength x.1 : K) * h2'
    exact mul_left_cancel₀ hcm_ne hmul
  have hprop_all : ∀ x y : PR.unmultipliableRoots,
      B₀.form x.1.1 x.1.1 * (B₀_unm.rootLength y : K) =
        B₀.form y.1.1 y.1.1 * (B₀_unm.rootLength x : K) := fun x y ↦ by
    obtain ⟨sx, hsx, wx, hwx⟩ := TauCeti.exists_mem_support_weylGroupToPerm_eq bUnm x
    obtain ⟨sy, hsy, wy, hwy⟩ := TauCeti.exists_mem_support_weylGroupToPerm_eq bUnm y
    have hfx : B₀.form x.1.1 x.1.1 = B_unm.form (Qunm.root sx) (Qunm.root sx) := by
      have h := invariantForm_weylGroup_smul B_unm wx (Qunm.root sx) (Qunm.root sx)
      rw [Qunm.weylGroup_apply_root, hwx] at h
      have h1 : (Qunm.root x).1 = x.1.1 := by
        rw [PR.unmultipliablePairing_root, P.coe_restrictedRootPairing_root hnorm]
      dsimp only [B_unm] at h ⊢
      simp only [LinearMap.compl₁₂_apply, Submodule.coe_subtype, h1] at h ⊢
      exact h
    have hfy : B₀.form y.1.1 y.1.1 = B_unm.form (Qunm.root sy) (Qunm.root sy) := by
      have h := invariantForm_weylGroup_smul B_unm wy (Qunm.root sy) (Qunm.root sy)
      rw [Qunm.weylGroup_apply_root, hwy] at h
      have h1 : (Qunm.root y).1 = y.1.1 := by
        rw [PR.unmultipliablePairing_root, P.coe_restrictedRootPairing_root hnorm]
      dsimp only [B_unm] at h ⊢
      simp only [LinearMap.compl₁₂_apply, Submodule.coe_subtype, h1] at h ⊢
      exact h
    have hlx : B₀_unm.rootLength x = B₀_unm.rootLength sx := by
      rw [← hwx, Qunm.rootLength_weylGroupToPerm]
    have hly : B₀_unm.rootLength y = B₀_unm.rootLength sy := by
      rw [← hwy, Qunm.rootLength_weylGroupToPerm]
    rw [hfx, hfy, hlx, hly]
    exact hprop_supp ⟨sx, hsx⟩ ⟨sy, hsy⟩
  have hΘ_div : ¬ PR.IsIndivisibleRoot Θv := by
    intro hΘ_ind
    have hle_len := bUnm.rootLength_le_rootLength_highestRoot B₀_unm u₀
    rw [← hΘ_eq_bUnm] at hle_len
    have hprop := hprop_all u₀ Θ_unm
    rw [hB₀_u₀] at hprop
    let Θi : PR.indivisibleRoots := ⟨Θv, PR.mem_indivisibleRoots.mpr hΘ_ind⟩
    have hΘ_mem := hmem_ind Θi
    have hlen_pos := B₀_unm.rootLength_pos u₀
    have hlacZ : ((TauCeti.classifiedDynkinType bInd).lacingNumber : ℤ) ≤ 2 := by
      exact_mod_cast hlac_ind
    rcases hΘ_mem with h1 | h2
    · rw [h1] at hprop
      have hZ : 4 * q * B₀_unm.rootLength Θ_unm = q * B₀_unm.rootLength u₀ :=
        Int.cast_injective (α := K) (by simpa [Int.cast_mul, Int.cast_ofNat] using hprop)
      have hZ' : 4 * B₀_unm.rootLength Θ_unm = B₀_unm.rootLength u₀ :=
        mul_right_cancel₀ hq_pos.ne' (by linear_combination hZ)
      nlinarith
    · rw [h2] at hprop
      have hZ : 4 * q * B₀_unm.rootLength Θ_unm =
          (TauCeti.classifiedDynkinType bInd).lacingNumber * q * B₀_unm.rootLength u₀ :=
        Int.cast_injective (α := K) (by simpa [Int.cast_mul, Int.cast_ofNat] using hprop)
      have hZ' : 4 * B₀_unm.rootLength Θ_unm =
          (TauCeti.classifiedDynkinType bInd).lacingNumber * B₀_unm.rootLength u₀ :=
        mul_right_cancel₀ hq_pos.ne' (by linear_combination hZ)
      nlinarith
  obtain ⟨η, hη⟩ := PR.isDivisibleRoot_iff.mp (PR.not_isIndivisibleRoot_iff.mp hΘ_div)
  refine ⟨η, ?_, PR.isIndivisibleRoot_of_root_eq_two_smul hη⟩
  have hval := congrArg (Subtype.val : P.antiFixedWeightSubmodule σ → M) hη
  rw [P.coe_restrictedRootPairing_root hnorm, SetLike.val_smul,
    P.coe_restrictedRootPairing_root hnorm] at hval
  exact hval

omit [P.IsRootSystem] in
/-- **Existence of a simple restricted root pairing to `1` with `Θ̄^∨`
(`thm:restricted-root-primitivity-minimality` (2))**: whenever `P_{Φ̄}` is not reduced of type `A₁`
(i.e. non-reduced or rank `≥ 2`), there exists `v ∈ b.restrictedSimpleBase hnorm hsplit` pairing
to `1` with `Θ̄^∨`. -/
theorem exists_support_pairingIn_restrictedRoot_highestRoot_eq_one {σ : P.Aut}
    (hnorm : P.IsNormalInvolution σ) (hsplit : b.IsSplitInvolution σ)
    (hne : (b.splitSimpleSet σ).Nonempty)
    (hnot_a1 : ¬ (P.restrictedRootPairing hnorm).IsReduced ∨
      2 ≤ (b.restrictedSimpleBase hnorm hsplit).support.card) :
    let PR := P.restrictedRootPairing hnorm
    let bInd := b.restrictedSimpleBase hnorm hsplit
    ∃ v ∈ bInd.support,
      P.toLinearMap v.1.1 (P.restrictedCoroot σ b.highestRoot) = 1 ∧
      PR.pairingIn ℤ v.1 ⟨P.restrictedRoot σ b.highestRoot,
        mem_restrictedRootSet_iff.mpr
          ⟨b.highestRoot, b.highestRoot_mem_nonFixedRoots hsplit hne, rfl⟩⟩ = 1 := by
  let PR := P.restrictedRootPairing hnorm
  let Qind := PR.indivisiblePairing
  let Qunm := PR.unmultipliablePairing
  let bInd := b.restrictedSimpleBase hnorm hsplit
  have hΘ_nf := b.highestRoot_mem_nonFixedRoots hsplit hne
  let Θv : P.restrictedRootSet σ :=
    ⟨P.restrictedRoot σ b.highestRoot, mem_restrictedRootSet_iff.mpr ⟨b.highestRoot, hΘ_nf, rfl⟩⟩
  have hΘ_unm : PR.IsUnmultipliableRoot Θv :=
    b.isUnmultipliableRoot_restrictedRoot_highestRoot hnorm hsplit hne
  let Θu : PR.unmultipliableRoots := ⟨Θv, PR.mem_unmultipliableRoots.mpr hΘ_unm⟩
  have : Nonempty PR.unmultipliableRoots := ⟨Θu⟩
  let := b.isIrreducible_unmultipliable_restrictedRootPairing hnorm hsplit hne
  let bUnm := b.unmultipliableSimpleBase hnorm hsplit
  have hΘ_eq_unm : bUnm.highestRoot.1 = Θv :=
    Subtype.ext (b.highestRoot_unmultipliableSimpleBase_eq hnorm hsplit hne)
  have hcor_Θ : (PR.coroot Θv : N) = P.restrictedCoroot σ b.highestRoot :=
    P.coe_restrictedRootPairing_coroot_of_eq hnorm Θv hΘ_nf rfl
  have hmap_pair : ∀ v : PR.indivisibleRoots,
      (PR.pairingIn ℤ v.1 Θv : K) =
        P.toLinearMap v.1.1 (P.restrictedCoroot σ b.highestRoot) := fun v ↦ by
    change (algebraMap ℤ K) (PR.pairingIn ℤ v.1 Θv) = _
    rw [PR.algebraMap_pairingIn ℤ, ← PR.root_coroot_eq_pairing,
      P.restrictedRootPairing_toLinearMap_apply hnorm, P.coe_restrictedRootPairing_root hnorm,
      hcor_Θ]
  have : Nonempty PR.indivisibleRoots :=
    ⟨⟨⟨P.restrictedRoot σ hne.choose,
        mem_restrictedRootSet_iff.mpr
          ⟨hne.choose, P.mem_nonFixedRoots.mpr (b.mem_splitSimpleSet.mp hne.choose_spec).2, rfl⟩⟩,
      PR.mem_indivisibleRoots.mpr
        (b.isIndivisibleRoot_of_mem_restrictedSimpleSet hnorm hsplit
          (by rw [restrictedSimpleSet_def]; exact ⟨hne.choose, hne.choose_spec, rfl⟩))⟩⟩
  by_cases hred : PR.IsReduced
  · have hcard : 2 ≤ bInd.support.card := hnot_a1.resolve_left (not_not.mpr hred)
    let := b.isIrreducible_indivisible_restrictedRootPairing hnorm hsplit hne
    obtain ⟨v, hv_supp, hv_pair⟩ := bInd.exists_support_pairingIn_highestRoot_eq_one hcard
    have hΘ_in_ind : PR.IsIndivisibleRoot Θv := by
      rw [← PR.mem_indivisibleRoots, PR.isReduced_iff_indivisibleRoots_eq_univ.mp hred]
      trivial
    let Θi : PR.indivisibleRoots := ⟨Θv, PR.mem_indivisibleRoots.mpr hΘ_in_ind⟩
    have hΘ_ind_eq : bInd.highestRoot = Θi := by
      have hb_in_unm : PR.IsUnmultipliableRoot bInd.highestRoot.1 := by
        rw [← PR.mem_unmultipliableRoots, PR.isReduced_iff_unmultipliableRoots_eq_univ.mp hred]
        trivial
      let b_unm : PR.unmultipliableRoots :=
        ⟨bInd.highestRoot.1, PR.mem_unmultipliableRoots.mpr hb_in_unm⟩
      have hcone1 : Qind.root bInd.highestRoot - Qind.root Θi ∈ TauCeti.posRootCone Qind bInd :=
        bInd.root_highestRoot_sub_mem_posRootCone Θi
      have hcone2 : Qind.root Θi - Qind.root bInd.highestRoot ∈ TauCeti.posRootCone Qind bInd := by
        have h2 := bUnm.root_highestRoot_sub_mem_posRootCone b_unm
        obtain ⟨c, hc⟩ := (TauCeti.mem_posRootCone Qunm bUnm).mp h2
        have hval := congrArg (Subtype.val : P.antiFixedWeightSubmodule σ → M) hc
        rw [Submodule.coe_sub, PR.unmultipliablePairing_root, PR.unmultipliablePairing_root,
          hΘ_eq_unm, Submodule.coe_sum, P.coe_restrictedRootPairing_root hnorm,
          P.coe_restrictedRootPairing_root hnorm] at hval
        have hsub : Qind.root Θi - Qind.root bInd.highestRoot =
            ∑ u ∈ bUnm.support, c u • Qind.root ⟨u.1,
              by rw [PR.isReduced_iff_indivisibleRoots_eq_univ.mp hred]; trivial⟩ := by
          apply Subtype.ext
          rw [Submodule.coe_sub, Submodule.coe_sum, PR.indivisiblePairing_root,
            PR.indivisiblePairing_root, P.coe_restrictedRootPairing_root hnorm,
            P.coe_restrictedRootPairing_root hnorm, hval]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [AddSubmonoidClass.coe_nsmul, AddSubmonoidClass.coe_nsmul,
            PR.unmultipliablePairing_root, PR.indivisiblePairing_root]
        rw [hsub]
        refine sum_mem fun u hu ↦ nsmul_mem (TauCeti.root_mem_posRootCone_of_mem_posRoots Qind bInd
          ((TauCeti.mem_posRoots Qind bInd _).mpr (bInd.isPos_of_mem_support ?_))) _
        rw [b.mem_support_restrictedSimpleBase hnorm hsplit]
        have hu_mem : u ∈ bUnm.support := hu
        rw [b.mem_support_unmultipliableSimpleBase hnorm hsplit] at hu_mem
        obtain ⟨w, hw⟩ := hu_mem
        have hrt := b.unmultipliableSimpleMap_root hnorm hsplit w
        have hnotm : ¬ PR.IsMultipliableRoot w.1.1 := fun hm ↦ by
          obtain ⟨z, hz⟩ := PR.isMultipliableRoot_iff.mp hm
          have hz_mem : z ∈ PR.indivisibleRoots :=
            (PR.isReduced_iff_indivisibleRoots_eq_univ.mp hred).symm ▸ Set.mem_univ z
          exact (PR.not_isIndivisibleRoot_iff.mpr (PR.isDivisibleRoot_iff.mpr ⟨w.1.1, hz⟩))
            (PR.mem_indivisibleRoots.mp hz_mem)
        split_ifs at hrt with hm
        · exact absurd hm hnotm
        have hval_rt := congrArg (Subtype.val : P.antiFixedWeightSubmodule σ → M) hrt
        rw [PR.unmultipliablePairing_root, hw, P.coe_restrictedRootPairing_root hnorm,
          P.coe_restrictedRootPairing_root hnorm] at hval_rt
        change u.1.1 ∈ b.restrictedSimpleSet σ
        rw [hval_rt]
        exact (b.mem_support_restrictedSimpleBase hnorm hsplit w.1).mp w.2
      have h0 := TauCeti.eq_zero_of_add_eq_zero_of_mem_posRootCone Qind bInd hcone1 hcone2 (by abel)
      have hv0 := congrArg (Subtype.val : P.antiFixedWeightSubmodule σ → M) (sub_eq_zero.mp h0)
      rw [PR.indivisiblePairing_root, PR.indivisiblePairing_root,
        P.coe_restrictedRootPairing_root hnorm, P.coe_restrictedRootPairing_root hnorm] at hv0
      exact Subtype.ext (Subtype.ext hv0)
    have hv_pair_PR : PR.pairingIn ℤ v.1 Θv = 1 := by
      have heq : (PR.pairingIn ℤ v.1 Θv : K) = (Qind.pairingIn ℤ v bInd.highestRoot : K) := by
        change (algebraMap ℤ K) (PR.pairingIn ℤ v.1 Θv) =
          (algebraMap ℤ K) (Qind.pairingIn ℤ v bInd.highestRoot)
        rw [PR.algebraMap_pairingIn ℤ, Qind.algebraMap_pairingIn ℤ, ← PR.root_coroot_eq_pairing,
          ← Qind.root_coroot_eq_pairing, hΘ_ind_eq, PR.indivisiblePairing_toLinearMap,
          PR.indivisiblePairing_root, PR.indivisiblePairing_coroot]
      exact Int.cast_injective (heq.trans (by rw [hv_pair]))
    refine ⟨v, hv_supp, ?_, hv_pair_PR⟩
    rw [← hmap_pair v, hv_pair_PR, Int.cast_one]
  · obtain ⟨η, hη_eq, hη_ind⟩ := b.exists_divisible_highestRestrictedRoot hnorm hsplit hne hred
    let ηi : PR.indivisibleRoots := ⟨η, PR.mem_indivisibleRoots.mpr hη_ind⟩
    let := b.isIrreducible_indivisible_restrictedRootPairing hnorm hsplit hne
    have hη_pos : bInd.IsPos ηi := by
      rcases Base.IsPos.or_neg bInd ηi with hp | hn
      · exact hp
      · exfalso
        have hpos_m : -η.1 ∈ AddSubmonoid.closure (b.restrictedSimpleSet σ) := by
          obtain ⟨c, hc⟩ := (TauCeti.mem_posRootCone Qind bInd).mp
            (TauCeti.root_mem_posRootCone_of_mem_posRoots Qind bInd
              ((TauCeti.mem_posRoots Qind bInd _).mpr hn))
          let := Qind.indexNeg
          have hval := congrArg (Subtype.val : P.antiFixedWeightSubmodule σ → M) hc
          rw [Qind.root_neg_index, PR.indivisiblePairing_root, Submodule.coe_neg,
            P.coe_restrictedRootPairing_root hnorm, Submodule.coe_sum] at hval
          rw [hval]
          refine sum_mem fun s hs ↦ ?_
          rw [AddSubmonoidClass.coe_nsmul, PR.indivisiblePairing_root,
            P.coe_restrictedRootPairing_root hnorm]
          exact nsmul_mem (AddSubmonoid.subset_closure
            ((b.mem_support_restrictedSimpleBase hnorm hsplit s).mp hs)) _
        have hneg_Θ : -P.restrictedRoot σ b.highestRoot ∈
            AddSubmonoid.closure (b.restrictedSimpleSet σ) := by
          rw [hη_eq, two_smul, neg_add]
          exact add_mem hpos_m hpos_m
        obtain ⟨c, -, hc_eq⟩ := b.exists_root_highestRoot_eq_sum_nat
        have hpos_Θ : P.restrictedRoot σ b.highestRoot ∈
            AddSubmonoid.closure (b.restrictedSimpleSet σ) := by
          rw [P.restrictedRoot_eq_restrictedWeightMap, hc_eq, map_sum]
          refine sum_mem fun k hk ↦ ?_
          rw [map_nsmul, ← P.restrictedRoot_eq_restrictedWeightMap]
          by_cases hfix : σ.indexEquiv k = k
          · rw [(P.restrictedRoot_eq_zero_iff σ k).mpr (P.mem_fixedRoots.mpr hfix), smul_zero]
            exact zero_mem _
          · exact nsmul_mem (AddSubmonoid.subset_closure (by
              rw [restrictedSimpleSet_def]; exact ⟨k, b.mem_splitSimpleSet.mpr ⟨hk, hfix⟩, rfl⟩)) _
        exact PR.ne_zero Θv (Subtype.ext (by
          rw [P.coe_restrictedRootPairing_root hnorm]
          exact b.eq_zero_of_mem_closure_restrictedSimpleSet_and_neg hsplit hpos_Θ hneg_Θ))
    obtain ⟨c, hc⟩ := (TauCeti.mem_posRootCone Qind bInd).mp
      (TauCeti.root_mem_posRootCone_of_mem_posRoots Qind bInd
        ((TauCeti.mem_posRoots Qind bInd ηi).mpr hη_pos))
    have hnonneg : ∀ v ∈ bInd.support, 0 ≤ PR.pairingIn ℤ v.1 Θv := fun v hv ↦ by
      classical
      let u := b.unmultipliableSimpleMap hnorm hsplit ⟨v, hv⟩
      have hu_supp : u ∈ bUnm.support := (b.mem_support_unmultipliableSimpleBase hnorm hsplit u).mpr
        ⟨⟨v, hv⟩, rfl⟩
      have hu_nn := bUnm.pairingIn_highestRoot_right_nonneg (bUnm.isPos_of_mem_support hu_supp)
      have hrt := b.unmultipliableSimpleMap_root hnorm hsplit ⟨v, hv⟩
      have heq_p : (Qunm.pairingIn ℤ u bUnm.highestRoot : K) =
          if PR.IsMultipliableRoot v.1 then (2 : K) * (PR.pairingIn ℤ v.1 Θv : K)
          else (PR.pairingIn ℤ v.1 Θv : K) := by
        change (algebraMap ℤ K) (Qunm.pairingIn ℤ u bUnm.highestRoot) =
          if PR.IsMultipliableRoot v.1 then (2 : K) * (algebraMap ℤ K) (PR.pairingIn ℤ v.1 Θv)
          else (algebraMap ℤ K) (PR.pairingIn ℤ v.1 Θv)
        rw [Qunm.algebraMap_pairingIn ℤ, PR.algebraMap_pairingIn ℤ, ← Qunm.root_coroot_eq_pairing,
          ← PR.root_coroot_eq_pairing, PR.unmultipliablePairing_toLinearMap,
          PR.unmultipliablePairing_coroot, hΘ_eq_unm, hrt]
        split_ifs
        · rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
        · rfl
      split_ifs at heq_p
      · have h2 : Qunm.pairingIn ℤ u bUnm.highestRoot = 2 * PR.pairingIn ℤ v.1 Θv :=
          Int.cast_injective (α := K) (by push_cast; exact heq_p)
        dsimp only [Qunm, PR] at hu_nn h2 ⊢
        omega
      · have h1 : Qunm.pairingIn ℤ u bUnm.highestRoot = PR.pairingIn ℤ v.1 Θv :=
          Int.cast_injective heq_p
        dsimp only [Qunm, PR] at hu_nn h1 ⊢
        omega
    have hsum1 : ∑ v ∈ bInd.support, (c v : ℤ) * PR.pairingIn ℤ v.1 Θv = 1 := by
      have hpair_η : P.toLinearMap η.1 (P.restrictedCoroot σ b.highestRoot) = 1 := by
        have h2 : (2 : K) * P.toLinearMap η.1 (P.restrictedCoroot σ b.highestRoot) = 2 := by
          rw [← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul, ← hη_eq, ← hcor_Θ]
          change (P.toLinearMap Θv.1) (PR.coroot Θv : N) = 2
          rw [← P.coe_restrictedRootPairing_root hnorm Θv,
            ← P.restrictedRootPairing_toLinearMap_apply hnorm]
          exact PR.root_coroot_two Θv
        linear_combination (2 : K)⁻¹ * h2
      have hval := congrArg (Subtype.val : P.antiFixedWeightSubmodule σ → M) hc
      rw [PR.indivisiblePairing_root, P.coe_restrictedRootPairing_root hnorm, Submodule.coe_sum]
        at hval
      have heval : P.toLinearMap η.1 (P.restrictedCoroot σ b.highestRoot) =
          (((∑ v ∈ bInd.support, (c v : ℤ) * PR.pairingIn ℤ v.1 Θv : ℤ) : K)) := by
        conv_lhs => rw [hval, map_sum, LinearMap.sum_apply]
        rw [Int.cast_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [AddSubmonoidClass.coe_nsmul, PR.indivisiblePairing_root,
          P.coe_restrictedRootPairing_root hnorm, map_nsmul, LinearMap.smul_apply, ← hmap_pair v,
          nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
      rw [hpair_η, ← Int.cast_one] at heval
      exact Int.cast_injective heval.symm
    obtain ⟨v, hv, hcv⟩ : ∃ v ∈ bInd.support, (c v : ℤ) * PR.pairingIn ℤ v.1 Θv ≠ 0 := by
      by_contra! h0
      have hs0 := Finset.sum_eq_zero fun v hv ↦ h0 v hv
      omega
    have hle1 : (c v : ℤ) * PR.pairingIn ℤ v.1 Θv ≤ 1 := by
      rw [← hsum1]
      exact Finset.single_le_sum (fun u hu ↦ mul_nonneg (Nat.cast_nonneg _) (hnonneg u hu)) hv
    have hpos_v : 0 < (c v : ℤ) * PR.pairingIn ℤ v.1 Θv :=
      lt_of_le_of_ne (mul_nonneg (Nat.cast_nonneg _) (hnonneg v hv)) hcv.symm
    have hprod1 : (c v : ℤ) * PR.pairingIn ℤ v.1 Θv = 1 := by omega
    have hp1 : PR.pairingIn ℤ v.1 Θv = 1 := by
      have hc1 : 1 ≤ (c v : ℤ) := by
        by_contra! hc0
        have : (c v : ℤ) = 0 := by omega
        simp [this] at hprod1
      have hnn := hnonneg v hv
      nlinarith
    exact ⟨v, hv, by rw [← hmap_pair v, hp1, Int.cast_one], hp1⟩

omit [P.IsRootSystem] in
/-- **Indivisibility of `Θ̄^∨` in `Λ_W^∨(P_{Φ̄})`
(`thm:restricted-root-primitivity-minimality` (2))**: when `P_{Φ̄}` is not reduced of type `A₁`,
`Θ̄^∨` is primitive in `(P_{Φ̄}).coweightLattice`. -/
theorem restrictedCoroot_highestRoot_indivisible_coweightLattice {σ : P.Aut}
    (hnorm : P.IsNormalInvolution σ) (hsplit : b.IsSplitInvolution σ)
    (hne : (b.splitSimpleSet σ).Nonempty)
    (hnot_a1 : ¬ (P.restrictedRootPairing hnorm).IsReduced ∨
      2 ≤ (b.restrictedSimpleBase hnorm hsplit).support.card)
    {q : P.antiFixedCoweightSubmodule σ}
    (hq : q ∈ (P.restrictedRootPairing hnorm).coweightLattice) (n : ℤ)
    (heq : (⟨P.restrictedCoroot σ b.highestRoot,
      P.restrictedCoroot_mem_antiFixedCoweightSubmodule
        ((b.isSplitInvolution_def σ).mp hsplit).1 b.highestRoot⟩ :
        P.antiFixedCoweightSubmodule σ) = n • q) :
    IsUnit n := by
  let PR := P.restrictedRootPairing hnorm
  have hΘ_nf := b.highestRoot_mem_nonFixedRoots hsplit hne
  let Θv : P.restrictedRootSet σ :=
    ⟨P.restrictedRoot σ b.highestRoot, mem_restrictedRootSet_iff.mpr ⟨b.highestRoot, hΘ_nf, rfl⟩⟩
  have hcor_Θ : PR.coroot Θv =
      ⟨P.restrictedCoroot σ b.highestRoot, P.restrictedCoroot_mem_antiFixedCoweightSubmodule
        ((b.isSplitInvolution_def σ).mp hsplit).1 b.highestRoot⟩ :=
    Subtype.ext (P.coe_restrictedRootPairing_coroot_of_eq hnorm Θv hΘ_nf rfl)
  obtain ⟨v, -, -, hv_pair⟩ :=
    b.exists_support_pairingIn_restrictedRoot_highestRoot_eq_one hnorm hsplit hne hnot_a1
  obtain ⟨z, hz⟩ := PR.mem_coweightLattice.mp hq v.1
  have h1 : (1 : K) = (n * z : ℤ) := by
    calc (1 : K)
        = (PR.pairingIn ℤ v.1 Θv : K) := by rw [hv_pair, Int.cast_one]
      _ = PR.toLinearMap (PR.root v.1) (PR.coroot Θv) := by
            change (algebraMap ℤ K) (PR.pairingIn ℤ v.1 Θv) = _
            rw [PR.algebraMap_pairingIn ℤ, ← PR.root_coroot_eq_pairing]
      _ = (n : K) * PR.toLinearMap (PR.root v.1) q := by
            rw [hcor_Θ, heq, map_zsmul, zsmul_eq_mul]
      _ = (n * z : ℤ) := by
            rw [hz]; push_cast; rfl
  have hZ : 1 = n * z := Int.cast_injective (α := K) (by simpa using h1)
  exact isUnit_iff_exists_inv.mpr ⟨z, hZ.symm⟩

omit [P.IsRootSystem] in
/-- **Indivisibility of `2 Θ̄^∨` in `Λ_W^∨(P)` (`thm:restricted-root-primitivity-minimality` (2))**:
when `P_{Φ̄}` is not reduced of type `A₁`, `(2 : K) • Θ̄^∨` is primitive in `P.coweightLattice`. -/
theorem two_smul_restrictedCoroot_highestRoot_indivisible_coweightLattice {σ : P.Aut}
    (hnorm : P.IsNormalInvolution σ) (hsplit : b.IsSplitInvolution σ)
    (hne : (b.splitSimpleSet σ).Nonempty)
    (hnot_a1 : ¬ (P.restrictedRootPairing hnorm).IsReduced ∨
      2 ≤ (b.restrictedSimpleBase hnorm hsplit).support.card)
    {q : N} (hq : q ∈ P.coweightLattice) (n : ℤ)
    (heq : (2 : K) • P.restrictedCoroot σ b.highestRoot = n • q) :
    IsUnit n := by
  have hinv := ((b.isSplitInvolution_def σ).mp hsplit).1
  obtain ⟨v, hv_supp, hv_eval, -⟩ :=
    b.exists_support_pairingIn_restrictedRoot_highestRoot_eq_one hnorm hsplit hne hnot_a1
  have hv_mem : v.1.1 ∈ b.restrictedSimpleSet σ :=
    (b.mem_support_restrictedSimpleBase hnorm hsplit v).mp hv_supp
  rw [restrictedSimpleSet_def] at hv_mem
  obtain ⟨i, -, hi_eq⟩ := hv_mem
  have hanti : P.restrictedCoroot σ b.highestRoot ∈ P.antiFixedCoweightSubmodule σ :=
    P.restrictedCoroot_mem_antiFixedCoweightSubmodule hinv b.highestRoot
  have hσ_cor : σ.coweightEquiv (P.restrictedCoroot σ b.highestRoot) =
      -P.restrictedCoroot σ b.highestRoot :=
    P.mem_antiFixedCoweightSubmodule.mp hanti
  have hpair_σi : P.toLinearMap (P.root (σ.indexEquiv i)) (P.restrictedCoroot σ b.highestRoot) =
      -P.toLinearMap (P.root i) (P.restrictedCoroot σ b.highestRoot) := by
    have htr := σ.toLinearMap_weightEquiv (P.root i) (P.restrictedCoroot σ b.highestRoot)
    rw [Equiv.weightEquiv_apply, Hom.root_weightMap_apply P P i σ.toHom, hσ_cor, map_neg] at htr
    exact htr
  have hi_eval : P.toLinearMap (P.root i) ((2 : K) • P.restrictedCoroot σ b.highestRoot) = 1 := by
    rw [map_smul, smul_eq_mul]
    have h2 : (2 : K) * P.toLinearMap (P.root i) (P.restrictedCoroot σ b.highestRoot) =
        P.toLinearMap (P.restrictedRoot σ i) (P.restrictedCoroot σ b.highestRoot) := by
      rw [P.restrictedRoot_def, map_sub, LinearMap.sub_apply, hpair_σi, sub_neg_eq_add, two_mul]
    rw [h2, hi_eq, hv_eval]
  obtain ⟨z, hz⟩ := P.mem_coweightLattice.mp hq i
  have h1 : (1 : K) = (n * z : ℤ) := by
    calc (1 : K)
        = P.toLinearMap (P.root i) ((2 : K) • P.restrictedCoroot σ b.highestRoot) := hi_eval.symm
      _ = (n : K) * P.toLinearMap (P.root i) q := by
            rw [heq, map_zsmul, zsmul_eq_mul]
      _ = (n * z : ℤ) := by
            rw [hz]; push_cast; rfl
  have hZ : 1 = n * z := Int.cast_injective (α := K) (by simpa using h1)
  exact isUnit_iff_exists_inv.mpr ⟨z, hZ.symm⟩

end Primitivity

end Base

end RootPairing
