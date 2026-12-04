module

public import PaperLib.RepresentationTheory.BrauerConfiguration.GabrielIso
public import PaperLib.RepresentationTheory.BrauerConfiguration.ProjectiveSummand
public import PaperLib.RepresentationTheory.BrauerConfiguration.SpecialMultiserial

import PaperLib.Algebra.Algebra.Frobenius

/-!
# Orbit-Branch Uniseriality, Socle Intersections, Special Multiseriality, and Unpruned Corollaries

This module completes the projective module structure theory for pruned Brauer configuration
algebras $\Lambda_\Gamma(K)$ over a field $K$ and transports all structural theorems across the
Gabriel presentation isomorphism $\widetilde{\Lambda}_\Gamma(k) \simeqₐ[k] \Lambda_\Gamma(k)$ to
the unpruned Brauer configuration algebra $\widetilde{\Lambda}_\Gamma(k)$ for any nondegenerate
Brauer configuration $\Gamma$ on a finite angle type $H$:

1. **Orbit-chain submodule classification, uniseriality, and simple socle**:
   For every polygon $U \in \Gamma_1$ and every angle $h \in U$, the orbit-chain submodules
   $\{0\} = M_{h, 0} \subsetneq M_{h, 1} \subsetneq \dots \subsetneq M_{h, \ell(h)} = M_h$ are
   strictly ascending and exhaust all $\Lambda_\Gamma(K)$-submodules of $M_h$. Consequently $M_h$
   is uniserial, $S(U) = M_{h, 1}$ is a simple $\Lambda_\Gamma(K)$-module contained in every nonzero
   submodule of $P(U)$, and $\mathrm{soc}(P(U)) = S(U)$.
2. **Branch intersections, radical decomposition, and special multiserial / biserial structure**:
   Any two distinct angles $h_1 \neq h_2$ in $U$ satisfy $M_{h_1} \cap M_{h_2} = S(U)$, and the
   non-truncated branches at $U$ sum to $R(U) = \mathrm{rad}(P(U))$. Hence each $P(U)$ is special
   multiserial and $\Lambda_\Gamma(K)$ is left special multiserial; when $\Gamma$ is a Brauer graph
   ($\# U = 2$), each $P(U)$ is special biserial and $\Lambda_\Gamma(K)$ is left special biserial.
3. **Transported structural corollaries on $\widetilde{\Lambda}_\Gamma$**:
   Pulling back along `BrauerConfiguration.fullBrauerAlgEquiv` equips
   $\widetilde{\Lambda}_\Gamma(k)$ over any commutative ring $k$ with a canonical symmetric
   Frobenius functional `BrauerConfiguration.fullFrobeniusForm`, and over any field $K$ proves that
   $\widetilde{\Lambda}_\Gamma(K)$ is quasi-Frobenius, left special multiserial (left special
   biserial when $\Gamma$ is a Brauer graph), and has central idempotent set $\{0, 1\}$
   (equivalently $1$ is a block idempotent) if and only if $\Gamma$ is connected, with concrete
   `ℚ`-algebra witnesses on `loopBrauerGraph`, `triangleBrauerConfig`, and
   `disconnectedTwoLoopsBrauerConfig`.

## Main declarations

- Orbit-chain classification, uniseriality, and socle:
  `BrauerConfiguration.orbitChainSubmodule_strictMono`,
  `BrauerConfiguration.isSimpleModule_projSocle`,
  `BrauerConfiguration.existsUnique_orbitChainSubmodule_eq`,
  `BrauerConfiguration.isUniserial_orbitBranchSubmodule`,
  `BrauerConfiguration.projSocle_le_of_ne_bot`,
  `BrauerConfiguration.socle_projSummand`,
  `BrauerConfiguration.orbitChainSubmodule_one_eq_socle`.
- Branch intersections, radical decomposition, and multiseriality / biseriality:
  `BrauerConfiguration.orbitBranchSubmodule_inf_eq_projSocle`,
  `BrauerConfiguration.iSup_orbitBranchSubmodule_eq_projRadical`,
  `BrauerConfiguration.iSup_orbitBranchSubmodule_eq_jacobson`,
  `BrauerConfiguration.isSpecialMultiserial_projSummand`,
  `BrauerConfiguration.instIsLeftSpecialMultiserialBrauerAlgebra`,
  `BrauerConfiguration.isSpecialBiserial_projSummand`,
  `BrauerConfiguration.instIsLeftSpecialBiserialBrauerAlgebra`.
- Unpruned Brauer configuration algebra structural corollaries and witnesses:
  `BrauerConfiguration.fullFrobeniusForm`,
  `BrauerConfiguration.isFrobeniusFunctional_fullFrobeniusForm`,
  `BrauerConfiguration.isSymmetricFrobeniusFunctional_fullFrobeniusForm`,
  `BrauerConfiguration.instIsQuasiFrobeniusFullBrauerAlgebra`,
  `BrauerConfiguration.instIsLeftSpecialMultiserialFullBrauerAlgebra`,
  `BrauerConfiguration.instIsLeftSpecialBiserialFullBrauerAlgebra`,
  `BrauerConfiguration.isConnected_iff_centralIdempotents_fullBrauerAlgebra_eq_pair`,
  `BrauerConfiguration.isConnected_iff_isBlockIdempotent_one_fullBrauerAlgebra`,
  `BrauerConfiguration.isLeftSpecialBiserial_loopBrauerGraph_rat`,
  `BrauerConfiguration.isLeftSpecialBiserial_fullBrauerAlgebra_loopBrauerGraph_rat`,
  `BrauerConfiguration.isLeftSpecialMultiserial_triangleBrauerConfig_rat`,
  `BrauerConfiguration.isLeftSpecialMultiserial_fullBrauerAlgebra_triangleBrauerConfig_rat`,
  `BrauerConfiguration.centralIdempotents_fullBrauerAlgebra_loopBrauerGraph_rat`,
  `BrauerConfiguration.not_isBlockIdempotent_one_fullBrauerAlgebra_disconnectedTwoLoops_rat`.
-/

@[expose] public section

namespace BrauerConfiguration

open TauCeti

/-! ### 1. Orbit-Chain Classification, Uniserial Branches, and Simple Socle -/

section OrbitBranchAndSocle

variable (K : Type*) [Field K] {H : Type*} [Finite H] (Γ : BrauerConfiguration H)
  [Γ.IsNondegenerate] (U : Γ.Polygon)

private lemma orbitBranchSubmodule_eq_sum_orbitStepElem (h : H) (hp : Γ.polygonOf h = U)
    {x : Γ.projSummand K U} (hx : x ∈ Γ.orbitBranchSubmodule K U h hp) :
    x = ∑ r : Γ.OrbitBranchIndex h,
      (Γ.orbitBranchBasis K U h hp).repr ⟨x, hx⟩ r • Γ.orbitStepElem K U h hp r.1 := by
  have hlin := congrArg Subtype.val ((Γ.orbitBranchBasis K U h hp).sum_repr ⟨x, hx⟩)
  simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, coe_orbitBranchBasis_apply]
    using hlin.symm

/-- Strict monotonicity of the orbit chain: for any angle $h \in U$ and
$j_1 < j_2 \le \ell(h)$, $M_{h, j_1} \subsetneq M_{h, j_2}$. -/
theorem orbitChainSubmodule_strictMono (h : H) (hp : Γ.polygonOf h = U) {j₁ j₂ : ℕ}
    (hj : j₁ < j₂) (hj₂ : j₂ ≤ Γ.specialCycleLength h) :
    Γ.orbitChainSubmodule K U h hp j₁ < Γ.orbitChainSubmodule K U h hp j₂ := by
  refine lt_of_le_of_ne (Γ.orbitChainSubmodule_mono K U h hp hj.le) fun heq ↦ ?_
  have hf := congrArg
    (fun M : Submodule (Γ.BrauerAlgebra K) (Γ.projSummand K U) ↦ Module.finrank K M) heq
  rw [Γ.finrank_orbitChainSubmodule K U h hp j₁, Γ.finrank_orbitChainSubmodule K U h hp j₂] at hf
  omega

/-- The socle submodule $S(U) = K \overline{C}_U$ is a simple left $\Lambda_\Gamma(K)$-module. -/
theorem isSimpleModule_projSocle : IsSimpleModule (Γ.BrauerAlgebra K) (Γ.projSocle K U) := by
  have h1 : Module.finrank K (Γ.projSocle K U) = 1 := Γ.finrank_projSocle K U
  have hnt : Nontrivial (Submodule (Γ.BrauerAlgebra K) (Γ.projSocle K U)) := by
    refine ⟨⟨⊥, ⊤, fun hbt ↦ ?_⟩⟩
    have hmem : Γ.projSpecialCycle K U ∈ Γ.projSocle K U :=
      (Γ.mem_projSocle_iff K U).mpr ⟨1, (one_smul K _).symm⟩
    have h0 : (⟨Γ.projSpecialCycle K U, hmem⟩ : Γ.projSocle K U) ∈
        (⊥ : Submodule (Γ.BrauerAlgebra K) (Γ.projSocle K U)) := hbt ▸ Submodule.mem_top
    exact Γ.projSpecialCycle_ne_zero K U
      (congrArg Subtype.val ((Submodule.mem_bot (Γ.BrauerAlgebra K)).mp h0))
  exact
    { eq_bot_or_eq_top := fun N ↦ by
        have hle : Module.finrank K (N.restrictScalars K) ≤ 1 := by
          rw [← h1]
          exact Submodule.finrank_le (N.restrictScalars K)
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | htop
        · left
          have hbotK : N.restrictScalars K = ⊥ := Submodule.finrank_eq_zero.mp h0
          exact Submodule.ext fun x ↦ by
            simpa only [Submodule.mem_bot, Submodule.restrictScalars_mem] using
              SetLike.ext_iff.mp hbotK x
        · right
          have htopK : N.restrictScalars K = ⊤ :=
            Submodule.eq_top_of_finrank_eq (htop.trans h1.symm)
          exact Submodule.ext fun x ↦ by
            simpa only [Submodule.mem_top, Submodule.restrictScalars_mem] using
              SetLike.ext_iff.mp htopK x }

/-- **Classification of submodules of an orbit branch**: for every angle $h \in U$ (whether
non-truncated or truncated), every $\Lambda_\Gamma(K)$-submodule $N \le M_h$ equals $M_{h, j}$ for
a unique integer $0 \le j \le \ell(h)$. -/
theorem existsUnique_orbitChainSubmodule_eq (h : H) (hp : Γ.polygonOf h = U)
    {N : Submodule (Γ.BrauerAlgebra K) (Γ.projSummand K U)}
    (hN : N ≤ Γ.orbitBranchSubmodule K U h hp) :
    ∃! j : ℕ, j ≤ Γ.specialCycleLength h ∧ N = Γ.orbitChainSubmodule K U h hp j := by
  classical
  have huniq : ∀ {j₁ j₂ : ℕ}, j₁ ≤ Γ.specialCycleLength h → j₂ ≤ Γ.specialCycleLength h →
      Γ.orbitChainSubmodule K U h hp j₁ = Γ.orbitChainSubmodule K U h hp j₂ → j₁ = j₂ := by
    intro j₁ j₂ hj₁ hj₂ heq
    have hf := congrArg
      (fun M : Submodule (Γ.BrauerAlgebra K) (Γ.projSummand K U) ↦ Module.finrank K M) heq
    rw [Γ.finrank_orbitChainSubmodule K U h hp j₁, Γ.finrank_orbitChainSubmodule K U h hp j₂,
      Nat.min_eq_left hj₁, Nat.min_eq_left hj₂] at hf
    exact hf
  by_cases hbot : N = ⊥
  · refine ⟨0, ⟨Nat.zero_le _, by rw [hbot, Γ.orbitChainSubmodule_zero K U h hp]⟩, ?_⟩
    rintro j ⟨hj_le, hj_eq⟩
    exact (huniq (Nat.zero_le _) hj_le
      (by rw [Γ.orbitChainSubmodule_zero K U h hp, ← hbot, hj_eq])).symm
  · let B := Γ.orbitBranchBasis K U h hp
    let P : ℕ → Prop := fun m ↦
      ∃ (hm : 1 ≤ m ∧ m ≤ Γ.specialCycleLength h) (x : Γ.projSummand K U) (hx : x ∈ N),
        B.repr ⟨x, hN hx⟩ ⟨m, hm⟩ ≠ 0
    have hP : ∃ m, P m := by
      obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hne : B.repr ⟨x, hN hxN⟩ ≠ 0 := fun h0 ↦ hx0 <|
        congrArg Subtype.val (B.repr.injective (h0.trans (map_zero B.repr).symm))
      obtain ⟨r, hr⟩ := Finsupp.ne_iff.mp hne
      exact ⟨r.1, r.2, x, hxN, hr⟩
    let m₀ : ℕ := Nat.find hP
    obtain ⟨hm₀, x₀, hx₀N, hc₀⟩ := Nat.find_spec hP
    have hmin : ∀ (x : Γ.projSummand K U) (hx : x ∈ N) (r : Γ.OrbitBranchIndex h),
        r.1 < m₀ → B.repr ⟨x, hN hx⟩ r = 0 := fun x hx r hr ↦ by
      by_contra hne
      exact Nat.find_min hP hr ⟨r.2, x, hx, hne⟩
    let j : ℕ := Γ.specialCycleLength h + 1 - m₀
    have hj_pos : 1 ≤ j := by omega
    have hj_le : j ≤ Γ.specialCycleLength h := by omega
    have hm₀_eq : Γ.specialCycleLength h + 1 - j = m₀ := by omega
    have hle_chain : N ≤ Γ.orbitChainSubmodule K U h hp j := by
      intro x hx
      rw [orbitBranchSubmodule_eq_sum_orbitStepElem K Γ U h hp (hN hx)]
      refine Submodule.sum_mem _ fun r _ ↦ ?_
      by_cases hr : r.1 < m₀
      · rw [hmin x hx r hr, zero_smul]; exact Submodule.zero_mem _
      · refine Submodule.smul_of_tower_mem _ _ ?_
        have hr_idx : Γ.specialCycleLength h + 1 - min j (Γ.specialCycleLength h) ≤ r.1 := by
          have := r.2.1; omega
        exact Γ.orbitStepElem_mem_orbitChainSubmodule K U h hp j ⟨r.1, hr_idx, r.2.2⟩
    have hgt_mem : ∀ d : ℕ, d < Γ.specialCycleLength h - m₀ →
        Γ.orbitStepElem K U h hp (Γ.specialCycleLength h - d) ∈ N := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro hd
        set t := Γ.specialCycleLength h - d
        have hm₀_lt_t : m₀ < t := by omega
        have ht_le : t ≤ Γ.specialCycleLength h := Nat.sub_le _ _
        let b : Γ.BasisIndex :=
          .properOrbit ((Γ.σ ^ m₀) h) (t - m₀) (by omega)
            (by rw [Γ.specialCycleLength_σ_pow]; omega)
        have hbx₀ : b.toAlgebra K • x₀ ∈ N := N.smul_mem (b.toAlgebra K) hx₀N
        rw [orbitBranchSubmodule_eq_sum_orbitStepElem K Γ U h hp (hN hx₀N), Finset.smul_sum,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨m₀, hm₀⟩ : Γ.OrbitBranchIndex h))] at hbx₀
        have hrest : ∑ r ∈ Finset.univ.erase (⟨m₀, hm₀⟩ : Γ.OrbitBranchIndex h),
            b.toAlgebra K • (B.repr ⟨x₀, hN hx₀N⟩ r • Γ.orbitStepElem K U h hp r.1) ∈ N := by
          refine Submodule.sum_mem _ fun r hr ↦ ?_
          rw [smul_comm]
          by_cases hlt : r.1 < m₀
          · rw [hmin x₀ hx₀N r hlt, zero_smul]; exact Submodule.zero_mem _
          · have hgt : m₀ < r.1 := lt_of_le_of_ne (not_lt.mp hlt) fun he ↦
              (Finset.mem_erase.mp hr).1 (Subtype.ext he.symm)
            refine Submodule.smul_of_tower_mem _ _ ?_
            rw [Γ.toAlgebra_smul_orbitStepElem K U h hp (by have := r.2.1; omega) r.2.2 b]
            dsimp only [b]
            split_ifs with hcond
            · by_cases hsum : r.1 + (t - m₀) ≤ Γ.specialCycleLength h
              · have hd' : Γ.specialCycleLength h - (r.1 + (t - m₀)) < d := by omega
                have hstep := ih _ hd' (by omega)
                rwa [Nat.sub_sub_self hsum] at hstep
              · rw [Γ.orbitStepElem_of_gt K U h hp (by omega)]; exact Submodule.zero_mem _
            · exact Submodule.zero_mem _
        have hlead : b.toAlgebra K • (B.repr ⟨x₀, hN hx₀N⟩ ⟨m₀, hm₀⟩ •
            Γ.orbitStepElem K U h hp m₀) ∈ N :=
          (Submodule.add_mem_iff_left N hrest).mp hbx₀
        rw [smul_comm, Γ.properOrbit_smul_orbitStepElem K U h hp hm₀.1 hm₀_lt_t ht_le] at hlead
        have hinv := Submodule.smul_of_tower_mem N (B.repr ⟨x₀, hN hx₀N⟩ ⟨m₀, hm₀⟩)⁻¹ hlead
        rwa [inv_smul_smul₀ hc₀] at hinv
    have hm₀_mem : Γ.orbitStepElem K U h hp m₀ ∈ N := by
      have hx₀' := hx₀N
      rw [orbitBranchSubmodule_eq_sum_orbitStepElem K Γ U h hp (hN hx₀N),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨m₀, hm₀⟩ : Γ.OrbitBranchIndex h))] at hx₀'
      have hrest : ∑ r ∈ Finset.univ.erase (⟨m₀, hm₀⟩ : Γ.OrbitBranchIndex h),
          B.repr ⟨x₀, hN hx₀N⟩ r • Γ.orbitStepElem K U h hp r.1 ∈ N := by
        refine Submodule.sum_mem _ fun r hr ↦ ?_
        by_cases hlt : r.1 < m₀
        · rw [hmin x₀ hx₀N r hlt, zero_smul]; exact Submodule.zero_mem _
        · have hgt : m₀ < r.1 := lt_of_le_of_ne (not_lt.mp hlt) fun he ↦
            (Finset.mem_erase.mp hr).1 (Subtype.ext he.symm)
          refine Submodule.smul_of_tower_mem _ _ ?_
          have hstep := hgt_mem (Γ.specialCycleLength h - r.1) (by omega)
          rwa [Nat.sub_sub_self r.2.2] at hstep
      have hlead := (Submodule.add_mem_iff_left N hrest).mp hx₀'
      have hinv := Submodule.smul_of_tower_mem N (B.repr ⟨x₀, hN hx₀N⟩ ⟨m₀, hm₀⟩)⁻¹ hlead
      rwa [inv_smul_smul₀ hc₀] at hinv
    have hchain_le : Γ.orbitChainSubmodule K U h hp j ≤ N := by
      rw [Γ.orbitChainSubmodule_of_le K U h hp hj_pos hj_le, hm₀_eq, Submodule.span_le,
        Set.singleton_subset_iff]
      exact hm₀_mem
    have heqN : N = Γ.orbitChainSubmodule K U h hp j := le_antisymm hle_chain hchain_le
    refine ⟨j, ⟨hj_le, heqN⟩, ?_⟩
    rintro j' ⟨hj'_le, hj'_eq⟩
    exact (huniq hj_le hj'_le (heqN.symm.trans hj'_eq)).symm

/-- Every orbit-branch submodule $M_h$ ($h \in U$) is a uniserial left
$\Lambda_\Gamma(K)$-module. -/
theorem isUniserial_orbitBranchSubmodule (h : H) (hp : Γ.polygonOf h = U) :
    Module.IsUniserial (Γ.BrauerAlgebra K) (Γ.orbitBranchSubmodule K U h hp) := by
  refine ⟨fun N₁ N₂ ↦ ?_⟩
  let M := Γ.orbitBranchSubmodule K U h hp
  obtain ⟨j₁, ⟨_, hj₁⟩, _⟩ :=
    Γ.existsUnique_orbitChainSubmodule_eq K U h hp (Submodule.map_subtype_le M N₁)
  obtain ⟨j₂, ⟨_, hj₂⟩, _⟩ :=
    Γ.existsUnique_orbitChainSubmodule_eq K U h hp (Submodule.map_subtype_le M N₂)
  rcases le_total j₁ j₂ with hle | hle
  · left
    exact (Submodule.map_le_map_iff_of_injective M.injective_subtype N₁ N₂).mp
      (hj₁.symm ▸ hj₂.symm ▸ Γ.orbitChainSubmodule_mono K U h hp hle)
  · right
    exact (Submodule.map_le_map_iff_of_injective M.injective_subtype N₂ N₁).mp
      (hj₁.symm ▸ hj₂.symm ▸ Γ.orbitChainSubmodule_mono K U h hp hle)

/-- **Essentiality of the simple socle $S(U)$**: every nonzero $\Lambda_\Gamma(K)$-submodule of
$P(U)$ contains $S(U)$. -/
theorem projSocle_le_of_ne_bot {N : Submodule (Γ.BrauerAlgebra K) (Γ.projSummand K U)}
    (hN : N ≠ ⊥) : Γ.projSocle K U ≤ N := by
  classical
  cases nonempty_fintype H
  rw [Γ.projSocle_def K U, Submodule.span_le, Set.singleton_subset_iff]
  obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  have hx_coord : ∀ b : Γ.BasisIndex, b.sourcePolygon ≠ U → Γ.coordLinear K b x.1 = 0 :=
    (Γ.mem_projSummand_iff_coordLinear K U).mp x.2
  by_cases haug : Γ.augAlgHom K U x.1 ≠ 0
  · have hmul : Γ.polygonSpecialCycle K U • x =
        Γ.augAlgHom K U x.1 • Γ.projSpecialCycle K U := by
      apply Subtype.ext
      change Γ.polygonSpecialCycle K U * x.1 =
        Γ.augAlgHom K U x.1 • Γ.polygonSpecialCycle K U
      conv_lhs => rw [← Γ.sum_coordLinear_smul_toAlgebra K x.1]
      rw [Finset.mul_sum, Finset.sum_eq_single (.idem U)]
      · rw [mul_smul_comm, BasisIndex.toAlgebra_idem, ← augAlgHom_apply,
          ← coe_projSpecialCycle, (Γ.mem_projSummand_iff K U).mp (Γ.projSpecialCycle K U).2]
      · intro b _ hb
        cases b with
        | idem V =>
          rw [hx_coord (.idem V) (fun hVU ↦ hb (congrArg BasisIndex.idem hVU)), zero_smul, mul_zero]
        | properOrbit _ _ _ _ | specialCycle _ =>
          rw [mul_smul_comm,
            Γ.polygonSpecialCycle_mul_toAlgebra_of_ne_idem K U (fun _ he ↦ by cases he), smul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hmem := N.smul_mem (Γ.polygonSpecialCycle K U) hxN
    rw [hmul] at hmem
    have hinv := Submodule.smul_of_tower_mem N (Γ.augAlgHom K U x.1)⁻¹ hmem
    rwa [inv_smul_smul₀ haug] at hinv
  · push Not at haug
    by_cases hP : ∃ (m : ℕ) (h : H) (hm₁ : 0 < m) (hm₂ : m < Γ.specialCycleLength h),
        Γ.coordLinear K (.properOrbit h m hm₁ hm₂) x.1 ≠ 0
    · let m₀ := Nat.find hP
      obtain ⟨h₀, hm₀₁, hm₀₂, hc₀⟩ := Nat.find_spec hP
      have hp₀ : Γ.polygonOf h₀ = U := by
        by_contra hne
        exact hc₀ (hx_coord (.properOrbit h₀ m₀ hm₀₁ hm₀₂) hne)
      have hmin : ∀ (h : H) (m : ℕ) (hm₁ : 0 < m) (hm₂ : m < Γ.specialCycleLength h),
          m < m₀ → Γ.coordLinear K (.properOrbit h m hm₁ hm₂) x.1 = 0 := fun h m hm₁ hm₂ hlt ↦ by
        by_contra hne
        exact Nat.find_min hP hlt ⟨h, hm₁, hm₂, hne⟩
      let b₀ : Γ.BasisIndex := .properOrbit h₀ m₀ hm₀₁ hm₀₂
      have hmul : b₀.dual.toAlgebra K • x =
          Γ.coordLinear K b₀ x.1 • Γ.projSpecialCycle K U := by
        apply Subtype.ext
        change b₀.dual.toAlgebra K * x.1 =
          Γ.coordLinear K b₀ x.1 • Γ.polygonSpecialCycle K U
        conv_lhs => rw [← Γ.sum_coordLinear_smul_toAlgebra K x.1]
        rw [Finset.mul_sum, Finset.sum_eq_single b₀]
        · rw [mul_smul_comm]
          congr 1
          dsimp only [b₀]
          rw [BasisIndex.dual_properOrbit, Γ.properOrbit_mul_properOrbit K h₀ m₀ hm₀₁ hm₀₂
              ((Γ.σ ^ m₀) h₀) (Γ.specialCycleLength h₀ - m₀) (by omega)
              (by rw [Γ.specialCycleLength_σ_pow]; omega),
            ite_eq_left rfl, dite_eq_right (by omega), ite_eq_left (by omega), hp₀]
        · intro b _ hb
          cases b with
          | idem V =>
            by_cases hVU : V = U
            · subst hVU; rw [← augAlgHom_apply, haug, zero_smul, mul_zero]
            · rw [hx_coord (.idem V) hVU, zero_smul, mul_zero]
          | specialCycle V =>
            have hne_idem : ∀ W : Γ.Polygon, b₀.dual ≠ .idem W := fun _ he ↦ by
              dsimp only [b₀] at he; rw [BasisIndex.dual_properOrbit] at he; cases he
            rw [mul_smul_comm, BasisIndex.toAlgebra_specialCycle,
              Γ.toAlgebra_mul_polygonSpecialCycle_of_ne_idem K hne_idem V, smul_zero]
          | properOrbit h m hm₁ hm₂ =>
            by_cases hlt : m < m₀
            · rw [hmin h m hm₁ hm₂ hlt, zero_smul, mul_zero]
            · rw [mul_smul_comm]
              have hprod0 : b₀.dual.toAlgebra K *
                  (BasisIndex.properOrbit h m hm₁ hm₂).toAlgebra K = 0 := by
                dsimp only [b₀]
                rw [BasisIndex.dual_properOrbit, Γ.properOrbit_mul_properOrbit K h m hm₁ hm₂
                  ((Γ.σ ^ m₀) h₀) (Γ.specialCycleLength h₀ - m₀) (by omega)
                  (by rw [Γ.specialCycleLength_σ_pow]; omega)]
                by_cases hσ : (Γ.σ ^ m₀) h₀ = (Γ.σ ^ m) h
                · have hlen : Γ.specialCycleLength h₀ = Γ.specialCycleLength h := by
                    have hs := congrArg Γ.specialCycleLength hσ
                    rwa [Γ.specialCycleLength_σ_pow, Γ.specialCycleLength_σ_pow] at hs
                  have hmgt : m₀ < m := lt_of_le_of_ne (not_lt.mp hlt) fun hmeq ↦ by
                    subst hmeq
                    have hh : h₀ = h := (Γ.σ ^ m₀).injective hσ
                    subst hh
                    exact hb rfl
                  rw [ite_eq_left hσ, dite_eq_right (by omega), ite_eq_right (by omega)]
                · rw [ite_eq_right hσ]
              rw [hprod0, smul_zero]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have hmem := N.smul_mem (b₀.dual.toAlgebra K) hxN
      rw [hmul] at hmem
      have hinv := Submodule.smul_of_tower_mem N (Γ.coordLinear K b₀ x.1)⁻¹ hmem
      rwa [inv_smul_smul₀ hc₀] at hinv
    · push Not at hP
      have hx_eq : x = Γ.coordLinear K (.specialCycle U) x.1 • Γ.projSpecialCycle K U := by
        apply Subtype.ext
        change x.1 = Γ.coordLinear K (.specialCycle U) x.1 • Γ.polygonSpecialCycle K U
        conv_lhs => rw [← Γ.sum_coordLinear_smul_toAlgebra K x.1]
        rw [Finset.sum_eq_single (.specialCycle U)]
        · rw [BasisIndex.toAlgebra_specialCycle]
        · intro b _ hb
          cases b with
          | idem V =>
            by_cases hVU : V = U
            · subst hVU; rw [← augAlgHom_apply, haug, zero_smul]
            · rw [hx_coord (.idem V) hVU, zero_smul]
          | properOrbit h m hm₁ hm₂ =>
            rw [hP m h hm₁ hm₂, zero_smul]
          | specialCycle V =>
            rw [hx_coord (.specialCycle V) (fun hVU ↦ hb (congrArg BasisIndex.specialCycle hVU)),
              zero_smul]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have hc : Γ.coordLinear K (.specialCycle U) x.1 ≠ 0 := fun h0 ↦
        hx0 (by rw [hx_eq, h0, zero_smul])
      rw [hx_eq] at hxN
      have hinv := Submodule.smul_of_tower_mem N (Γ.coordLinear K (.specialCycle U) x.1)⁻¹ hxN
      rwa [inv_smul_smul₀ hc] at hinv

/-- **Socle of $P(U)$**: $\mathrm{soc}(P(U)) = S(U)$. -/
@[simp] theorem socle_projSummand :
    TauCeti.socle (Γ.BrauerAlgebra K) (Γ.projSummand K U) = Γ.projSocle K U := by
  refine le_antisymm (TauCeti.socle_le fun m hm ↦ ?_)
    (TauCeti.le_socle (Γ.isSimpleModule_projSocle K U))
  let _ : IsSimpleModule (Γ.BrauerAlgebra K) m := hm
  have hm_ne : m ≠ ⊥ := fun hbot ↦ by
    have : Subsingleton m :=
      ⟨fun a b ↦ Subtype.ext
        (((Submodule.mem_bot (Γ.BrauerAlgebra K)).mp (hbot ▸ a.2)).trans
          ((Submodule.mem_bot (Γ.BrauerAlgebra K)).mp (hbot ▸ b.2)).symm)⟩
    exact not_subsingleton (Submodule (Γ.BrauerAlgebra K) m) inferInstance
  have hle : Γ.projSocle K U ≤ m := Γ.projSocle_le_of_ne_bot K U hm_ne
  have hmemS : Γ.projSpecialCycle K U ∈ Γ.projSocle K U :=
    (Γ.mem_projSocle_iff K U).mpr ⟨1, (one_smul K _).symm⟩
  have hcomap_ne : (Γ.projSocle K U).comap m.subtype ≠ ⊥ := fun hbot ↦
    Γ.projSpecialCycle_ne_zero K U (congrArg Subtype.val <|
      (Submodule.eq_bot_iff _).mp hbot ⟨Γ.projSpecialCycle K U, hle hmemS⟩ hmemS)
  have htop : (Γ.projSocle K U).comap m.subtype = ⊤ := (eq_bot_or_eq_top _).resolve_left hcomap_ne
  intro x hx
  exact (htop ▸ Submodule.mem_top : (⟨x, hx⟩ : m) ∈ (Γ.projSocle K U).comap m.subtype)

/-- For every angle $h \in U$, the first orbit-chain submodule $M_{h, 1}$ equals
$\mathrm{soc}(P(U))$. -/
theorem orbitChainSubmodule_one_eq_socle (h : H) (hp : Γ.polygonOf h = U) :
    Γ.orbitChainSubmodule K U h hp 1 =
      TauCeti.socle (Γ.BrauerAlgebra K) (Γ.projSummand K U) := by
  rw [Γ.orbitChainSubmodule_one K U h hp, Γ.socle_projSummand K U]

end OrbitBranchAndSocle

/-! ### 2. Branch Intersections, Radical Decomposition, and Special Multiserial Structure -/

section MultiserialStructure

variable (K : Type*) [Field K] {H : Type*} [Finite H] (Γ : BrauerConfiguration H)
  [Γ.IsNondegenerate] (U : Γ.Polygon)

private lemma coordLinear_properOrbit_of_mem_orbitBranchSubmodule
    {h₁ h₂ : H} (hp₂ : Γ.polygonOf h₂ = U) (hne : h₁ ≠ h₂) {m : ℕ}
    (hm₁ : 0 < m) (hm₂ : m < Γ.specialCycleLength h₁) {x : Γ.projSummand K U}
    (hx : x ∈ Γ.orbitBranchSubmodule K U h₂ hp₂) :
    Γ.coordLinear K (.properOrbit h₁ m hm₁ hm₂) x.1 = 0 := by
  have hx' : x.1 = ∑ r : Γ.OrbitBranchIndex h₂,
      (Γ.orbitBranchBasis K U h₂ hp₂).repr ⟨x, hx⟩ r •
        (Γ.orbitStepElem K U h₂ hp₂ r.1 : Γ.BrauerAlgebra K) := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
      congrArg (fun z : Γ.projSummand K U ↦ z.1)
        (orbitBranchSubmodule_eq_sum_orbitStepElem K Γ U h₂ hp₂ hx)
  rw [hx', map_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [map_smul]
  by_cases hr : r.1 < Γ.specialCycleLength h₂
  · rw [Γ.orbitStepElem_of_lt K U h₂ hp₂ (by have := r.2.1; omega) hr,
      Γ.coordLinear_toAlgebra_of_ne K (fun he ↦ by cases he; exact hne rfl), smul_zero]
  · have hreq : r.1 = Γ.specialCycleLength h₂ := by have := r.2.2; omega
    rw [hreq, Γ.orbitStepElem_specialCycleLength K U h₂ hp₂, coe_projSpecialCycle,
      ← BasisIndex.toAlgebra_specialCycle,
      Γ.coordLinear_toAlgebra_of_ne K (fun he ↦ by cases he), smul_zero]

private lemma coordLinear_properOrbit_orbitBranchBasis
    (h : H) (hp : Γ.polygonOf h = U) (x : Γ.orbitBranchSubmodule K U h hp)
    (r : Γ.OrbitBranchIndex h) (hr : r.1 < Γ.specialCycleLength h) :
    Γ.coordLinear K (.properOrbit h r.1 (by have := r.2.1; omega) hr) x.1.1 =
      (Γ.orbitBranchBasis K U h hp).repr x r := by
  have hx' : x.1.1 = ∑ r' : Γ.OrbitBranchIndex h,
      (Γ.orbitBranchBasis K U h hp).repr x r' •
        (Γ.orbitStepElem K U h hp r'.1 : Γ.BrauerAlgebra K) := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
      congrArg (fun z : Γ.projSummand K U ↦ z.1)
        (orbitBranchSubmodule_eq_sum_orbitStepElem K Γ U h hp x.2)
  rw [hx', map_sum, Finset.sum_eq_single r]
  · rw [map_smul, Γ.orbitStepElem_of_lt K U h hp (by have := r.2.1; omega) hr,
      Γ.coordLinear_toAlgebra_self K, smul_eq_mul, mul_one]
  · intro r' _ hne
    rw [map_smul]
    by_cases hr' : r'.1 < Γ.specialCycleLength h
    · rw [Γ.orbitStepElem_of_lt K U h hp (by have := r'.2.1; omega) hr',
        Γ.coordLinear_toAlgebra_of_ne K
          (fun he ↦ hne (Subtype.ext (by injection he with _ h; exact h.symm))),
        smul_zero]
    · have hreq : r'.1 = Γ.specialCycleLength h := by have := r'.2.2; omega
      rw [hreq, Γ.orbitStepElem_specialCycleLength K U h hp, coe_projSpecialCycle,
        ← BasisIndex.toAlgebra_specialCycle,
        Γ.coordLinear_toAlgebra_of_ne K (fun he ↦ by cases he), smul_zero]
  · intro hnot; exact absurd (Finset.mem_univ r) hnot

/-- **Branch intersection formula**: for any two distinct angles $h_1 \neq h_2$ in $U$ (whether
non-truncated or truncated), $M_{h_1} \cap M_{h_2} = S(U)$. -/
theorem orbitBranchSubmodule_inf_eq_projSocle {h₁ h₂ : H} {hp₁ : Γ.polygonOf h₁ = U}
    {hp₂ : Γ.polygonOf h₂ = U} (hne : h₁ ≠ h₂) :
    Γ.orbitBranchSubmodule K U h₁ hp₁ ⊓ Γ.orbitBranchSubmodule K U h₂ hp₂ =
      Γ.projSocle K U := by
  refine le_antisymm (fun x hx ↦ ?_)
    (le_inf (Γ.projSocle_le_orbitBranchSubmodule K U h₁ hp₁)
      (Γ.projSocle_le_orbitBranchSubmodule K U h₂ hp₂))
  let rTop : Γ.OrbitBranchIndex h₁ := ⟨Γ.specialCycleLength h₁, Γ.specialCycleLength_pos h₁, le_rfl⟩
  rw [Γ.mem_projSocle_iff K U]
  refine ⟨(Γ.orbitBranchBasis K U h₁ hp₁).repr ⟨x, hx.1⟩ rTop, ?_⟩
  conv_lhs => rw [orbitBranchSubmodule_eq_sum_orbitStepElem K Γ U h₁ hp₁ hx.1]
  rw [Finset.sum_eq_single rTop]
  · rw [Γ.orbitStepElem_specialCycleLength K U h₁ hp₁]
  · intro r _ hrne
    have hrlt : r.1 < Γ.specialCycleLength h₁ := lt_of_le_of_ne r.2.2 fun hEq ↦
      hrne (Subtype.ext hEq)
    have hcoeff : (Γ.orbitBranchBasis K U h₁ hp₁).repr ⟨x, hx.1⟩ r = 0 := by
      rw [← coordLinear_properOrbit_orbitBranchBasis K Γ U h₁ hp₁ ⟨x, hx.1⟩ r hrlt]
      exact coordLinear_properOrbit_of_mem_orbitBranchSubmodule K Γ U hp₂ hne
        (by have := r.2.1; omega) hrlt hx.2
    rw [hcoeff, zero_smul]
  · intro hnot; exact absurd (Finset.mem_univ rTop) hnot

/-- **Radical decomposition into non-truncated orbit branches**:
$\sum_{h \in U,\, s(h)\text{ non-trunc.}} M_h = R(U)$. -/
theorem iSup_orbitBranchSubmodule_eq_projRadical :
    (⨆ h : {h : H // Γ.polygonOf h = U ∧ ¬ Γ.IsTruncated (Γ.s h)},
      Γ.orbitBranchSubmodule K U h.1 h.2.1) = Γ.projRadical K U := by
  classical
  cases nonempty_fintype H
  refine le_antisymm (iSup_le fun h ↦ Γ.orbitBranchSubmodule_le_projRadical K U h.1 h.2.1) ?_
  intro x hx
  let B := Γ.projRadicalBasis K U
  have hlin := congrArg Subtype.val (B.sum_repr ⟨x, hx⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hlin
  rw [← hlin]
  refine Submodule.sum_mem _ fun b _ ↦ Submodule.smul_of_tower_mem _ _ ?_
  rcases b with ⟨b, hs, hne⟩
  cases b with
  | idem V =>
    exact False.elim (hne (congrArg BasisIndex.idem hs))
  | properOrbit h m hm₁ hm₂ =>
    have hp : Γ.polygonOf h = U := hs
    have hnt : ¬ Γ.IsTruncated (Γ.s h) := not_isTruncated_of_lt_specialCycleLength hm₁ hm₂
    have heq : (B ⟨.properOrbit h m hm₁ hm₂, hs, hne⟩ : Γ.projSummand K U) =
        Γ.orbitStepElem K U h hp m := Subtype.ext <| by
      rw [Γ.coe_projRadicalBasis_apply K U, Γ.orbitStepElem_of_lt K U h hp hm₁ hm₂]
    rw [heq]
    refine le_iSup (fun f : {f : H // Γ.polygonOf f = U ∧ ¬ Γ.IsTruncated (Γ.s f)} ↦
      Γ.orbitBranchSubmodule K U f.1 f.2.1) ⟨h, hp, hnt⟩ ?_
    rw [Γ.orbitBranchSubmodule_def K U h hp]
    have hidx : Γ.specialCycleLength h + 1 - min (Γ.specialCycleLength h) (Γ.specialCycleLength h) ≤
        m := by omega
    exact Γ.orbitStepElem_mem_orbitChainSubmodule K U h hp (Γ.specialCycleLength h)
      ⟨m, hidx, hm₂.le⟩
  | specialCycle V =>
    have hVU : V = U := hs
    subst hVU
    have heq : (B ⟨.specialCycle V, rfl, hne⟩ : Γ.projSummand K V) = Γ.projSpecialCycle K V :=
      Subtype.ext <| by
        rw [Γ.coe_projRadicalBasis_apply K V, BasisIndex.toAlgebra_specialCycle,
          coe_projSpecialCycle]
    rw [heq]
    refine le_iSup (fun f : {f : H // Γ.polygonOf f = V ∧ ¬ Γ.IsTruncated (Γ.s f)} ↦
      Γ.orbitBranchSubmodule K V f.1 f.2.1)
      ⟨Γ.repAngle V, Γ.repAngle_polygonOf V, Γ.not_isTruncated_repAngle V⟩ ?_
    exact Γ.projSocle_le_orbitBranchSubmodule K V (Γ.repAngle V) (Γ.repAngle_polygonOf V)
      ((Γ.mem_projSocle_iff K V).mpr ⟨1, (one_smul K _).symm⟩)

/-- **Jacobson radical decomposition into non-truncated orbit branches**:
$\sum_{h \in U,\, s(h)\text{ non-trunc.}} M_h = \mathrm{rad}(P(U))$. -/
theorem iSup_orbitBranchSubmodule_eq_jacobson :
    (⨆ h : {h : H // Γ.polygonOf h = U ∧ ¬ Γ.IsTruncated (Γ.s h)},
      Γ.orbitBranchSubmodule K U h.1 h.2.1) =
      Module.jacobson (Γ.BrauerAlgebra K) (Γ.projSummand K U) := by
  rw [Γ.iSup_orbitBranchSubmodule_eq_projRadical K U, Γ.jacobson_projSummand K U]

/-- **Every projective left summand $P(U)$ is special multiserial**. -/
theorem isSpecialMultiserial_projSummand :
    Module.IsSpecialMultiserial (Γ.BrauerAlgebra K) (Γ.projSummand K U) := by
  refine Module.IsSpecialMultiserial.of_fintype
    (fun h : {h : H // Γ.polygonOf h = U ∧ ¬ Γ.IsTruncated (Γ.s h)} ↦
      Γ.orbitBranchSubmodule K U h.1 h.2.1)
    (fun h ↦ Γ.isUniserial_orbitBranchSubmodule K U h.1 h.2.1)
    (Γ.iSup_orbitBranchSubmodule_eq_jacobson K U)
    (fun h₁ h₂ hne ↦ Or.inr ?_)
  rw [Γ.orbitBranchSubmodule_inf_eq_projSocle K U (fun he ↦ hne (Subtype.ext he))]
  exact Γ.isSimpleModule_projSocle K U

end MultiserialStructure

section LeftSpecialMultiserialRing

variable (K : Type*) [Field K] {H : Type*} [Finite H] (Γ : BrauerConfiguration H)
  [Γ.IsNondegenerate]

/-- **Every nondegenerate Brauer configuration algebra $\Lambda_\Gamma(K)$ over a field $K$ is left
special multiserial**. -/
instance instIsLeftSpecialMultiserialBrauerAlgebra :
    Ring.IsLeftSpecialMultiserial (Γ.BrauerAlgebra K) := by
  classical
  cases nonempty_fintype H
  exact Ring.IsLeftSpecialMultiserial.of_fintype (Γ.vertexIdem K)
    (Γ.completeOrthogonalIdempotents_vertexIdem K)
    (Γ.isPrimitiveIdempotent_vertexIdem K)
    (fun U ↦ Γ.projSummand_def K U ▸ Γ.isSpecialMultiserial_projSummand K U)

end LeftSpecialMultiserialRing

section BrauerGraphBiserial

variable (K : Type*) [Field K] {H : Type*} [Fintype H] (Γ : BrauerConfiguration H)
  [Γ.IsBrauerGraph]

/-- **Every projective left summand $P(U)$ of a Brauer graph algebra is special biserial**. -/
theorem isSpecialBiserial_projSummand (U : Γ.Polygon) :
    Module.IsSpecialBiserial (Γ.BrauerAlgebra K) (Γ.projSummand K U) := by
  classical
  have hcard : Fintype.card {h : H // Γ.polygonOf h = U ∧ ¬ Γ.IsTruncated (Γ.s h)} ≤ 2 := by
    have hinj : Function.Injective
        (fun h : {h : H // Γ.polygonOf h = U ∧ ¬ Γ.IsTruncated (Γ.s h)} ↦
          (⟨h.1, (Γ.mem_polygonFinset_iff).mpr h.2.1⟩ : Γ.polygonFinset U)) :=
      fun _ _ he ↦ Subtype.ext (congrArg (Subtype.val : Γ.polygonFinset U → H) he)
    calc Fintype.card {h : H // Γ.polygonOf h = U ∧ ¬ Γ.IsTruncated (Γ.s h)}
        ≤ Fintype.card (Γ.polygonFinset U) := Fintype.card_le_of_injective _ hinj
      _ = (Γ.polygonFinset U).card := Fintype.card_coe _
      _ = Γ.polygonSize U := (Γ.polygonSize_def U).symm
      _ = 2 := (Γ.isEdge_iff U).mp (Γ.isEdge_of_isBrauerGraph U)
  refine Module.IsSpecialBiserial.of_card_le_two hcard
    (fun h : {h : H // Γ.polygonOf h = U ∧ ¬ Γ.IsTruncated (Γ.s h)} ↦
      Γ.orbitBranchSubmodule K U h.1 h.2.1)
    (fun h ↦ Γ.isUniserial_orbitBranchSubmodule K U h.1 h.2.1)
    (Γ.iSup_orbitBranchSubmodule_eq_jacobson K U)
    (fun h₁ h₂ hne ↦ Or.inr ?_)
  rw [Γ.orbitBranchSubmodule_inf_eq_projSocle K U (fun he ↦ hne (Subtype.ext he))]
  exact Γ.isSimpleModule_projSocle K U

/-- **Every Brauer graph algebra $\Lambda_\Gamma(K)$ over a field $K$ is left special biserial**. -/
instance instIsLeftSpecialBiserialBrauerAlgebra :
    Ring.IsLeftSpecialBiserial (Γ.BrauerAlgebra K) := by
  classical
  exact Ring.IsLeftSpecialBiserial.of_fintype (Γ.vertexIdem K)
    (Γ.completeOrthogonalIdempotents_vertexIdem K)
    (Γ.isPrimitiveIdempotent_vertexIdem K)
    (fun U ↦ Γ.projSummand_def K U ▸ Γ.isSpecialBiserial_projSummand K U)

end BrauerGraphBiserial

/-! ### 3. Transported Structural Corollaries for the Unpruned Brauer Configuration Algebra -/

section FullBrauerFrobenius

variable (k : Type*) [CommRing k] {H : Type*} [Finite H] (Γ : BrauerConfiguration H)
  [Γ.IsNondegenerate]

/-- Canonical Frobenius linear functional $\widetilde{\phi}_\Gamma := \phi_\Gamma \circ \Psi_\Gamma$
on the unpruned Brauer configuration algebra $\widetilde{\Lambda}_\Gamma(k)$ obtained by pulling
back `BrauerConfiguration.frobeniusForm` along `BrauerConfiguration.fullBrauerAlgEquiv`. -/
noncomputable def fullFrobeniusForm : Γ.FullBrauerAlgebra k →ₗ[k] k :=
  (Γ.frobeniusForm k).comp (Γ.fullBrauerAlgEquiv k).toLinearMap

/-- Definitional unfolding of `BrauerConfiguration.fullFrobeniusForm`. -/
lemma fullFrobeniusForm_def :
    Γ.fullFrobeniusForm k = (Γ.frobeniusForm k).comp (Γ.fullBrauerAlgEquiv k).toLinearMap :=
  rfl

/-- Pointwise evaluation of `BrauerConfiguration.fullFrobeniusForm` along
`BrauerConfiguration.fullBrauerAlgEquiv`. -/
@[simp, grind =] theorem fullFrobeniusForm_apply (x : Γ.FullBrauerAlgebra k) :
    Γ.fullFrobeniusForm k x = Γ.frobeniusForm k (Γ.fullBrauerAlgEquiv k x) := rfl

/-- Over any commutative ring $k$, `BrauerConfiguration.fullFrobeniusForm` is a Frobenius
functional on $\widetilde{\Lambda}_\Gamma(k)$. -/
theorem isFrobeniusFunctional_fullFrobeniusForm :
    (Γ.fullFrobeniusForm k).IsFrobeniusFunctional :=
  (Γ.isFrobeniusFunctional_frobeniusForm k).comp_algEquiv (Γ.fullBrauerAlgEquiv k)

/-- Over any commutative ring $k$, `BrauerConfiguration.fullFrobeniusForm` is a symmetric Frobenius
functional on $\widetilde{\Lambda}_\Gamma(k)$. -/
theorem isSymmetricFrobeniusFunctional_fullFrobeniusForm :
    (Γ.fullFrobeniusForm k).IsSymmetricFrobeniusFunctional :=
  (Γ.isSymmetricFrobeniusFunctional_frobeniusForm k).comp_algEquiv (Γ.fullBrauerAlgEquiv k)

end FullBrauerFrobenius

section FullBrauerFieldCorollaries

variable (K : Type*) [Field K] {H : Type*} [Finite H] (Γ : BrauerConfiguration H)
  [Γ.IsNondegenerate]

/-- **Quasi-Frobenius structure on $\widetilde{\Lambda}_\Gamma(K)$**: over any field $K$, the
unpruned Brauer configuration algebra of a nondegenerate Brauer configuration is quasi-Frobenius. -/
instance instIsQuasiFrobeniusFullBrauerAlgebra :
    Ring.IsQuasiFrobenius (Γ.FullBrauerAlgebra K) :=
  ((Γ.fullBrauerAlgEquiv K).toRingEquiv.isQuasiFrobenius_iff).mpr inferInstance

/-- **Special multiseriality of $\widetilde{\Lambda}_\Gamma(K)$**: over any field $K$, the unpruned
Brauer configuration algebra of a nondegenerate Brauer configuration is left special multiserial. -/
instance instIsLeftSpecialMultiserialFullBrauerAlgebra :
    Ring.IsLeftSpecialMultiserial (Γ.FullBrauerAlgebra K) :=
  ((Γ.fullBrauerAlgEquiv K).toRingEquiv.isLeftSpecialMultiserial_iff).mpr inferInstance

/-- **Connectedness via central idempotents of $\widetilde{\Lambda}_\Gamma(K)$**: over any field
$K$, $\Gamma$ is connected if and only if $\widetilde{\Lambda}_\Gamma(K)$ has central idempotent
set $\{0, 1\}$. -/
theorem isConnected_iff_centralIdempotents_fullBrauerAlgebra_eq_pair :
    Γ.IsConnected ↔ centralIdempotents (Γ.FullBrauerAlgebra K) = {0, 1} := by
  let e := (Γ.fullBrauerAlgEquiv K).toRingEquiv
  have himg : (e : Γ.FullBrauerAlgebra K → Γ.BrauerAlgebra K) ''
      centralIdempotents (Γ.FullBrauerAlgebra K) = centralIdempotents (Γ.BrauerAlgebra K) :=
    Set.ext fun y ↦ ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ e.map_mem_centralIdempotents hx,
      fun hy ↦ ⟨e.symm y, e.symm.map_mem_centralIdempotents hy, e.apply_symm_apply y⟩⟩
  rw [Γ.isConnected_iff_centralIdempotents_eq_pair K, ← himg]
  simpa [Set.image_pair] using
    e.injective.image_injective.eq_iff (a := centralIdempotents _) (b := {0, 1})

/-- **Connectedness via block idempotency of $1 \in \widetilde{\Lambda}_\Gamma(K)$**: over any field
$K$, $\Gamma$ is connected if and only if $1$ is a block idempotent of
$\widetilde{\Lambda}_\Gamma(K)$. -/
theorem isConnected_iff_isBlockIdempotent_one_fullBrauerAlgebra :
    Γ.IsConnected ↔ Ring.IsBlockIdempotent (1 : Γ.FullBrauerAlgebra K) := by
  rw [Γ.isConnected_iff_isBlockIdempotent_one K,
    ← map_one (Γ.fullBrauerAlgEquiv K).toRingEquiv,
    (Γ.fullBrauerAlgEquiv K).toRingEquiv.isBlockIdempotent_iff]

end FullBrauerFieldCorollaries

section FullBrauerGraphCorollaries

variable (K : Type*) [Field K] {H : Type*} [Fintype H] (Γ : BrauerConfiguration H)
  [Γ.IsBrauerGraph]

/-- **Special biseriality of $\widetilde{\Lambda}_\Gamma(K)$ for Brauer graphs**: over any field
$K$, the unpruned Brauer graph algebra of a Brauer graph is left special biserial. -/
instance instIsLeftSpecialBiserialFullBrauerAlgebra :
    Ring.IsLeftSpecialBiserial (Γ.FullBrauerAlgebra K) :=
  ((Γ.fullBrauerAlgEquiv K).toRingEquiv.isLeftSpecialBiserial_iff).mpr inferInstance

end FullBrauerGraphCorollaries

/-! ### 4. Concrete Witnesses -/

section ConcreteWitnesses

/-- Concrete witness on `loopBrauerGraph`: `loopBrauerGraph.BrauerAlgebra ℚ` is left special
biserial. -/
theorem isLeftSpecialBiserial_loopBrauerGraph_rat :
    Ring.IsLeftSpecialBiserial (loopBrauerGraph.BrauerAlgebra ℚ) := inferInstance

/-- Concrete witness on `loopBrauerGraph`: `loopBrauerGraph.FullBrauerAlgebra ℚ` is left special
biserial. -/
theorem isLeftSpecialBiserial_fullBrauerAlgebra_loopBrauerGraph_rat :
    Ring.IsLeftSpecialBiserial (loopBrauerGraph.FullBrauerAlgebra ℚ) := inferInstance

/-- Concrete witness on `triangleBrauerConfig`: `triangleBrauerConfig.BrauerAlgebra ℚ` is left
special multiserial. -/
theorem isLeftSpecialMultiserial_triangleBrauerConfig_rat :
    Ring.IsLeftSpecialMultiserial (triangleBrauerConfig.BrauerAlgebra ℚ) := inferInstance

/-- Concrete witness on `triangleBrauerConfig`: `triangleBrauerConfig.FullBrauerAlgebra ℚ` is left
special multiserial. -/
theorem isLeftSpecialMultiserial_fullBrauerAlgebra_triangleBrauerConfig_rat :
    Ring.IsLeftSpecialMultiserial (triangleBrauerConfig.FullBrauerAlgebra ℚ) := inferInstance

/-- Concrete connectedness witness on `loopBrauerGraph.FullBrauerAlgebra ℚ`: its central idempotents
are `{0, 1}`. -/
theorem centralIdempotents_fullBrauerAlgebra_loopBrauerGraph_rat :
    centralIdempotents (loopBrauerGraph.FullBrauerAlgebra ℚ) = {0, 1} :=
  (loopBrauerGraph.isConnected_iff_centralIdempotents_fullBrauerAlgebra_eq_pair ℚ).mp inferInstance

/-- Concrete negative block-idempotency witness on `disconnectedTwoLoopsBrauerConfig`: $1$ is not a
block idempotent of `disconnectedTwoLoopsBrauerConfig.FullBrauerAlgebra ℚ`. -/
theorem not_isBlockIdempotent_one_fullBrauerAlgebra_disconnectedTwoLoops_rat :
    ¬ Ring.IsBlockIdempotent (1 : disconnectedTwoLoopsBrauerConfig.FullBrauerAlgebra ℚ) :=
  fun h ↦ not_isConnected_disconnectedTwoLoopsBrauerConfig
    ((disconnectedTwoLoopsBrauerConfig.isConnected_iff_isBlockIdempotent_one_fullBrauerAlgebra
      ℚ).mpr h)

end ConcreteWitnesses

end BrauerConfiguration
