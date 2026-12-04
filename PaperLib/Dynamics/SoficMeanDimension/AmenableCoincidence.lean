module

public import PaperLib.Dynamics.SoficMeanDimension.AmenableUpperBound

/-!
# Hanfeng Li's Amenable Equivalence Theorem

This module completes the proof of Hanfeng Li's equivalence theorem (2013) showing that for every
continuous action of an infinite countable discrete amenable group $G$ on a nonempty compact
metrizable space $X$, the sofic mean dimension $\mathrm{mdim}_\Sigma(X, G)$ along any sequential
sofic approximation $\Sigma = ((d_i), (\sigma_i))$ coincides with the classical amenable mean
topological dimension $\mathrm{mdim}(X, G)$.

## Main declarations

- `Dynamics.meanDim_le_soficMeanDim`: infinite amenable lower bound
  $\mathrm{mdim}(X, G) \le \mathrm{mdim}_\Sigma(X, G)$ via multiscale greedy quasitilings and
  disjoint right-translate Følner packing.
- `Dynamics.soficMeanDim_eq_meanDim`: Hanfeng Li's coincidence theorem
  $\mathrm{mdim}_\Sigma(X, G) = \mathrm{mdim}(X, G)$ for infinite countable discrete amenable
  groups.
-/

@[expose] public section

open Filter Function Set Topology
open scoped BigOperators ENNReal NNReal Pointwise symmDiff Topology

namespace Dynamics

section AmenableLowerBound

private noncomputable def extendFinsetLeftMulPerm {G : Type*} [Group G] [DecidableEq G]
    (S₀ : Finset G) (g : G) : Equiv.Perm (Fin S₀.card) := by
  let eS : Fin S₀.card ≃ S₀ := (Fintype.equivFinOfCardEq (Fintype.card_coe S₀)).symm
  let P : Fin S₀.card → Prop := fun i ↦ g * (eS i).1 ∈ S₀
  let Q : Fin S₀.card → Prop := fun j ↦ g⁻¹ * (eS j).1 ∈ S₀
  let f : {i : Fin S₀.card // P i} ≃ {j : Fin S₀.card // Q j} :=
    { toFun := fun i ↦ ⟨eS.symm ⟨g * (eS i.1).1, i.2⟩, by simp [Q]⟩
      invFun := fun j ↦ ⟨eS.symm ⟨g⁻¹ * (eS j.1).1, j.2⟩, by simp [P]⟩
      left_inv := fun i ↦ Subtype.ext (by simp)
      right_inv := fun j ↦ Subtype.ext (by simp) }
  have hcardNot : Fintype.card {i : Fin S₀.card // ¬ P i} =
      Fintype.card {j : Fin S₀.card // ¬ Q j} := by
    have h1 := Fintype.card_subtype_compl P
    have h2 := Fintype.card_subtype_compl Q
    have hPQ : Fintype.card {i : Fin S₀.card // P i} = Fintype.card {j : Fin S₀.card // Q j} :=
      Fintype.card_congr f
    omega
  exact (Equiv.sumCompl P).symm.trans
    ((Equiv.sumCongr f (Fintype.equivOfCardEq hcardNot)).trans (Equiv.sumCompl Q))

private lemma extendFinsetLeftMulPerm_apply {G : Type*} [Group G] [DecidableEq G]
    (S₀ : Finset G) (g : G) (i : Fin S₀.card)
    (hi : g * Subtype.val ((Fintype.equivFinOfCardEq (Fintype.card_coe S₀)).symm i) ∈ S₀) :
    extendFinsetLeftMulPerm S₀ g i =
      Fintype.equivFinOfCardEq (Fintype.card_coe S₀)
        (⟨g * Subtype.val ((Fintype.equivFinOfCardEq (Fintype.card_coe S₀)).symm i), hi⟩ : S₀) := by
  dsimp [extendFinsetLeftMulPerm, Equiv.trans_apply]
  rw [Equiv.sumCompl_symm_apply_of_pos
    (p := fun k : Fin S₀.card ↦
      g * Subtype.val ((Fintype.equivFinOfCardEq (Fintype.card_coe S₀)).symm k) ∈ S₀) hi]
  rfl

private lemma enat_sum_ne_top {ι : Type*} (s : Finset ι) (f : ι → ℕ∞)
    (hf : ∀ i ∈ s, f i ≠ ⊤) : (∑ i ∈ s, f i) ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact WithTop.add_ne_top.mpr ⟨hf a (Finset.mem_insert_self a s),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩

private lemma enat_toNat_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ∞)
    (hf : ∀ i ∈ s, f i ≠ ⊤) : (∑ i ∈ s, f i).toNat = ∑ i ∈ s, (f i).toNat := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : f a ≠ ⊤ := hf a (Finset.mem_insert_self a s)
    have hfs : (∑ x ∈ s, f x) ≠ ⊤ :=
      enat_sum_ne_top s f fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ENat.toNat_add hfa hfs,
      ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)]

private lemma widimWith_groupDynDist_toNat_le_of_quasitiling {G X : Type*} [Group G] [DecidableEq G]
    [TopologicalSpace X] [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {ρ : X → X → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ) {ε : ℝ} (hε : 0 < ε)
    {S₀ S_rem : Finset G} (hS₀_ne : S₀.Nonempty) {m R : ℕ} {idx : Fin m → Fin R}
    {H : Fin R → Finset G} {D' T_tile : Fin m → Finset G}
    (hD'_sub : ∀ t, D' t ⊆ H (idx t))
    (hT_shift : ∀ t, widimWith (groupDynDist G ρ (T_tile t)) ε =
      widimWith (groupDynDist G ρ (D' t)) ε)
    (hS₀_cov : S₀ ⊆ S_rem ∪ Finset.univ.biUnion T_tile)
    {N_Q : ℕ} (h_sing_le : ∀ g : G, (widimWith (groupDynDist G ρ ({g} : Finset G)) ε).toNat ≤ N_Q)
    {η_cov γ δ : ℝ} {c : ℝ≥0} (hγ : 0 < γ) (hη_nn : 0 ≤ η_cov) (hδ_lt_one : δ < 1)
    (hrem_card : (S_rem.card : ℝ) ≤ η_cov * (S₀.card : ℝ))
    (hη_N : η_cov * ((N_Q : ℝ) + 1) ≤ γ / 4)
    (hH_dim : ∀ r : Fin R,
      ((widimWith (groupDynDist G ρ (H r)) ε).toNat : ℝ) < ((c : ℝ) + γ) * ((H r).card : ℝ))
    (hsum_H : (1 - δ) * ∑ t : Fin m, ((H (idx t)).card : ℝ) ≤ (S₀.card : ℝ))
    (hcγ_div : ((c : ℝ) + γ) / (1 - δ) ≤ (c : ℝ) + 3 * γ / 2) :
    ((widimWith (groupDynDist G ρ S₀) ε).toNat : ℝ) ≤ ((c : ℝ) + 7 * γ / 4) * (S₀.card : ℝ) := by
  let sing : G → Finset G := fun x ↦ {x}
  have hgd_mono : ∀ {A B : Finset G}, A ⊆ B → ∀ x y : X,
      groupDynDist G ρ A x y ≤ groupDynDist G ρ B x y := by
    intro A B hAB x y
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · rw [groupDynDist_empty]
      rcases B.eq_empty_or_nonempty with rfl | hBne
      · simp
      · exact (hρ.nonneg _ _).trans (le_groupDynDist_of_mem ρ hBne.choose_spec x y)
    · exact groupDynDist_mono ρ hAne hAB x y
  have hwidim_gd_ne_top : ∀ A : Finset G, widimWith (groupDynDist G ρ A) ε ≠ ⊤ := by
    intro A
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · have h0 : widimWith (groupDynDist G ρ (∅ : Finset G)) ε ≤ (0 : ℕ∞) :=
        sInf_le ⟨PUnit, inferInstance, inferInstance, inferInstance, inferInstance,
          fun _ ↦ PUnit.unit, ⟨continuous_const, fun _ _ _ ↦ by simp [hε]⟩,
          coveringDim_le_iff.mpr (hasCoveringDimLE_zero_of_subsingleton PUnit)⟩
      exact (lt_of_le_of_lt h0 (by simp)).ne
    · exact (widimWith_lt_top (hρ.groupDynDist hAne) hε).ne
  have hmono1 : (widimWith (groupDynDist G ρ S₀) ε).toNat ≤
      (widimWith (groupDynDist G ρ (S_rem ∪ Finset.univ.biUnion T_tile)) ε).toNat :=
    ENat.toNat_le_toNat
      (widimWith_le_of_distanceIncreasing continuous_id fun x y ↦ hgd_mono hS₀_cov x y)
      (widimWith_lt_top (hρ.groupDynDist (hS₀_ne.mono hS₀_cov)) hε).ne
  have hsubadd1 :
      (widimWith (groupDynDist G ρ (S_rem ∪ Finset.univ.biUnion T_tile)) ε).toNat ≤
      (widimWith (groupDynDist G ρ S_rem) ε).toNat +
        (widimWith (groupDynDist G ρ (Finset.univ.biUnion T_tile)) ε).toNat := by
    have hle := widimWith_groupDynDist_union_le hρ S_rem (Finset.univ.biUnion T_tile) hε
    have htop1 := hwidim_gd_ne_top S_rem
    have htop2 := hwidim_gd_ne_top (Finset.univ.biUnion T_tile)
    calc (widimWith (groupDynDist G ρ (S_rem ∪ Finset.univ.biUnion T_tile)) ε).toNat
        ≤ (widimWith (groupDynDist G ρ S_rem) ε +
            widimWith (groupDynDist G ρ (Finset.univ.biUnion T_tile)) ε).toNat :=
          ENat.toNat_le_toNat hle (WithTop.add_ne_top.mpr ⟨htop1, htop2⟩)
      _ = (widimWith (groupDynDist G ρ S_rem) ε).toNat +
            (widimWith (groupDynDist G ρ (Finset.univ.biUnion T_tile)) ε).toNat :=
          ENat.toNat_add htop1 htop2
  have hrem_dim : ((widimWith (groupDynDist G ρ S_rem) ε).toNat : ℝ) ≤
      (γ / 4) * (S₀.card : ℝ) := by
    have hbi : (widimWith (groupDynDist G ρ (S_rem.biUnion sing)) ε).toNat ≤
        ∑ g ∈ S_rem, (widimWith (groupDynDist G ρ (sing g)) ε).toNat := by
      have hle := widimWith_groupDynDist_biUnion_le hρ S_rem sing hε
      have htop_sum := enat_sum_ne_top S_rem
        (fun g : G ↦ widimWith (groupDynDist G ρ (sing g)) ε)
        fun g _ ↦ hwidim_gd_ne_top (sing g)
      calc (widimWith (groupDynDist G ρ (S_rem.biUnion sing)) ε).toNat
          ≤ (∑ g ∈ S_rem, widimWith (groupDynDist G ρ (sing g)) ε).toNat :=
            ENat.toNat_le_toNat hle htop_sum
        _ = ∑ g ∈ S_rem, (widimWith (groupDynDist G ρ (sing g)) ε).toNat :=
            enat_toNat_sum S_rem
              (fun g : G ↦ widimWith (groupDynDist G ρ (sing g)) ε)
              fun g _ ↦ hwidim_gd_ne_top (sing g)
    have heq_bi : S_rem.biUnion sing = S_rem := by ext g; simp [sing]
    rw [heq_bi] at hbi
    have hreal : ((widimWith (groupDynDist G ρ S_rem) ε).toNat : ℝ) ≤
        (S_rem.card : ℝ) * (N_Q : ℝ) := by
      calc ((widimWith (groupDynDist G ρ S_rem) ε).toNat : ℝ)
          ≤ ∑ g ∈ S_rem, ((widimWith (groupDynDist G ρ (sing g)) ε).toNat : ℝ) := by
            exact_mod_cast hbi
        _ ≤ ∑ _g ∈ S_rem, (N_Q : ℝ) :=
            Finset.sum_le_sum fun g _ ↦ Nat.cast_le.mpr (h_sing_le g)
        _ = (S_rem.card : ℝ) * (N_Q : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hNQ_le : (N_Q : ℝ) ≤ (N_Q : ℝ) + 1 := by linarith
    calc ((widimWith (groupDynDist G ρ S_rem) ε).toNat : ℝ)
        ≤ (S_rem.card : ℝ) * (N_Q : ℝ) := hreal
      _ ≤ (η_cov * (S₀.card : ℝ)) * ((N_Q : ℝ) + 1) :=
          mul_le_mul hrem_card hNQ_le (Nat.cast_nonneg _)
            (mul_nonneg hη_nn (Nat.cast_nonneg _))
      _ = (η_cov * ((N_Q : ℝ) + 1)) * (S₀.card : ℝ) := by ring
      _ ≤ (γ / 4) * (S₀.card : ℝ) := mul_le_mul_of_nonneg_right hη_N (Nat.cast_nonneg _)
  have htiles_dim : ((widimWith (groupDynDist G ρ (Finset.univ.biUnion T_tile)) ε).toNat : ℝ) ≤
      ((c : ℝ) + 3 * γ / 2) * (S₀.card : ℝ) := by
    have hbi : (widimWith (groupDynDist G ρ (Finset.univ.biUnion T_tile)) ε).toNat ≤
        ∑ t : Fin m, (widimWith (groupDynDist G ρ (T_tile t)) ε).toNat := by
      have hle := widimWith_groupDynDist_biUnion_le hρ Finset.univ T_tile hε
      have htop_sum := enat_sum_ne_top (Finset.univ : Finset (Fin m))
        (fun t : Fin m ↦ widimWith (groupDynDist G ρ (T_tile t)) ε)
        fun t _ ↦ hwidim_gd_ne_top (T_tile t)
      calc (widimWith (groupDynDist G ρ (Finset.univ.biUnion T_tile)) ε).toNat
          ≤ (∑ t : Fin m, widimWith (groupDynDist G ρ (T_tile t)) ε).toNat :=
            ENat.toNat_le_toNat hle htop_sum
        _ = ∑ t : Fin m, (widimWith (groupDynDist G ρ (T_tile t)) ε).toNat :=
            enat_toNat_sum (Finset.univ : Finset (Fin m))
              (fun t : Fin m ↦ widimWith (groupDynDist G ρ (T_tile t)) ε)
              fun t _ ↦ hwidim_gd_ne_top (T_tile t)
    have htile_le : ∀ t : Fin m,
        ((widimWith (groupDynDist G ρ (T_tile t)) ε).toNat : ℝ) ≤
          ((c : ℝ) + γ) * ((H (idx t)).card : ℝ) := fun t ↦ by
      have hsub_H : widimWith (groupDynDist G ρ (D' t)) ε ≤
          widimWith (groupDynDist G ρ (H (idx t))) ε :=
        widimWith_le_of_distanceIncreasing continuous_id fun x y ↦ hgd_mono (hD'_sub t) x y
      have hnat_le : (widimWith (groupDynDist G ρ (T_tile t)) ε).toNat ≤
          (widimWith (groupDynDist G ρ (H (idx t))) ε).toNat :=
        ENat.toNat_le_toNat ((hT_shift t).trans_le hsub_H) (hwidim_gd_ne_top (H (idx t)))
      exact (Nat.cast_le.mpr hnat_le).trans (hH_dim (idx t)).le
    have hsum_H_div : ∑ t : Fin m, ((H (idx t)).card : ℝ) ≤ (S₀.card : ℝ) / (1 - δ) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hcγ_nn : 0 ≤ (c : ℝ) + γ := by
      have hc0 : (0 : ℝ) ≤ (c : ℝ) := NNReal.coe_nonneg c
      linarith
    calc ((widimWith (groupDynDist G ρ (Finset.univ.biUnion T_tile)) ε).toNat : ℝ)
        ≤ ∑ t : Fin m, ((widimWith (groupDynDist G ρ (T_tile t)) ε).toNat : ℝ) := by
          exact_mod_cast hbi
      _ ≤ ∑ t : Fin m, ((c : ℝ) + γ) * ((H (idx t)).card : ℝ) :=
          Finset.sum_le_sum fun t _ ↦ htile_le t
      _ = ((c : ℝ) + γ) * ∑ t : Fin m, ((H (idx t)).card : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ ((c : ℝ) + γ) * ((S₀.card : ℝ) / (1 - δ)) :=
          mul_le_mul_of_nonneg_left hsum_H_div hcγ_nn
      _ = (((c : ℝ) + γ) / (1 - δ)) * (S₀.card : ℝ) := by ring
      _ ≤ ((c : ℝ) + 3 * γ / 2) * (S₀.card : ℝ) :=
          mul_le_mul_of_nonneg_right hcγ_div (Nat.cast_nonneg _)
  have hreal_subadd : ((widimWith (groupDynDist G ρ S₀) ε).toNat : ℝ) ≤
      ((widimWith (groupDynDist G ρ S_rem) ε).toNat : ℝ) +
        ((widimWith (groupDynDist G ρ (Finset.univ.biUnion T_tile)) ε).toNat : ℝ) := by
    exact_mod_cast hmono1.trans hsubadd1
  linarith

private lemma exists_folner_tower_of_forall_lt {G : Type*} [Group G] [DecidableEq G]
    {P : Finset G → Prop} {δ : ℝ} (hδ : 0 < δ)
    (hstep : ∀ (K : Finset G) (θ : ℝ), 0 < θ →
      ∃ H : Finset G, H.Nonempty ∧ Group.IsFolnerInvariant K θ H ∧ P H) (k : ℕ) :
    ∃ H : Fin k → Finset G,
      (∀ r : Fin k, (H r).Nonempty) ∧
      (∀ r : Fin k, P (H r)) ∧
      (∀ r j : Fin k, j < r →
        ((((H j)⁻¹ * H r) \ H r).card : ℝ) ≤ (δ ^ 2 / 2) * ((H r).card : ℝ)) := by
  induction k with
  | zero => exact ⟨Fin.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0⟩
  | succ k ih =>
    obtain ⟨H₀, hH₀_ne, hH₀_P, hH₀_nest⟩ := ih
    let K_k : Finset G := insert 1 (Finset.univ.biUnion fun j : Fin k ↦ H₀ j)
    let sumH : ℝ := ∑ j : Fin k, ((H₀ j).card : ℝ)
    have hsumH_nn : 0 ≤ sumH := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    let θ_k : ℝ := δ ^ 2 / (2 * (sumH + 1))
    have hθ_pos : 0 < θ_k := by dsimp [θ_k]; positivity
    obtain ⟨Hk, hHk_ne, hHk_inv, hHk_P⟩ := hstep K_k θ_k hθ_pos
    refine ⟨Fin.snoc H₀ Hk, ?_, ?_, ?_⟩
    · intro r; refine Fin.lastCases ?_ (fun j ↦ ?_) r
      · simpa using hHk_ne
      · simpa using hH₀_ne j
    · intro r; refine Fin.lastCases ?_ (fun j ↦ ?_) r
      · simpa using hHk_P
      · simpa using hH₀_P j
    · intro r j
      refine Fin.lastCases ?_ (fun i ↦ ?_) r
      · simp only [Fin.snoc_last]
        induction j using Fin.lastCases with
        | last => intro hjr; exact False.elim (lt_irrefl _ hjr)
        | cast j₀ =>
          intro _
          simp only [Fin.snoc_castSucc]
          have hsub_bi : ((H₀ j₀)⁻¹ * Hk) \ Hk ⊆
              (H₀ j₀)⁻¹.biUnion fun g ↦ (g • Hk) \ Hk := fun x hx ↦ by
            rcases Finset.mem_sdiff.mp hx with ⟨hxmul, hxnot⟩
            rcases Finset.mem_mul.mp hxmul with ⟨g, hg, y, hy, rfl⟩
            exact Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_sdiff.mpr
              ⟨Finset.mem_smul_finset.mpr ⟨y, hy, rfl⟩, hxnot⟩⟩
          have hcard_bi : ((((H₀ j₀)⁻¹ * Hk) \ Hk).card : ℝ) ≤
              ((H₀ j₀).card : ℝ) * (θ_k * (Hk.card : ℝ)) := by
            have h1 : (((H₀ j₀)⁻¹ * Hk) \ Hk).card ≤ ∑ g ∈ (H₀ j₀)⁻¹, ((g • Hk) \ Hk).card :=
              (Finset.card_le_card hsub_bi).trans Finset.card_biUnion_le
            have h2 : ∑ g ∈ (H₀ j₀)⁻¹, (((g • Hk) \ Hk).card : ℝ) ≤
                ∑ _g ∈ (H₀ j₀)⁻¹, θ_k * (Hk.card : ℝ) := by
              refine Finset.sum_le_sum fun g hg ↦ ?_
              have hginv : g⁻¹ ∈ H₀ j₀ := by
                simpa using Finset.inv_mem_inv hg
              have hginvK : g⁻¹ ∈ K_k := Finset.mem_insert_of_mem
                (Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀, hginv⟩)
              have hsym := hHk_inv.ncard_sdiff_lt (Finset.mem_insert_self 1 _) hginvK
              have hinj_nat : ((g • Hk) \ Hk).card ≤ (Hk \ (g⁻¹ • Hk)).card := by
                refine Finset.card_le_card_of_injOn (fun x ↦ g⁻¹ * x) (fun x hx ↦ ?_)
                  (fun _ _ _ _ heq ↦ mul_left_cancel heq)
                rcases Finset.mem_sdiff.mp hx with ⟨hxg, hxnot⟩
                rcases Finset.mem_smul_finset.mp hxg with ⟨y, hyHk, rfl⟩
                dsimp only
                rw [smul_eq_mul, inv_mul_cancel_left]
                refine Finset.mem_sdiff.mpr ⟨hyHk, fun hy_smul ↦ hxnot ?_⟩
                rcases Finset.mem_smul_finset.mp hy_smul with ⟨z, hzHk, hgz⟩
                rw [← hgz, smul_inv_smul]
                exact hzHk
              have hncard_eq :
                  ((Hk \ (g⁻¹ • Hk)).card : ℝ) =
                    (((Hk : Set G) \ g⁻¹ • (Hk : Set G)).ncard : ℝ) := by
                have hcoe :
                    (((Hk \ (g⁻¹ • Hk) : Finset G) : Set G)) =
                      (Hk : Set G) \ g⁻¹ • (Hk : Set G) := by
                  simp [Finset.coe_sdiff, Finset.coe_smul_finset]
                rw [← hcoe, Set.ncard_coe_finset]
              exact ((Nat.cast_le.mpr hinj_nat).trans_eq hncard_eq).trans hsym.le
            have h3 : (∑ _g ∈ (H₀ j₀)⁻¹, θ_k * (Hk.card : ℝ)) =
                ((H₀ j₀).card : ℝ) * (θ_k * (Hk.card : ℝ)) := by
              rw [Finset.sum_const, Finset.card_inv, nsmul_eq_mul]
            have h1_real : ((((H₀ j₀)⁻¹ * Hk) \ Hk).card : ℝ) ≤
                ∑ g ∈ (H₀ j₀)⁻¹, (((g • Hk) \ Hk).card : ℝ) := by exact_mod_cast h1
            exact h1_real.trans (h2.trans_eq h3)
          have hj₀_le : ((H₀ j₀).card : ℝ) ≤ sumH + 1 := by
            have hmem : ((H₀ j₀).card : ℝ) ≤ sumH :=
              Finset.single_le_sum (fun a _ ↦ Nat.cast_nonneg ((H₀ a).card))
                (Finset.mem_univ j₀)
            linarith
          have hcoeff : ((H₀ j₀).card : ℝ) * θ_k ≤ δ ^ 2 / 2 := by
            dsimp [θ_k]
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) zero_lt_two]
            nlinarith [sq_nonneg δ]
          calc ((((H₀ j₀)⁻¹ * Hk) \ Hk).card : ℝ)
              ≤ ((H₀ j₀).card : ℝ) * (θ_k * (Hk.card : ℝ)) := hcard_bi
            _ = (((H₀ j₀).card : ℝ) * θ_k) * (Hk.card : ℝ) := by ring
            _ ≤ (δ ^ 2 / 2) * (Hk.card : ℝ) :=
                mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)
      · induction j using Fin.lastCases with
        | last => intro hjr; exact False.elim (not_lt_of_gt (Fin.castSucc_lt_last i) hjr)
        | cast j₀ => intro hjr; simpa using hH₀_nest i j₀ (Fin.castSucc_lt_castSucc_iff.mp hjr)

private lemma card_sdiff_smul_le_of_ncard_iInter {G : Type*} [Group G] [DecidableEq G]
    {K₀ S₀ : Finset G} {θ₀ : ℝ} {a : G} (h1_K₀ : (1 : G) ∈ K₀) (ha_K₀ : a ∈ K₀)
    (hS₀_inf : K₀.Nonempty →
      (1 - θ₀) * (S₀.card : ℝ) < ((⋂ g ∈ K₀, g • (S₀ : Set G)).ncard : ℝ)) :
    ((S₀ \ (a • S₀)).card : ℝ) ≤ θ₀ * (S₀.card : ℝ) := by
  have hsub : (⋂ g ∈ K₀, g • (S₀ : Set G)) ⊆ ((S₀ ∩ (a • S₀) : Finset G) : Set G) := by
    intro x hx
    have hx1 : x ∈ (1 : G) • (S₀ : Set G) := Set.mem_iInter₂.mp hx 1 h1_K₀
    have hxa : x ∈ a • (S₀ : Set G) := Set.mem_iInter₂.mp hx a ha_K₀
    rw [one_smul, Finset.mem_coe] at hx1
    rw [← Finset.coe_smul_finset, Finset.mem_coe] at hxa
    exact Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hx1, hxa⟩)
  have hncard_le : ((⋂ g ∈ K₀, g • (S₀ : Set G)).ncard : ℝ) ≤ ((S₀ ∩ (a • S₀)).card : ℝ) :=
    Nat.cast_le.mpr ((Set.ncard_le_ncard hsub ((S₀ ∩ (a • S₀)).finite_toSet)).trans_eq
      (Set.ncard_coe_finset _))
  have hsum : ((S₀ \ (a • S₀)).card : ℝ) + ((S₀ ∩ (a • S₀)).card : ℝ) = (S₀.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_inter S₀ (a • S₀)
  linarith [hS₀_inf ⟨1, h1_K₀⟩]

private lemma card_bad_leftMul_le {G : Type*} [Group G] [DecidableEq G]
    {L₂ K₀ S₀ : Finset G} {θ₀ δ : ℝ}
    (hL₂_inv : ∀ l ∈ L₂, l⁻¹ ∈ K₀) (h1_K₀ : (1 : G) ∈ K₀)
    (hS₀_inf : K₀.Nonempty →
      (1 - θ₀) * (S₀.card : ℝ) < ((⋂ g ∈ K₀, g • (S₀ : Set G)).ncard : ℝ))
    (hθ₀_le : θ₀ ≤ δ ^ 2 / ((L₂.card : ℝ) + 1)) (eS : Fin S₀.card ≃ S₀) :
    (((Finset.univ \ (Finset.univ.filter fun i : Fin S₀.card ↦
        ∀ l ∈ L₂, l * (eS i).1 ∈ S₀)).card : ℝ)) ≤ δ ^ 2 * (S₀.card : ℝ) := by
  let GoodS : Finset (Fin S₀.card) :=
    Finset.univ.filter fun i : Fin S₀.card ↦ ∀ l ∈ L₂, l * (eS i).1 ∈ S₀
  have hbad_bi : Finset.univ \ GoodS ⊆ L₂.biUnion fun l ↦
      Finset.univ.filter fun i : Fin S₀.card ↦ l * (eS i).1 ∉ S₀ := fun i hi ↦ by
    have hnot : ¬ ∀ l ∈ L₂, l * (eS i).1 ∈ S₀ := fun hall ↦
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hall⟩)
    push Not at hnot
    rcases hnot with ⟨l, hl, hnl⟩
    exact Finset.mem_biUnion.mpr ⟨l, hl, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnl⟩⟩
  have hterm_le : ∀ l ∈ L₂,
      (((Finset.univ.filter fun i : Fin S₀.card ↦ l * (eS i).1 ∉ S₀).card : ℕ) : ℝ) ≤
        θ₀ * (S₀.card : ℝ) := fun l hl ↦ by
    have hcard_nat : (Finset.univ.filter fun i : Fin S₀.card ↦ l * (eS i).1 ∉ S₀).card ≤
        (S₀ \ (l⁻¹ • S₀)).card := by
      refine Finset.card_le_card_of_injOn (fun i : Fin S₀.card ↦ (eS i).1)
        (fun i hi ↦ Finset.mem_sdiff.mpr ⟨(eS i).2, fun hmem ↦
          (Finset.mem_filter.mp hi).2 (by
            rcases Finset.mem_smul_finset.mp hmem with ⟨y, hyS, hly⟩
            have h1 : l * (eS i).1 = y := by
              rw [smul_eq_mul] at hly
              calc l * (eS i).1 = l * (l⁻¹ * y) := by rw [hly]
                _ = y := mul_inv_cancel_left l y
            rwa [h1])⟩)
        (fun _ _ _ _ heq ↦ eS.injective (Subtype.ext heq))
    exact (Nat.cast_le.mpr hcard_nat).trans
      (card_sdiff_smul_le_of_ncard_iInter h1_K₀ (hL₂_inv l hl) hS₀_inf)
  have hnat_tot : (Finset.univ \ GoodS).card ≤
      ∑ l ∈ L₂, (Finset.univ.filter fun i : Fin S₀.card ↦ l * (eS i).1 ∉ S₀).card :=
    (Finset.card_le_card hbad_bi).trans Finset.card_biUnion_le
  have hreal_tot : ((Finset.univ \ GoodS).card : ℝ) ≤
      (L₂.card : ℝ) * (θ₀ * (S₀.card : ℝ)) := by
    calc ((Finset.univ \ GoodS).card : ℝ)
        ≤ ∑ l ∈ L₂, (((Finset.univ.filter fun i : Fin S₀.card ↦ l * (eS i).1 ∉ S₀).card : ℕ) :
            ℝ) := by exact_mod_cast hnat_tot
      _ ≤ ∑ _l ∈ L₂, θ₀ * (S₀.card : ℝ) := Finset.sum_le_sum hterm_le
      _ = (L₂.card : ℝ) * (θ₀ * (S₀.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hLθ : (L₂.card : ℝ) * θ₀ ≤ δ ^ 2 := by
    have hpos : (0 : ℝ) < (L₂.card : ℝ) + 1 := by positivity
    have h2 := (le_div_iff₀ hpos).mp hθ₀_le
    nlinarith [sq_nonneg δ]
  calc ((Finset.univ \ GoodS).card : ℝ)
      ≤ (L₂.card : ℝ) * (θ₀ * (S₀.card : ℝ)) := hreal_tot
    _ = ((L₂.card : ℝ) * θ₀) * (S₀.card : ℝ) := by ring
    _ ≤ δ ^ 2 * (S₀.card : ℝ) := mul_le_mul_of_nonneg_right hLθ (Nat.cast_nonneg _)

private lemma exists_large_folner_set_of_bad_cover {G : Type*} [Group G] [Infinite G]
    [DecidableEq G] {P_dim : Finset G → Prop}
    (hbad : ∀ (F : Finset G) (θ : ℝ), 0 < θ →
      ∃ S : Finset G, S.Nonempty ∧
        (F.Nonempty → (1 - θ) * (S.card : ℝ) < ((⋂ g ∈ F, g • (S : Set G)).ncard : ℝ)) ∧
        P_dim S)
    (L₂ : Finset G) {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    ∃ (S₀ : Finset G), S₀.Nonempty ∧ P_dim S₀ ∧ 4 < γ * (S₀.card : ℝ) ∧
      ∀ eS : Fin S₀.card ≃ S₀,
        (((Finset.univ \ (Finset.univ.filter fun i : Fin S₀.card ↦
          ∀ l ∈ L₂, l * (eS i).1 ∈ S₀)).card : ℝ)) ≤ δ ^ 2 * (S₀.card : ℝ) := by
  obtain ⟨A_big, hA_card⟩ := Infinite.exists_subset_card_eq G (2 * Nat.ceil (4 / γ) + 4)
  let K₀ : Finset G := insert 1 (L₂ ∪ L₂⁻¹ ∪ A_big)
  let θ₀ : ℝ := min (1 / 2) (δ ^ 2 / ((L₂.card : ℝ) + 1))
  obtain ⟨S₀, hS₀_ne, hS₀_inf, hS₀_dim⟩ := hbad K₀ θ₀ (by positivity)
  have hA_sub : A_big ⊆ K₀ :=
    Finset.Subset.trans Finset.subset_union_right (Finset.subset_insert 1 _)
  have hK₀_ne : K₀.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  have hθ_half : θ₀ ≤ 1 / 2 := min_le_left _ _
  have hS_pos : (0 : ℝ) < (S₀.card : ℝ) := Nat.cast_pos.mpr hS₀_ne.card_pos
  have hncard_pos : 0 < (⋂ g ∈ K₀, g • (S₀ : Set G)).ncard := by
    by_contra h0
    push Not at h0
    have hlt := hS₀_inf hK₀_ne
    rw [Nat.le_zero.mp h0] at hlt
    simp only [Nat.cast_zero] at hlt
    nlinarith
  obtain ⟨y₀, hy₀⟩ := Set.nonempty_of_ncard_ne_zero hncard_pos.ne'
  have hmaps : ∀ g ∈ A_big, g⁻¹ * y₀ ∈ S₀ := fun g hg ↦ by
    have hy_smul : y₀ ∈ g • (S₀ : Set G) := Set.mem_iInter₂.mp hy₀ g (hA_sub hg)
    rw [← Finset.coe_smul_finset, Finset.mem_coe] at hy_smul
    rcases Finset.mem_smul_finset.mp hy_smul with ⟨x, hxS, hgx⟩
    have heq : g⁻¹ * y₀ = x := by rw [← hgx, smul_eq_mul, inv_mul_cancel_left]
    rwa [heq]
  have hle_card : (A_big.card : ℝ) ≤ (S₀.card : ℝ) := Nat.cast_le.mpr
    (Finset.card_le_card_of_injOn (fun g ↦ g⁻¹ * y₀) hmaps
      fun _ _ _ _ heq ↦ inv_injective (mul_right_cancel heq))
  have hA_gt : 4 / γ < (A_big.card : ℝ) := by
    rw [hA_card]
    have hceil : 4 / γ ≤ (Nat.ceil (4 / γ) : ℝ) := Nat.le_ceil _
    push_cast
    linarith
  have hS₀_large : 4 < γ * (S₀.card : ℝ) :=
    ((div_lt_iff₀ hγ).mp (hA_gt.trans_le hle_card)).trans_eq (mul_comm _ _)
  refine ⟨S₀, hS₀_ne, hS₀_dim, hS₀_large, fun eS ↦ ?_⟩
  exact card_bad_leftMul_le
    (fun l hl ↦ Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.inv_mem_inv hl))))
    (Finset.mem_insert_self 1 _) hS₀_inf (min_le_right _ _) eS

private lemma leftMulGood_subset_soficGoodSet {G : Type*} [Group G] [DecidableEq G]
    {R : ℕ} (H : Fin R → Finset G) (S₀ L L₁ L₂ : Finset G)
    (hH_L : ∀ r : Fin R, H r ⊆ L) (hL_L₁ : L ⊆ L₁) (hinvL_L₁ : L⁻¹ * L ⊆ L₁)
    (hL₁_L₂ : L₁ ⊆ L₂) (hmulL_L₂ : L₁ * L ⊆ L₂) :
    Finset.univ.filter (fun i : Fin S₀.card ↦
      ∀ l ∈ L₂, l * ((Fintype.equivFinOfCardEq (Fintype.card_coe S₀)).symm i).1 ∈ S₀) ⊆
      soficGoodSet H L₁ (extendFinsetLeftMulPerm S₀) := by
  intro i hi
  have hall : ∀ l ∈ L₂,
      l * ((Fintype.equivFinOfCardEq (Fintype.card_coe S₀)).symm i).1 ∈ S₀ :=
    (Finset.mem_filter.mp hi).2
  rw [mem_soficGoodSet_iff]
  refine ⟨fun r s₁ hs₁ s₂ hs₂ heq ↦ ?_, fun r j hjr e₁ he₁ e₂ he₂ ↦ ?_, fun r f hf s hs ↦ ?_⟩
  · have hs₁L : s₁ ∈ L₂ := hL₁_L₂ (hL_L₁ (hH_L r hs₁))
    have hs₂L : s₂ ∈ L₂ := hL₁_L₂ (hL_L₁ (hH_L r hs₂))
    dsimp only at heq
    rw [extendFinsetLeftMulPerm_apply S₀ s₁ i (hall s₁ hs₁L),
      extendFinsetLeftMulPerm_apply S₀ s₂ i (hall s₂ hs₂L)] at heq
    have hval := congr_arg Subtype.val
      ((Fintype.equivFinOfCardEq (Fintype.card_coe S₀)).injective heq)
    exact mul_right_cancel hval
  · have he₁L : e₁ ∈ L₂ := hL₁_L₂ (hL_L₁ (hH_L j he₁))
    have he₂L : e₂ ∈ L₂ := hL₁_L₂ (hL_L₁ (hH_L r he₂))
    have hprodL : e₁⁻¹ * e₂ ∈ L₂ := hL₁_L₂ (hinvL_L₁
      (Finset.mem_mul.mpr ⟨e₁⁻¹, Finset.inv_mem_inv (hH_L j he₁), e₂, hH_L r he₂, rfl⟩))
    have hprod_in : (e₁⁻¹ * e₂) *
        ((Fintype.equivFinOfCardEq (Fintype.card_coe S₀)).symm i).1 ∈ S₀ :=
      hall (e₁⁻¹ * e₂) hprodL
    have he₂_in : e₁ *
        ((Fintype.equivFinOfCardEq (Fintype.card_coe S₀)).symm
          (extendFinsetLeftMulPerm S₀ (e₁⁻¹ * e₂) i)).1 ∈ S₀ := by
      rw [extendFinsetLeftMulPerm_apply S₀ (e₁⁻¹ * e₂) i hprod_in, Equiv.symm_apply_apply]
      dsimp only
      rw [← mul_assoc, mul_inv_cancel_left]
      exact hall e₂ he₂L
    apply (extendFinsetLeftMulPerm S₀ e₁).injective
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply,
      extendFinsetLeftMulPerm_apply S₀ e₂ i (hall e₂ he₂L),
      extendFinsetLeftMulPerm_apply S₀ e₁ _ he₂_in]
    refine congr_arg (Fintype.equivFinOfCardEq (Fintype.card_coe S₀)) (Subtype.ext ?_)
    dsimp only
    rw [extendFinsetLeftMulPerm_apply S₀ (e₁⁻¹ * e₂) i hprod_in, Equiv.symm_apply_apply]
    dsimp only
    rw [← mul_assoc, mul_inv_cancel_left]
  · have hsL : s ∈ L₂ := hL₁_L₂ (hL_L₁ (hH_L r hs))
    have hfsL : f * s ∈ L₂ := hmulL_L₂ (Finset.mem_mul.mpr ⟨f, hf, s, hH_L r hs, rfl⟩)
    have hs_in : s * ((Fintype.equivFinOfCardEq (Fintype.card_coe S₀)).symm i).1 ∈ S₀ :=
      hall s hsL
    have hfs_in : f *
        ((Fintype.equivFinOfCardEq (Fintype.card_coe S₀)).symm
          (extendFinsetLeftMulPerm S₀ s i)).1 ∈ S₀ := by
      rw [extendFinsetLeftMulPerm_apply S₀ s i hs_in, Equiv.symm_apply_apply]
      dsimp only
      rw [← mul_assoc]
      exact hall (f * s) hfsL
    rw [extendFinsetLeftMulPerm_apply S₀ (f * s) i (hall (f * s) hfsL),
      extendFinsetLeftMulPerm_apply S₀ f _ hfs_in]
    refine congr_arg (Fintype.equivFinOfCardEq (Fintype.card_coe S₀)) (Subtype.ext ?_)
    dsimp only
    rw [extendFinsetLeftMulPerm_apply S₀ s i hs_in, Equiv.symm_apply_apply]
    dsimp only
    rw [← mul_assoc]

private lemma soficGoodSet_injOn_mul {G : Type*} [Group G] {R d : ℕ}
    {H : Fin R → Finset G} {F : Finset G} {σ : G → Equiv.Perm (Fin d)}
    {i : Fin d} (hi : i ∈ soficGoodSet H F σ) (r : Fin R) :
    Set.InjOn (fun s : G ↦ σ s i) (H r : Set G) :=
  ((mem_soficGoodSet_iff.mp hi).1 r)

private lemma widimWith_groupDynDist_toNat_le_of_goodLeftMul {G X : Type*} [Group G]
    [DecidableEq G] [TopologicalSpace X] [CompactSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {ρ : X → X → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ)
    {ε γ δ η_cov : ℝ} {c : ℝ≥0} {N_Q R : ℕ} (hε : 0 < ε) (hγ : 0 < γ)
    (hδ_pos : 0 < δ) (hδ_le_8 : δ ≤ 1 / 8)
    (h_sing_le : ∀ g : G, (widimWith (groupDynDist G ρ ({g} : Finset G)) ε).toNat ≤ N_Q)
    (hη_def : η_cov =
      1 / (1 + 3 * δ / 4) ^ R + 2 * δ ^ 2 * ∑ s ∈ Finset.range R, 1 / (1 + 3 * δ / 4) ^ s)
    (hη_N : η_cov * ((N_Q : ℝ) + 1) ≤ γ / 4)
    (hcγ_div : ((c : ℝ) + γ) / (1 - δ) ≤ (c : ℝ) + 3 * γ / 2)
    {H : Fin R → Finset G} (hH_ne : ∀ r : Fin R, (H r).Nonempty)
    (hH_dim : ∀ r : Fin R,
      ((widimWith (groupDynDist G ρ (H r)) ε).toNat : ℝ) < ((c : ℝ) + γ) * ((H r).card : ℝ))
    (hH_nest : ∀ r j : Fin R, j < r →
      ((((H j)⁻¹ * H r) \ H r).card : ℝ) ≤ (δ ^ 2 / 2) * ((H r).card : ℝ))
    {S₀ L L₁ L₂ : Finset G} (hS₀_ne : S₀.Nonempty)
    (hH_L : ∀ r : Fin R, H r ⊆ L) (hL_L₁ : L ⊆ L₁) (hinvL_L₁ : L⁻¹ * L ⊆ L₁)
    (hL₁_L₂ : L₁ ⊆ L₂) (hmulL_L₂ : L₁ * L ⊆ L₂)
    (hBad_card :
      (((Finset.univ \ (Finset.univ.filter fun i : Fin S₀.card ↦
        ∀ l ∈ L₂,
          l * ((Fintype.equivFinOfCardEq (Fintype.card_coe S₀)).symm i).1 ∈ S₀)).card : ℝ)) ≤
        δ ^ 2 * (S₀.card : ℝ)) :
    ((widimWith (groupDynDist G ρ S₀) ε).toNat : ℝ) ≤ ((c : ℝ) + 7 * γ / 4) * (S₀.card : ℝ) := by
  obtain ⟨eS, heS⟩ :
      ∃ eS : Fin S₀.card ≃ S₀, eS = (Fintype.equivFinOfCardEq (Fintype.card_coe S₀)).symm :=
    ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : G → Equiv.Perm (Fin S₀.card), τ = extendFinsetLeftMulPerm S₀ :=
    ⟨_, rfl⟩
  obtain ⟨GoodS, hGoodS⟩ :
      ∃ GoodS : Finset (Fin S₀.card),
        GoodS = Finset.univ.filter fun i : Fin S₀.card ↦ ∀ l ∈ L₂, l * (eS i).1 ∈ S₀ :=
    ⟨_, rfl⟩
  have hGoodS_sub : GoodS ⊆ soficGoodSet H L₁ τ := by
    rw [hGoodS, hτ, heS]
    exact leftMulGood_subset_soficGoodSet H S₀ L L₁ L₂ hH_L hL_L₁ hinvL_L₁ hL₁_L₂ hmulL_L₂
  have hBad_card' : ((Finset.univ \ GoodS).card : ℝ) ≤ δ ^ 2 * (S₀.card : ℝ) := by
    rw [hGoodS, heS]; exact hBad_card
  obtain ⟨W, m, idx, ctr, D', hctr_good, _, hD'_sub, hD'_card, hD'_pair, hW_D, _, hW_bound⟩ :=
    exists_multiscale_quasitiling_on (σ := τ) (F := L₁) hδ_pos hδ_le_8 R H GoodS hGoodS_sub
      hH_ne hH_nest
  have hW_compl : ((Finset.univ \ W).card : ℝ) ≤ η_cov * (S₀.card : ℝ) := by
    have hsum_nn : 0 ≤ ∑ s ∈ Finset.range R, 1 / (1 + 3 * δ / 4) ^ s :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hstep : (∑ s ∈ Finset.range R, 1 / (1 + 3 * δ / 4) ^ s) *
          (δ ^ 2 * (S₀.card : ℝ) + ((Finset.univ \ GoodS).card : ℝ)) ≤
        (∑ s ∈ Finset.range R, 1 / (1 + 3 * δ / 4) ^ s) * (2 * δ ^ 2 * (S₀.card : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hBad_card']) hsum_nn
    have hdiv_eq : (S₀.card : ℝ) / (1 + 3 * δ / 4) ^ R =
        (1 / (1 + 3 * δ / 4) ^ R) * (S₀.card : ℝ) := by ring
    have hW_bound' : ((Finset.univ \ W).card : ℝ) ≤
        (1 / (1 + 3 * δ / 4) ^ R) * (S₀.card : ℝ) +
          (∑ s ∈ Finset.range R, 1 / (1 + 3 * δ / 4) ^ s) *
            (δ ^ 2 * (S₀.card : ℝ) + ((Finset.univ \ GoodS).card : ℝ)) := by
      simpa only [hdiv_eq] using hW_bound
    have hmul_rhs :
        (1 / (1 + 3 * δ / 4) ^ R) * (S₀.card : ℝ) +
          (∑ s ∈ Finset.range R, 1 / (1 + 3 * δ / 4) ^ s) * (2 * δ ^ 2 * (S₀.card : ℝ)) =
        η_cov * (S₀.card : ℝ) := by
      rw [hη_def]; ring
    linarith only [hW_bound', hstep, hmul_rhs]
  obtain ⟨W_G, hW_G⟩ : ∃ W_G : Finset G, W_G = W.image fun i : Fin S₀.card ↦ (eS i).1 :=
    ⟨_, rfl⟩
  have hrem_card : ((S₀ \ W_G).card : ℝ) ≤ η_cov * (S₀.card : ℝ) := by
    have hinj_rem : (S₀ \ W_G).card ≤ (Finset.univ \ W).card := by
      refine Finset.card_le_card_of_injOn (fun x : G ↦
          if hx : x ∈ S₀ then eS.symm ⟨x, hx⟩ else ⟨0, hS₀_ne.card_pos⟩)
        (fun x hx ↦ ?_) (fun x hx y hy heq ↦ ?_)
      · rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxWG⟩
        dsimp only
        rw [dite_eq_left hxS]
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hiW ↦ hxWG ?_⟩
        rw [hW_G]
        exact Finset.mem_image.mpr ⟨eS.symm ⟨x, hxS⟩, hiW, by simp⟩
      · have hxS : x ∈ S₀ := (Finset.mem_sdiff.mp hx).1
        have hyS : y ∈ S₀ := (Finset.mem_sdiff.mp hy).1
        dsimp only at heq
        rw [dite_eq_left hxS, dite_eq_left hyS] at heq
        exact congr_arg Subtype.val (eS.symm.injective heq)
    exact (Nat.cast_le.mpr hinj_rem).trans hW_compl
  obtain ⟨T_tile, hT_tile⟩ :
      ∃ T_tile : Fin m → Finset G, T_tile = fun t ↦ (D' t).image (· * (eS (ctr t)).1) :=
    ⟨_, rfl⟩
  have hS₀_cov : S₀ ⊆ (S₀ \ W_G) ∪ Finset.univ.biUnion T_tile := fun x hxS ↦ by
    by_cases hxWG : x ∈ W_G
    · refine Finset.mem_union_right _ ?_
      rw [hW_G] at hxWG
      rcases Finset.mem_image.mp hxWG with ⟨i, hiW, rfl⟩
      rw [hW_D] at hiW
      rcases Finset.mem_biUnion.mp hiW with ⟨t, _, himg⟩
      rcases Finset.mem_image.mp himg with ⟨s, hsD, hτ_eq⟩
      have hsL₂ : s ∈ L₂ := hL₁_L₂ (hL_L₁ (hH_L (idx t) (hD'_sub t hsD)))
      have hctr_mem : ctr t ∈ GoodS := hctr_good t
      rw [hGoodS] at hctr_mem
      have hs_in : s * (eS (ctr t)).1 ∈ S₀ := (Finset.mem_filter.mp hctr_mem).2 s hsL₂
      have hs_in' :
          s * ((Fintype.equivFinOfCardEq (Fintype.card_coe S₀)).symm (ctr t)).1 ∈ S₀ := by
        rw [← heS]; exact hs_in
      rw [hτ, extendFinsetLeftMulPerm_apply S₀ s (ctr t) hs_in'] at hτ_eq
      have hsub_eq : (⟨s * (eS (ctr t)).1, hs_in⟩ : S₀) = eS i := by
        subst heS
        exact (Fintype.equivFinOfCardEq (Fintype.card_coe S₀)).injective
          (hτ_eq.trans ((Fintype.equivFinOfCardEq (Fintype.card_coe S₀)).apply_symm_apply i).symm)
      have hval := congr_arg Subtype.val hsub_eq
      rw [hT_tile]
      exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_image.mpr ⟨s, hsD, hval⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxS, hxWG⟩)
  have hη_nn : 0 ≤ η_cov := by
    rw [hη_def]
    exact add_nonneg (by positivity)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))
  have hsum_H : (1 - δ) * ∑ t : Fin m, ((H (idx t)).card : ℝ) ≤ (S₀.card : ℝ) := by
    have h1 : (1 - δ) * ∑ t : Fin m, ((H (idx t)).card : ℝ) ≤ (W.card : ℝ) := by
      rw [Finset.mul_sum, hW_D, Finset.card_biUnion fun _ _ _ _ hne ↦ hD'_pair hne]
      rw [Nat.cast_sum]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have hinj_t := (soficGoodSet_injOn_mul (hGoodS_sub (hctr_good t)) (idx t)).mono
        (hD'_sub t)
      rw [Finset.card_image_of_injOn hinj_t]
      exact hD'_card t
    have h2 : (W.card : ℝ) ≤ (S₀.card : ℝ) := by
      exact_mod_cast (Finset.card_le_univ W).trans_eq (Fintype.card_fin S₀.card)
    exact h1.trans h2
  have hδ_lt_one : δ < 1 := by linarith only [hδ_le_8]
  exact widimWith_groupDynDist_toNat_le_of_quasitiling hρ hε hS₀_ne hD'_sub
    (fun t ↦ by
      rw [hT_tile]
      exact widimWith_groupDynDist_image_mul_right ρ (D' t) (eS (ctr t)).1 ε)
    hS₀_cov h_sing_le hγ hη_nn hδ_lt_one hrem_card hη_N hH_dim hsum_H hcγ_div

private lemma false_of_folner_tower_and_bad_cover {G X : Type*} [Group G] [Infinite G]
    [DecidableEq G] [TopologicalSpace X] [CompactSpace X] [Nonempty X] [MulAction G X]
    [ContinuousConstSMul G X] {ρ : X → X → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ)
    {𝒰 : Finset (Set X)} (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_cov : (⋃ U ∈ 𝒰, U) = Set.univ)
    {ε γ δ η_cov : ℝ} {c : ℝ≥0} {N_Q R : ℕ} (hε : 0 < ε) (hγ : 0 < γ)
    (hδ_pos : 0 < δ) (hδ_le_8 : δ ≤ 1 / 8)
    (hleb : ∀ x : X, ∃ U ∈ 𝒰, ∀ y : X, ρ y x < ε → y ∈ U)
    (h_sing_le : ∀ g : G, (widimWith (groupDynDist G ρ ({g} : Finset G)) ε).toNat ≤ N_Q)
    (hη_def : η_cov =
      1 / (1 + 3 * δ / 4) ^ R + 2 * δ ^ 2 * ∑ s ∈ Finset.range R, 1 / (1 + 3 * δ / 4) ^ s)
    (hη_N : η_cov * ((N_Q : ℝ) + 1) ≤ γ / 4)
    (hcγ_div : ((c : ℝ) + γ) / (1 - δ) ≤ (c : ℝ) + 3 * γ / 2)
    (hbad : ∀ (F : Finset G) (θ : ℝ), 0 < θ →
      ∃ S : Finset G, S.Nonempty ∧
        (F.Nonempty → (1 - θ) * (S.card : ℝ) < ((⋂ g ∈ F, g • (S : Set G)).ncard : ℝ)) ∧
        ((c : ℝ) + 2 * γ) * (S.card : ℝ) ≤ (coverDim (finsetCoverJoin G S 𝒰) : ℝ))
    {H : Fin R → Finset G} (hH_ne : ∀ r : Fin R, (H r).Nonempty)
    (hH_dim : ∀ r : Fin R,
      ((widimWith (groupDynDist G ρ (H r)) ε).toNat : ℝ) < ((c : ℝ) + γ) * ((H r).card : ℝ))
    (hH_nest : ∀ r j : Fin R, j < r →
      ((((H j)⁻¹ * H r) \ H r).card : ℝ) ≤ (δ ^ 2 / 2) * ((H r).card : ℝ)) : False := by
  let L : Finset G := insert 1 (Finset.univ.biUnion H)
  let L₁ : Finset G := L ∪ (L⁻¹ * L)
  let L₂ : Finset G := L₁ ∪ (L₁ * L)
  obtain ⟨S₀, hS₀_ne, hS₀_dim, hS₀_large, hBad_of_eS⟩ :=
    exists_large_folner_set_of_bad_cover hbad L₂ hδ_pos hγ
  have hwidim_S₀ : ((widimWith (groupDynDist G ρ S₀) ε).toNat : ℝ) ≤
      ((c : ℝ) + 7 * γ / 4) * (S₀.card : ℝ) :=
    widimWith_groupDynDist_toNat_le_of_goodLeftMul hρ hε hγ hδ_pos hδ_le_8
      h_sing_le hη_def hη_N hcγ_div hH_ne hH_dim hH_nest hS₀_ne
      (fun r ↦ Finset.Subset.trans (Finset.subset_biUnion_of_mem H (Finset.mem_univ r))
        (Finset.subset_insert 1 _))
      Finset.subset_union_left Finset.subset_union_right
      Finset.subset_union_left Finset.subset_union_right
      (hBad_of_eS (Fintype.equivFinOfCardEq (Fintype.card_coe S₀)).symm)
  have hcov_le := coverDim_finsetCoverJoin_le_widimWith_groupDynDist_add_one hρ h𝒰_open h𝒰_cov
    hε hleb hS₀_ne
  have hcov_real : (coverDim (finsetCoverJoin G S₀ 𝒰) : ℝ) ≤
      ((widimWith (groupDynDist G ρ S₀) ε).toNat : ℝ) + 1 := by
    exact_mod_cast hcov_le
  have h1 : ((c : ℝ) + 2 * γ) * (S₀.card : ℝ) ≤
      ((c : ℝ) + 7 * γ / 4) * (S₀.card : ℝ) + 1 := by
    linarith only [hS₀_dim, hcov_real, hwidim_S₀]
  have h2 : 4 * (((c : ℝ) + 2 * γ) * (S₀.card : ℝ)) =
      4 * (((c : ℝ) + 7 * γ / 4) * (S₀.card : ℝ)) + γ * (S₀.card : ℝ) := by ring
  linarith only [h1, h2, hS₀_large]

private lemma exists_isFolnerInvariant_widimWith_ge_of_ofReal_lt_meanDim {G X : Type*} [Group G]
    [Infinite G]
    [TopologicalSpace X] [CompactSpace X] [Nonempty X] [MulAction G X]
    [ContinuousConstSMul G X] {ρ : X → X → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ)
    {c : ℝ≥0} (hc : (c : ℝ≥0∞) < MulAction.meanDim G X) :
    ∃ (ε γ : ℝ) (K₁ : Finset G) (θ₁ : ℝ), 0 < ε ∧ 0 < γ ∧ 0 < θ₁ ∧
      ∀ H : Finset G, H.Nonempty → Group.IsFolnerInvariant K₁ θ₁ H →
        ((c : ℝ) + γ) * (H.card : ℝ) ≤ ((widimWith (groupDynDist G ρ H) ε).toNat : ℝ) := by
  classical
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := NNReal.coe_nonneg c
  obtain ⟨r_mid, hcr, hrm⟩ := exists_between hc
  have hr_top : r_mid < ⊤ := hrm.trans_le le_top
  let M : ℝ := r_mid.toReal
  have hM_pos : 0 < M :=
    ENNReal.toReal_pos ((zero_le : (0 : ℝ≥0∞) ≤ (c : ℝ≥0∞)).trans_lt hcr).ne' hr_top.ne
  have hc_lt_M : (c : ℝ) < M := by
    have : (ENNReal.ofReal (c : ℝ)) < ENNReal.ofReal M := by
      simpa [M, ENNReal.ofReal_toReal hr_top.ne] using hcr
    exact (ENNReal.ofReal_lt_ofReal_iff hM_pos).mp this
  have hnot_lt : ¬ MulAction.meanDim G X < ENNReal.ofReal M := by
    rw [ENNReal.ofReal_toReal hr_top.ne]
    exact not_lt_of_gt hrm
  have hnot_has : ¬ MulAction.HasMeanDimLT G X M := fun h ↦
    hnot_lt ((MulAction.meanDim_lt_ofReal_iff_of_pos hM_pos).mpr h)
  let γ : ℝ := (M - (c : ℝ)) / 3
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hMγ : M - γ = (c : ℝ) + 2 * γ := by dsimp [γ]; ring
  rw [MulAction.hasMeanDimLT_iff] at hnot_has
  push Not at hnot_has
  obtain ⟨𝒰, h𝒰_open, h𝒰_cov, h𝒰_bad⟩ := hnot_has hM_pos.le γ hγ
  obtain ⟨ε, hε, hleb⟩ := exists_lebesgue_number_finset_cover hρ h𝒰_open h𝒰_cov
  let N_Q : ℕ := (widimWith ρ ε).toNat
  have hN_pos : (0 : ℝ) < (N_Q : ℝ) + 1 := by positivity
  let sing : G → Finset G := fun x ↦ {x}
  have h_sing_le : ∀ g : G, (widimWith (groupDynDist G ρ (sing g)) ε).toNat ≤ N_Q := fun g ↦ by
    have hle : widimWith (groupDynDist G ρ (sing g)) ε ≤ widimWith ρ ε :=
      widimWith_le_of_distanceIncreasing (continuous_const_smul g) fun x y ↦ by
        simp [sing, groupDynDist_def]
    exact ENat.toNat_le_toNat hle (widimWith_lt_top hρ hε).ne
  refine ⟨ε, γ, ?_⟩
  by_contra hcontra
  push Not at hcontra
  let δ : ℝ := min (1 / 8) (min (γ / (4 * ((c : ℝ) + 2 * γ))) (γ / (32 * ((N_Q : ℝ) + 1))))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ_le_8 : δ ≤ 1 / 8 := min_le_left _ _
  have hδ_le_c : δ ≤ γ / (4 * ((c : ℝ) + 2 * γ)) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_N : δ ≤ γ / (32 * ((N_Q : ℝ) + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  let q_base : ℝ := 1 + 3 * δ / 4
  have hq_gt_one : 1 < q_base := by dsimp [q_base]; linarith
  obtain ⟨R, hR⟩ :=
    exists_pow_lt_of_lt_one (div_pos (by positivity : 0 < γ / 8) hN_pos)
      (inv_lt_one_of_one_lt₀ hq_gt_one)
  let η_cov : ℝ := 1 / q_base ^ R + 2 * δ ^ 2 * ∑ s ∈ Finset.range R, 1 / q_base ^ s
  have hη_N : η_cov * ((N_Q : ℝ) + 1) ≤ γ / 4 := by
    have hterm1 : (1 / q_base ^ R) * ((N_Q : ℝ) + 1) ≤ γ / 8 := by
      have h1 := (lt_div_iff₀ hN_pos).mp hR
      rw [← one_div, one_div_pow] at h1
      exact h1.le
    have hgeom := geometric_series_finset_le hδ_pos R
    have hsum_le : 2 * δ ^ 2 * (∑ s ∈ Finset.range R, 1 / q_base ^ s) ≤ 4 * δ := by
      have h1 : 2 * δ ^ 2 * (∑ s ∈ Finset.range R, 1 / q_base ^ s) ≤
          2 * δ ^ 2 * (q_base / (3 * δ / 4)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
      have hq_le : q_base ≤ 3 / 2 := by dsimp [q_base]; linarith
      have h2 : 2 * δ ^ 2 * (q_base / (3 * δ / 4)) = (8 / 3) * q_base * δ := by
        field_simp [hδ_pos.ne']; ring
      nlinarith
    have hterm2 : (2 * δ ^ 2 * ∑ s ∈ Finset.range R, 1 / q_base ^ s) * ((N_Q : ℝ) + 1) ≤ γ / 8 := by
      have hδN : δ * ((N_Q : ℝ) + 1) ≤ γ / 32 := by
        have := (le_div_iff₀ (by positivity : 0 < 32 * ((N_Q : ℝ) + 1))).mp hδ_le_N
        linarith
      nlinarith
    dsimp [η_cov]; linarith
  have hcγ_div : ((c : ℝ) + γ) / (1 - δ) ≤ (c : ℝ) + 3 * γ / 2 := by
    rw [div_le_iff₀ (by linarith)]
    have hmul : δ * ((c : ℝ) + 2 * γ) ≤ γ / 4 := by
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * ((c : ℝ) + 2 * γ))).mp hδ_le_c
      linarith
    nlinarith
  obtain ⟨H, hH_ne, hH_dim, hH_nest⟩ :=
    exists_folner_tower_of_forall_lt (G := G)
      (P := fun S : Finset G ↦
        ((widimWith (groupDynDist G ρ S) ε).toNat : ℝ) < ((c : ℝ) + γ) * (S.card : ℝ))
      hδ_pos (fun K₁ θ₁ hθ₁ ↦ hcontra K₁ θ₁ hε hγ hθ₁) R
  have hbad' : ∀ (F : Finset G) (θ : ℝ), 0 < θ →
      ∃ S : Finset G, S.Nonempty ∧
        (F.Nonempty → (1 - θ) * (S.card : ℝ) < ((⋂ g ∈ F, g • (S : Set G)).ncard : ℝ)) ∧
        ((c : ℝ) + 2 * γ) * (S.card : ℝ) ≤ (coverDim (finsetCoverJoin G S 𝒰) : ℝ) := by
    intro F θ hθ
    obtain ⟨S, hSne, hSinf, hSdim⟩ := h𝒰_bad F θ hθ
    exact ⟨S, hSne, hSinf, hMγ ▸ hSdim⟩
  exact false_of_folner_tower_and_bad_cover hρ h𝒰_open h𝒰_cov hε hγ hδ_pos hδ_le_8 hleb
    h_sing_le rfl hη_N hcγ_div hbad' hH_ne hH_dim hH_nest

private lemma ofReal_le_limsup_soficMapSet_of_lt_meanDim {G X : Type*} [Group G] [Infinite G]
    [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [MulAction G X] [ContinuousConstSMul G X] {d : ℕ → ℕ} {σ : ∀ i, G → Equiv.Perm (Fin (d i))}
    (hσ : Group.IsSoficApproxSeq d σ) (hG_folner : TauCeti.HasFoelnerSets G)
    {ρ : X → X → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ)
    {M₀ : ℝ} (hM₀_one : 1 ≤ M₀) (hM₀_le : ∀ x y : X, ρ x y ≤ M₀)
    {b : ℝ≥0} {ε γ : ℝ} {K₁ : Finset G} {θ₁ : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hθ₁ : 0 < θ₁)
    (hH_bound : ∀ H : Finset G, H.Nonempty → Group.IsFolnerInvariant K₁ θ₁ H →
      ((b : ℝ) + γ) * (H.card : ℝ) ≤ ((widimWith (groupDynDist G ρ H) ε).toNat : ℝ))
    (F : Finset G) (δ : {r : ℝ // 0 < r}) :
    ((b : ℝ≥0∞) : WithBot ℝ≥0∞) ≤
      limsup (fun i ↦ divNatWithBot
        (widimWithBot (fun a b : ↥(soficMapSet G ρ F δ.1 (σ i)) ↦ prodDistInfty ρ a.1 b.1) ε)
        (d i)) atTop := by
  classical
  have hM₀_pos : 0 < M₀ := zero_lt_one.trans_le hM₀_one
  let x₀ : X := ‹Nonempty X›.some
  have hδ0 : 0 < δ.1 := δ.2
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := NNReal.coe_nonneg b
  obtain ⟨δ_stab, hδ_stab_pos, _, hstab⟩ :=
    Group.exists_isFolnerInvariant_of_subset_card_ge K₁ hθ₁
  let δ₁ : ℝ := min (1 / 8) (min δ_stab (min (γ / ((b : ℝ) + γ + 1)) ((δ.1 / (2 * M₀)) ^ 2 / 4)))
  have hδ₁_pos : 0 < δ₁ :=
    lt_min (by norm_num) (lt_min hδ_stab_pos (lt_min (by positivity) (by positivity)))
  have hδ₁_le_8 : δ₁ ≤ 1 / 8 := min_le_left _ _
  have hδ₁_le_stab : δ₁ ≤ δ_stab := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₁_le_γ : δ₁ ≤ γ / ((b : ℝ) + γ + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₁_le_δ : δ₁ ≤ (δ.1 / (2 * M₀)) ^ 2 / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let δ₂ : ℝ := δ₁ / 8
  have hδ₂_pos : 0 < δ₂ := by positivity
  have hδ₂_le_δ₁ : δ₂ ≤ δ₁ := by dsimp [δ₂]; linarith
  have hδ₂_le_8 : δ₂ ≤ 1 / 8 := hδ₂_le_δ₁.trans hδ₁_le_8
  have hδ₂_le_half : δ₂ ≤ 1 / 2 := hδ₂_le_8.trans (by norm_num)
  have hδ₂_le_stab : δ₂ ≤ δ_stab := hδ₂_le_δ₁.trans hδ₁_le_stab
  let q_base : ℝ := 1 + 3 * δ₂ / 4
  have hq_gt_one : 1 < q_base := by dsimp [q_base]; linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hδ₂_pos) (inv_lt_one_of_one_lt₀ hq_gt_one)
  obtain ⟨E, hE_inv, hE_F, hE_nest⟩ :=
    Group.exists_nested_isFolnerInvariant hG_folner K₁ F hδ₂_pos
      (by positivity : 0 < δ₂ ^ 2 / 2) k
  have h_ev_ge : ∀ᶠ i in atTop,
      ((b : ℝ≥0∞) : WithBot ℝ≥0∞) ≤ divNatWithBot
        (widimWithBot (fun a b : ↥(soficMapSet G ρ F δ.1 (σ i)) ↦ prodDistInfty ρ a.1 b.1) ε)
        (d i) := by
    have hlim := tendsto_card_sdiff_soficGoodSet_div E F hσ
    filter_upwards [hlim.eventually (gt_mem_nhds (sq_pos_of_pos hδ₂_pos))] with i hi
    have hdi_pos : (0 : ℝ) < (d i : ℝ) := Nat.cast_pos.mpr (hσ.pos i)
    have hgood_i : ((Finset.univ \ soficGoodSet E F (σ i)).card : ℝ) ≤ δ₂ ^ 2 * (d i : ℝ) :=
      ((div_lt_iff₀ hdi_pos).mp hi).le
    obtain ⟨W, m, idx, c, D', hQ, hW_D, _, _⟩ :=
      exists_isSoficQuasitiling E F hδ₂_pos hδ₂_le_8
        (fun r ↦ (Group.isFolnerInvariant_iff.mp (hE_inv r)).1) hE_nest (σ i)
    have hW_compl : ((Finset.univ \ W).card : ℝ) ≤ δ₁ * (d i : ℝ) := by
      have hterm1 : (d i : ℝ) / q_base ^ k ≤ (δ₂ / 2) * (d i : ℝ) := by
        have hk' : 1 / q_base ^ k ≤ δ₂ / 2 := by
          have := hk.le
          rwa [inv_pow, inv_eq_one_div] at this
        calc (d i : ℝ) / q_base ^ k = (1 / q_base ^ k) * (d i : ℝ) := by ring
          _ ≤ (δ₂ / 2) * (d i : ℝ) := mul_le_mul_of_nonneg_right hk' hdi_pos.le
      have hgeom := geometric_series_finset_le hδ₂_pos k
      have hterm2 : (∑ s ∈ Finset.range k, 1 / q_base ^ s) *
          (δ₂ ^ 2 * (d i : ℝ) + ((Finset.univ \ soficGoodSet E F (σ i)).card : ℝ)) ≤
          4 * δ₂ * (d i : ℝ) := by
        have h1 : (∑ s ∈ Finset.range k, 1 / q_base ^ s) *
              (δ₂ ^ 2 * (d i : ℝ) + ((Finset.univ \ soficGoodSet E F (σ i)).card : ℝ)) ≤
            (q_base / (3 * δ₂ / 4)) * (2 * δ₂ ^ 2 * (d i : ℝ)) :=
          mul_le_mul hgeom (by linarith) (by positivity) (by positivity)
        have hq_le : q_base ≤ 3 / 2 := by dsimp [q_base]; linarith
        have h2 : (q_base / (3 * δ₂ / 4)) * (2 * δ₂ ^ 2 * (d i : ℝ)) =
            (8 / 3) * q_base * δ₂ * (d i : ℝ) := by field_simp [hδ₂_pos.ne']; ring
        nlinarith [mul_nonneg hδ₂_pos.le hdi_pos.le]
      dsimp [q_base] at hterm1 hterm2 ⊢
      have hδ₂_sum : (δ₂ / 2) * (d i : ℝ) + 4 * δ₂ * (d i : ℝ) ≤ δ₁ * (d i : ℝ) := by
        dsimp [δ₂]; nlinarith [hdi_pos.le]
      linarith
    have hW_card_ge : (1 - δ₁) * (d i : ℝ) ≤ (W.card : ℝ) := by
      have hsp : ((Finset.univ \ W).card : ℝ) + (W.card : ℝ) = (d i : ℝ) := by
        have hnat := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W)
        rw [Finset.card_univ, Fintype.card_fin] at hnat
        exact_mod_cast hnat
      linarith
    have hm_pos : 0 < m := by
      by_contra hm0; push Not at hm0
      have hm_eq : m = 0 := Nat.eq_zero_of_le_zero hm0
      subst hm_eq
      have hW0 : W = ∅ := by simp [hW_D]
      rw [hW0] at hW_card_ge; simp at hW_card_ge; nlinarith
    have hD'_inv : ∀ t : Fin m, Group.IsFolnerInvariant K₁ θ₁ (D' t) := fun t ↦
      hstab ((hE_inv (idx t)).mono_eps hδ₂_le_stab) (hQ.2.2.1 t)
        (le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hδ₂_le_stab 1)
          (Nat.cast_nonneg ((E (idx t)).card))) (hQ.2.2.2.1 t))
    obtain ⟨h, _, hH_card_sum, hH_inv_of_pos⟩ :=
      Group.exists_disjoint_right_translate_isFolnerInvariant K₁ hθ₁ m D' hD'_inv
    let H_i : Finset G := Finset.univ.biUnion fun t : Fin m ↦ (D' t).image (· * h t)
    have hHi_inv : Group.IsFolnerInvariant K₁ θ₁ H_i := hH_inv_of_pos hm_pos
    have hHi_ne : H_i.Nonempty := (Group.isFolnerInvariant_iff.mp hHi_inv).1
    have hcov_eq : hQ.coveredFinset = W := hW_D.symm
    have hHi_card : (1 - δ₁) * (d i : ℝ) ≤ (H_i.card : ℝ) := by
      have heq1 : H_i.card = hQ.coveredFinset.card := by
        rw [hH_card_sum, hQ.card_coveredFinset]
      rw [heq1, hcov_eq]; exact hW_card_ge
    have hτ_le : M₀ * √((((Finset.univ \ hQ.coveredFinset).card : ℝ) / (d i : ℝ)) +
        2 * (δ₂ + δ₂)) ≤ δ.1 := by
      have hrad : (((Finset.univ \ hQ.coveredFinset).card : ℝ) / (d i : ℝ)) +
          2 * (δ₂ + δ₂) ≤ 2 * δ₁ := by
        rw [hcov_eq]
        have hdiv : ((Finset.univ \ W).card : ℝ) / (d i : ℝ) ≤ δ₁ :=
          (div_le_iff₀ hdi_pos).mpr hW_compl
        dsimp [δ₂]; linarith
      have h5δ : 2 * δ₁ ≤ (δ.1 / (2 * M₀)) ^ 2 := by
        have hmul4 : δ₁ * 4 ≤ (δ.1 / (2 * M₀)) ^ 2 :=
          (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp hδ₁_le_δ
        exact (by linarith [hδ₁_pos.le] : 2 * δ₁ ≤ δ₁ * 4).trans hmul4
      calc M₀ * √((((Finset.univ \ hQ.coveredFinset).card : ℝ) / (d i : ℝ)) +
            2 * (δ₂ + δ₂))
          ≤ M₀ * √((δ.1 / (2 * M₀)) ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hrad.trans h5δ)) hM₀_pos.le
        _ = M₀ * (δ.1 / (2 * M₀)) := by rw [Real.sqrt_sq (by positivity)]
        _ = δ.1 / 2 := by field_simp [hM₀_pos.ne']
        _ ≤ δ.1 := (half_lt_self δ.2).le
    let Γ : X → ↥(soficMapSet G ρ F δ.1 (σ i)) := fun x ↦
      ⟨hQ.blockEncode x₀ (fun t ↦ h t • x),
        hQ.blockEncode_mem_soficMapSet (hσ.pos i) hδ₂_pos.le hδ₂_le_half hρ.nonneg
          hρ.dist_self hM₀_le hδ₂_pos.le hE_F hτ_le x₀ (fun t ↦ h t • x)⟩
    have hΓ_cont : Continuous Γ :=
      (hQ.continuous_blockEncode x₀).comp
        (continuous_pi fun t ↦ continuous_const_smul (h t)) |>.subtype_mk _
    have hΓ_dist : ∀ x y : X,
        groupDynDist G ρ H_i x y ≤ prodDistInfty ρ (Γ x).1 (Γ y).1 := fun x y ↦ by
      rw [groupDynDist_le_iff hHi_ne]
      intro g hg
      rcases Finset.mem_biUnion.mp hg with ⟨t, _, himg⟩
      rcases Finset.mem_image.mp himg with ⟨s, hsD, rfl⟩
      rw [mul_smul, mul_smul]
      exact hQ.le_prodDistInfty_blockEncode ρ x₀ (fun t' ↦ h t' • x) (fun t' ↦ h t' • y) hsD
    have hwidim_ge : widimWith (groupDynDist G ρ H_i) ε ≤
        widimWith (fun a b : ↥(soficMapSet G ρ F δ.1 (σ i)) ↦ prodDistInfty ρ a.1 b.1) ε :=
      widimWith_le_of_distanceIncreasing hΓ_cont hΓ_dist
    have : CompactSpace ↥(soficMapSet G ρ F δ.1 (σ i)) :=
      isCompact_iff_compactSpace.mp (isCompact_soficMapSet G hρ F δ.1 (σ i))
    have h_enat_ge : ((widimWith (groupDynDist G ρ H_i) ε).toNat : ℝ≥0∞) ≤
        (widimWith (fun a b : ↥(soficMapSet G ρ F δ.1 (σ i)) ↦ prodDistInfty ρ a.1 b.1)
          ε).toENNReal := by
      have htop_sofic :=
        (widimWith_lt_top (hρ.prodDistInfty_soficMapSet F δ.1 (hσ.pos i) (σ i)) hε).ne
      have hnat := ENat.toNat_le_toNat hwidim_ge htop_sofic
      calc ((widimWith (groupDynDist G ρ H_i) ε).toNat : ℝ≥0∞)
          ≤ ((widimWith (fun a b : ↥(soficMapSet G ρ F δ.1 (σ i)) ↦ prodDistInfty ρ a.1 b.1)
              ε).toNat : ℝ≥0∞) := Nat.cast_le.mpr hnat
        _ = (widimWith (fun a b : ↥(soficMapSet G ρ F δ.1 (σ i)) ↦ prodDistInfty ρ a.1 b.1)
              ε).toENNReal := by
            cases h : widimWith
                (fun a b : ↥(soficMapSet G ρ F δ.1 (σ i)) ↦ prodDistInfty ρ a.1 b.1) ε with
            | top => exact (htop_sofic h).elim
            | coe m => simp
    have hb_le_real : (b : ℝ) * (d i : ℝ) ≤ ((widimWith (groupDynDist G ρ H_i) ε).toNat : ℝ) := by
      have hH_dim := hH_bound H_i hHi_ne hHi_inv
      have h1 : (b : ℝ) ≤ ((b : ℝ) + γ) * (1 - δ₁) := by
        have hmul : δ₁ * ((b : ℝ) + γ) ≤ γ := by
          have hle1 : δ₁ * ((b : ℝ) + γ + 1) ≤ γ :=
            (le_div_iff₀ (by positivity)).mp hδ₁_le_γ
          nlinarith
        nlinarith
      calc (b : ℝ) * (d i : ℝ)
          ≤ (((b : ℝ) + γ) * (1 - δ₁)) * (d i : ℝ) :=
            mul_le_mul_of_nonneg_right h1 hdi_pos.le
        _ = ((b : ℝ) + γ) * ((1 - δ₁) * (d i : ℝ)) := by ring
        _ ≤ ((b : ℝ) + γ) * (H_i.card : ℝ) :=
            mul_le_mul_of_nonneg_left hHi_card (by positivity)
        _ ≤ ((widimWith (groupDynDist G ρ H_i) ε).toNat : ℝ) := hH_dim
    have hne_sofic : Nonempty ↥(soficMapSet G ρ F δ.1 (σ i)) := ⟨Γ x₀⟩
    rw [widimWithBot_eq_coe, divNatWithBot_coe]
    refine WithBot.coe_le_coe.mpr (le_trans ?_ (ENNReal.div_le_div_right h_enat_ge _))
    have hb_eq : (b : ℝ≥0∞) = ENNReal.ofReal (b : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    have hnat_eq : (((widimWith (groupDynDist G ρ H_i) ε).toNat : ℕ) : ℝ≥0∞) =
        ENNReal.ofReal ((widimWith (groupDynDist G ρ H_i) ε).toNat : ℝ) :=
      (ENNReal.ofReal_natCast _).symm
    have hd_eq : ((d i : ℕ) : ℝ≥0∞) = ENNReal.ofReal (d i : ℝ) := (ENNReal.ofReal_natCast _).symm
    rw [hb_eq, hnat_eq, hd_eq, ← ENNReal.ofReal_div_of_pos hdi_pos]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hdi_pos).mpr hb_le_real)
  exact le_limsup_of_frequently_le h_ev_ge.frequently (by isBoundedDefault)

/-- **Infinite amenable lower bound**: for any infinite discrete amenable group `G`
acting continuously on a nonempty compact metrizable space `X` and every sequential sofic
approximation `(d, σ)` of `G`,
$$\mathrm{mdim}(X, G) \le \mathrm{mdim}_\Sigma(X, G).$$ -/
theorem meanDim_le_soficMeanDim (G X : Type*) [Group G] [Infinite G]
    [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G] [TauCeti.Amenable G]
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [Nonempty X]
    [MulAction G X] [ContinuousConstSMul G X] {d : ℕ → ℕ} {σ : ∀ i, G → Equiv.Perm (Fin (d i))}
    (hσ : Group.IsSoficApproxSeq d σ) :
    (MulAction.meanDim G X : WithBot ℝ≥0∞) ≤ soficMeanDim G X d σ := by
  classical
  have hG_folner : TauCeti.HasFoelnerSets G := hasFoelnerSets_of_amenable G
  obtain ⟨ρ, hρ⟩ := TopologicalSpace.exists_isCompatibleMetric X
  obtain ⟨M₀, hM₀_one, hM₀_le⟩ : ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ x y : X, ρ x y ≤ M₀ := by
    obtain ⟨B, hB⟩ := (isCompact_univ : IsCompact (Set.univ : Set (X × X))).bddAbove_image
      hρ.continuous.continuousOn
    exact ⟨max B 1, le_max_right B 1, fun x y ↦
      (hB ⟨(x, y), mem_univ _, rfl⟩).trans (le_max_left B 1)⟩
  have hM₀_pos : 0 < M₀ := zero_lt_one.trans_le hM₀_one
  let x₀ : X := ‹Nonempty X›.some
  rw [soficMeanDim_eq_soficMeanDimWith G d σ hρ]
  have hsofic_nonneg : (0 : WithBot ℝ≥0∞) ≤ soficMeanDimWith G d σ ρ := by
    refine le_iSup_of_le ⟨1, zero_lt_one⟩ (le_iInf₂ fun F δ ↦ ?_)
    have hδ0 : 0 < δ.1 := δ.2
    let δ₁ : ℝ := min (1 / 8) ((δ.1 / (2 * M₀)) ^ 2 / 4)
    have hδ₁_pos : 0 < δ₁ := lt_min (by norm_num) (by positivity)
    have hδ₁_le_8 : δ₁ ≤ 1 / 8 := min_le_left _ _
    let δ₂ : ℝ := δ₁ / 8
    have hδ₂_pos : 0 < δ₂ := by positivity
    have hδ₂_le_8 : δ₂ ≤ 1 / 8 := by dsimp [δ₂]; linarith
    have hδ₂_le_half : δ₂ ≤ 1 / 2 := hδ₂_le_8.trans (by norm_num)
    let q_base : ℝ := 1 + 3 * δ₂ / 4
    have hq_gt_one : 1 < q_base := by dsimp [q_base]; linarith
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hδ₂_pos) (inv_lt_one_of_one_lt₀ hq_gt_one)
    obtain ⟨E, hE_ne, hE_F, hE_nest⟩ :=
      Group.exists_nested_isFolnerInvariant hG_folner ∅ F (half_pos hδ₂_pos)
        (by positivity : 0 < δ₂ ^ 2 / 2) k
    have h_ev : ∀ᶠ i in atTop,
        (0 : WithBot ℝ≥0∞) ≤ divNatWithBot
          (widimWithBot (fun a b : ↥(soficMapSet G ρ F δ.1 (σ i)) ↦ prodDistInfty ρ a.1 b.1) 1)
          (d i) := by
      have hlim := tendsto_card_sdiff_soficGoodSet_div E F hσ
      filter_upwards [hlim.eventually (gt_mem_nhds (sq_pos_of_pos hδ₂_pos))] with i hi
      have hdi_pos : (0 : ℝ) < (d i : ℝ) := Nat.cast_pos.mpr (hσ.pos i)
      have hgood_i : ((Finset.univ \ soficGoodSet E F (σ i)).card : ℝ) ≤ δ₂ ^ 2 * (d i : ℝ) :=
        ((div_lt_iff₀ hdi_pos).mp hi).le
      obtain ⟨W, m, idx, c, D', hQ, hW_D, _, _⟩ :=
        exists_isSoficQuasitiling E F hδ₂_pos hδ₂_le_8
          (fun r ↦ (Group.isFolnerInvariant_iff.mp (hE_ne r)).1) hE_nest (σ i)
      have hW_compl : ((Finset.univ \ W).card : ℝ) ≤ δ₁ * (d i : ℝ) := by
        have hterm1 : (d i : ℝ) / q_base ^ k ≤ (δ₂ / 2) * (d i : ℝ) := by
          have hk' : 1 / q_base ^ k ≤ δ₂ / 2 := by
            have := hk.le
            rwa [inv_pow, inv_eq_one_div] at this
          calc (d i : ℝ) / q_base ^ k = (1 / q_base ^ k) * (d i : ℝ) := by ring
            _ ≤ (δ₂ / 2) * (d i : ℝ) := mul_le_mul_of_nonneg_right hk' hdi_pos.le
        have hgeom := geometric_series_finset_le hδ₂_pos k
        have hterm2 : (∑ s ∈ Finset.range k, 1 / q_base ^ s) *
            (δ₂ ^ 2 * (d i : ℝ) + ((Finset.univ \ soficGoodSet E F (σ i)).card : ℝ)) ≤
            4 * δ₂ * (d i : ℝ) := by
          have h1 : (∑ s ∈ Finset.range k, 1 / q_base ^ s) *
                (δ₂ ^ 2 * (d i : ℝ) + ((Finset.univ \ soficGoodSet E F (σ i)).card : ℝ)) ≤
              (q_base / (3 * δ₂ / 4)) * (2 * δ₂ ^ 2 * (d i : ℝ)) :=
            mul_le_mul hgeom (by linarith) (by positivity) (by positivity)
          have hq_le : q_base ≤ 3 / 2 := by dsimp [q_base]; linarith
          have h2 : (q_base / (3 * δ₂ / 4)) * (2 * δ₂ ^ 2 * (d i : ℝ)) =
              (8 / 3) * q_base * δ₂ * (d i : ℝ) := by field_simp [hδ₂_pos.ne']; ring
          nlinarith [mul_nonneg hδ₂_pos.le hdi_pos.le]
        dsimp [q_base] at hterm1 hterm2 ⊢
        have hδ₂_sum : (δ₂ / 2) * (d i : ℝ) + 4 * δ₂ * (d i : ℝ) ≤ δ₁ * (d i : ℝ) := by
          dsimp [δ₂]; nlinarith [hdi_pos.le]
        linarith
      have hτ_le : M₀ * √((((Finset.univ \ hQ.coveredFinset).card : ℝ) / (d i : ℝ)) +
          2 * (δ₂ + δ₂ / 2)) ≤ δ.1 := by
        have hrad : (((Finset.univ \ hQ.coveredFinset).card : ℝ) / (d i : ℝ)) +
            2 * (δ₂ + δ₂ / 2) ≤ 4 * δ₁ := by
          have hcov_eq : hQ.coveredFinset = W := hW_D.symm
          have hdiv : ((Finset.univ \ hQ.coveredFinset).card : ℝ) / (d i : ℝ) ≤ δ₁ := by
            rw [hcov_eq]
            exact (div_le_iff₀ hdi_pos).mpr hW_compl
          dsimp [δ₂]; linarith
        have h4δ : 4 * δ₁ ≤ (δ.1 / (2 * M₀)) ^ 2 := by
          have h1 : δ₁ ≤ (δ.1 / (2 * M₀)) ^ 2 / 4 := min_le_right _ _
          linarith
        calc M₀ * √((((Finset.univ \ hQ.coveredFinset).card : ℝ) / (d i : ℝ)) +
              2 * (δ₂ + δ₂ / 2))
            ≤ M₀ * √((δ.1 / (2 * M₀)) ^ 2) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hrad.trans h4δ)) hM₀_pos.le
          _ = M₀ * (δ.1 / (2 * M₀)) := by rw [Real.sqrt_sq (by positivity)]
          _ = δ.1 / 2 := by field_simp [hM₀_pos.ne']
          _ ≤ δ.1 := (half_lt_self δ.2).le
      have hmem := hQ.blockEncode_mem_soficMapSet (hσ.pos i) hδ₂_pos.le hδ₂_le_half hρ.nonneg
        hρ.dist_self hM₀_le (by positivity) hE_F hτ_le x₀ (fun _ ↦ x₀)
      have : Nonempty ↥(soficMapSet G ρ F δ.1 (σ i)) := ⟨⟨hQ.blockEncode x₀ (fun _ ↦ x₀), hmem⟩⟩
      rw [widimWithBot_eq_coe, divNatWithBot_coe]
      exact WithBot.coe_le_coe.mpr bot_le
    exact le_limsup_of_frequently_le h_ev.frequently (by isBoundedDefault)
  cases hval : soficMeanDimWith G d σ ρ with
  | bot =>
    rw [hval] at hsofic_nonneg
    exact False.elim (not_le_of_gt (WithBot.bot_lt_coe 0) hsofic_nonneg)
  | coe r =>
    refine WithBot.coe_le_coe.mpr (le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_)
    lift b to ℝ≥0 using (hb.trans_le (le_top : MulAction.meanDim G X ≤ ⊤)).ne
    have hlt_mean : (b : ℝ≥0∞) < MulAction.meanDim G X := hb
    obtain ⟨ε, γ, K₁, θ₁, hε, hγ, hθ₁, hH_bound⟩ :=
      exists_isFolnerInvariant_widimWith_ge_of_ofReal_lt_meanDim hρ hlt_mean
    have hle_sup :
        (⨅ (F : Finset G) (δ : {r : ℝ // 0 < r}),
          limsup (fun i ↦ divNatWithBot
            (widimWithBot (fun a b : ↥(soficMapSet G ρ F δ.1 (σ i)) ↦ prodDistInfty ρ a.1 b.1) ε)
            (d i)) atTop) ≤ (r : WithBot ℝ≥0∞) :=
      hval ▸ le_iSup (fun e : {e : ℝ // 0 < e} ↦ ⨅ (F : Finset G) (δ : {r : ℝ // 0 < r}),
        limsup (fun i ↦ divNatWithBot
          (widimWithBot (fun a b : ↥(soficMapSet G ρ F δ.1 (σ i)) ↦ prodDistInfty ρ a.1 b.1) e.1)
          (d i)) atTop) ⟨ε, hε⟩
    exact WithBot.coe_le_coe.mp ((le_iInf₂ fun F δ ↦
      ofReal_le_limsup_soficMapSet_of_lt_meanDim hσ hG_folner hρ hM₀_one hM₀_le hε hγ hθ₁
        hH_bound F δ).trans hle_sup)

/-- **Hanfeng Li's amenable equivalence theorem**: for every continuous action of an infinite
discrete amenable group `G` on a nonempty compact metrizable space `X` and every
sequential sofic approximation `(d, σ)` of `G`,
$$\mathrm{mdim}_\Sigma(X, G) = \mathrm{mdim}(X, G).$$ -/
theorem soficMeanDim_eq_meanDim (G X : Type*) [Group G] [Infinite G]
    [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G] [TauCeti.Amenable G]
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [Nonempty X]
    [MulAction G X] [ContinuousConstSMul G X] {d : ℕ → ℕ} {σ : ∀ i, G → Equiv.Perm (Fin (d i))}
    (hσ : Group.IsSoficApproxSeq d σ) :
    soficMeanDim G X d σ = (MulAction.meanDim G X : WithBot ℝ≥0∞) :=
  le_antisymm (soficMeanDim_le_meanDim G X hσ) (meanDim_le_soficMeanDim G X hσ)

end AmenableLowerBound

end Dynamics
