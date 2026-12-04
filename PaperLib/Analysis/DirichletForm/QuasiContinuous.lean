/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DirichletForm.Capacity

import PaperLib.MeasureTheory.Constructions.OpenSection
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.UrysohnsLemma

/-!
# Choquet Inner Regularity, Compact Capacity, Equilibrium Potentials, and Quasi-Continuity

Choquet capacity theorem for Borel sets (`cap_eq_iSup_isCompact`), approximation of compact
capacity by compactly supported continuous functions (`cap_isCompact_eq_iInf_cc`), polar sets
(`IsPolar`), quasi-everywhere predicates (`QuasiEverywhere`), quasi-continuous functions
(`IsQuasiContinuous`), existence of equilibrium potentials (`exists_equilibriumPotential`),
existence and quasi-everywhere uniqueness of quasi-continuous representatives
(`exists_quasiContinuous_rep`, `quasiEverywhere_eq_of_isQuasiContinuous`), and concrete `Bool`
witnesses (`isRegularDirichletForm_boolTwoPoint`, `boolTwoPoint_cap_singleton_pos`).

## Main declarations

* `Analysis.DirichletForm.cap_iUnion_eq_iSup_of_monotone`,
  `Analysis.DirichletForm.cap_eq_iSup_isCompact`: upward continuity along arbitrary monotone
  sequences and Choquet inner regularity on Borel sets (`[FOT11, Thm 2.1.1]`).
* `Analysis.DirichletForm.cap_isCompact_eq_iInf_cc`: compact capacity via `C_c(X, ℝ)`
  (`[FOT11, Lem 2.2.7]`).
* `Analysis.DirichletForm.IsPolar`, `Analysis.DirichletForm.QuasiEverywhere`,
  `Analysis.DirichletForm.IsQuasiContinuous`: polar sets, quasi-everywhere properties, and
  quasi-continuity.
* `Analysis.DirichletForm.exists_equilibriumPotential`: existence of equilibrium potentials for
  sets of finite capacity (`[FOT11, Thm 2.1.5]`).
* `Analysis.DirichletForm.exists_quasiContinuous_rep`,
  `Analysis.DirichletForm.quasiEverywhere_eq_of_isQuasiContinuous`: existence and
  quasi-everywhere uniqueness of quasi-continuous representatives (`[ChenFuku, Thm 2.3.4]`,
  `[FOT11, Lem 2.1.4, Thm 2.1.3]`).
* `Analysis.isRegularDirichletForm_boolTwoPoint`, `Analysis.boolTwoPoint_cap_singleton_pos`:
  concrete non-degenerate regularity and positive-capacity witness on `Bool`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped CompactlySupported ENNReal InnerProductSpace ZeroAtInfty

namespace Analysis

namespace DirichletForm

/-! ### Section 1: Choquet Inner Regularity and Compact Capacity via `C_c(X, ℝ)` -/

section ChoquetAndCompact

variable {X : Type*} [MeasurableSpace X] {m : Measure X}

private lemma lp_norm_sq_eq_integral (w : Lp ℝ 2 m) : ‖w‖ ^ 2 = ∫ x, (w x) ^ 2 ∂m := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, sq]

private lemma norm_sub_sq_real {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * inner ℝ x y := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm y x]; ring

private lemma norm_add_smul_sq_real {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (t : ℝ) : ‖x + t • y‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * inner ℝ x y + t ^ 2 * ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, real_inner_comm y x]; ring

private lemma openCap_le_of_ae {Q : DirichletForm m} {O : Set X} {u : Q.domain}
    (hu : ∀ᵐ x ∂m.restrict O, 1 ≤ (u : Lp ℝ 2 m) x) :
    openCap Q O ≤ ENNReal.ofReal (Q.formNormSq u) := by
  rw [openCap_def]
  exact iInf_le_of_le u (iInf_le_of_le hu le_rfl)

private lemma exists_unitCutoff_admissible_qc (Q : DirichletForm m) (O : Set X)
    {u : Q.domain} (hu : ∀ᵐ x ∂m.restrict O, 1 ≤ (u : Lp ℝ 2 m) x) :
    ∃ v : Q.domain, 0 ≤ (v : Lp ℝ 2 m) ∧ (v : Lp ℝ 2 m) ≤ᵐ[m] (1 : X → ℝ) ∧
      (∀ᵐ x ∂m.restrict O, 1 ≤ (v : Lp ℝ 2 m) x) ∧ Q.formNormSq v ≤ Q.formNormSq u := by
  obtain ⟨v, hv_ae, hv_form⟩ := Q.markov u
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · rw [← Lp.coeFn_nonneg]
    exact hv_ae.mono fun x hx ↦ by rw [Pi.zero_apply, hx]; exact unitCutoff_nonneg _
  · exact hv_ae.mono fun x hx ↦ by rw [Pi.one_apply, hx]; exact unitCutoff_le_one _
  · filter_upwards [hu, ae_restrict_of_ae hv_ae] with x h1 h2
    rw [h2]
    exact (unitCutoff_of_one_le h1).ge
  · have hlp_le : ‖(v : Lp ℝ 2 m)‖ ^ 2 ≤ ‖(u : Lp ℝ 2 m)‖ ^ 2 := by
      rw [lp_norm_sq_eq_integral, lp_norm_sq_eq_integral]
      refine integral_mono_ae (Lp.memLp _).integrable_sq (Lp.memLp _).integrable_sq ?_
      filter_upwards [hv_ae] with x hx
      rw [hx]
      have hab := abs_unitCutoff_sub_le (u.1 x) 0
      rw [unitCutoff_zero, sub_zero, sub_zero] at hab
      nlinarith [sq_abs (unitCutoff (u.1 x)), sq_abs (u.1 x),
        abs_nonneg (unitCutoff (u.1 x)), abs_nonneg (u.1 x)]
    simp only [ClosedMarkovForm.formNormSq_def]
    linarith

private lemma convex_ae_one_le_set_qc (Q : DirichletForm m) (O : Set X) :
    Convex ℝ {w : Q.FormHilbert | ∀ᵐ x ∂m.restrict O, 1 ≤ (w.val : Lp ℝ 2 m) x} := by
  intro u hu v hv a b ha hb hab
  change ∀ᵐ x ∂m.restrict O, 1 ≤ (a • u.val.1 + b • v.val.1) x
  filter_upwards [hu, hv,
    ae_restrict_of_ae (Lp.coeFn_add (a • u.val.1) (b • v.val.1)),
    ae_restrict_of_ae (Lp.coeFn_smul a u.val.1),
    ae_restrict_of_ae (Lp.coeFn_smul b v.val.1)] with x hux hvx hadd hsm1 hsm2
  rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  calc (1 : ℝ) = a * 1 + b * 1 := by linarith
    _ ≤ a * u.val.1 x + b * v.val.1 x :=
        add_le_add (mul_le_mul_of_nonneg_left hux ha) (mul_le_mul_of_nonneg_left hvx hb)

/-- Upward continuity of `cap` along arbitrary monotone sequences of sets (Choquet's lemma):
`Monotone A → cap Q (⋃ n, A n) = ⨆ n, cap Q (A n)`. -/
theorem cap_iUnion_eq_iSup_of_monotone [TopologicalSpace X] (Q : DirichletForm m)
    {A : ℕ → Set X} (hmono : Monotone A) :
    cap Q (⋃ n, A n) = ⨆ n, cap Q (A n) := by
  refine le_antisymm ?_ (iSup_le fun n ↦ cap_mono Q (subset_iUnion A n))
  by_cases htop : ⨆ n, cap Q (A n) = ⊤
  · rw [htop]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hterm_lt : ∀ n : ℕ, cap Q (A n) < ⊤ := fun n ↦
    lt_of_le_of_lt (le_iSup (fun k ↦ cap Q (A k)) n) (Ne.lt_top htop)
  let δ : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal ((ε : ℝ) / 2 ^ (n + 1))
  have hex_O : ∀ n : ℕ, ∃ O : Set X, IsOpen O ∧ A n ⊆ O ∧ openCap Q O ≤ cap Q (A n) + δ n := by
    intro n
    have hlt : cap Q (A n) < cap Q (A n) + δ n :=
      ENNReal.lt_add_right (hterm_lt n).ne (by dsimp [δ]; positivity)
    rw [cap_def] at hlt
    obtain ⟨O, h1⟩ := iInf_lt_iff.mp hlt
    obtain ⟨hO, h2⟩ := iInf_lt_iff.mp h1
    obtain ⟨hAO, hbd⟩ := iInf_lt_iff.mp h2
    exact ⟨O, hO, hAO, hbd.le⟩
  choose O hO hAO hO_bd using hex_O
  let U : ℕ → Set X := Nat.rec (O 0) fun n prev ↦ prev ∪ O (n + 1)
  have hU_open : ∀ n : ℕ, IsOpen (U n) := fun n ↦ by
    induction n with
    | zero => exact hO 0
    | succ n ih => exact ih.union (hO (n + 1))
  have hU_mono : Monotone U := monotone_nat_of_le_succ fun _ ↦ subset_union_left
  have hAU : ∀ n : ℕ, A n ⊆ U n := fun n ↦ by
    cases n with
    | zero => exact hAO 0
    | succ n => exact (hAO (n + 1)).trans subset_union_right
  have hU_bd : ∀ n : ℕ, openCap Q (U n) ≤ cap Q (A n) + ∑ k ∈ Finset.range (n + 1), δ k := by
    intro n
    induction n with
    | zero => simpa [U, Finset.sum_range_one] using hO_bd 0
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc]
      have hcap_inter : cap Q (A n) ≤ openCap Q (U n ∩ O (n + 1)) := by
        rw [← cap_eq_openCap Q ((hU_open n).inter (hO (n + 1)))]
        exact cap_mono Q (subset_inter (hAU n) ((hmono (Nat.le_succ n)).trans (hAO (n + 1))))
      have h1 : openCap Q (U (n + 1)) + cap Q (A n) ≤
          (cap Q (A n) + ∑ k ∈ Finset.range (n + 1), δ k) +
            (cap Q (A (n + 1)) + δ (n + 1)) :=
        (add_le_add_right hcap_inter _).trans
          ((openCap_union_add_inter_le Q (U n) (O (n + 1))).trans (add_le_add ih (hO_bd (n + 1))))
      have h2 : openCap Q (U (n + 1)) + cap Q (A n) ≤
          (cap Q (A (n + 1)) + ∑ k ∈ Finset.range (n + 1), δ k + δ (n + 1)) + cap Q (A n) :=
        h1.trans_eq (by ac_rfl)
      exact (ENNReal.add_le_add_iff_right (hterm_lt n).ne).mp h2
  have hsum_le : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), δ k ≤ ENNReal.ofReal ε := by
    intro n
    have hgeom : Summable (fun k : ℕ ↦ ((ε : ℝ) / 2) * ((1 / 2 : ℝ) ^ k)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hcongr : (fun k : ℕ ↦ (ε : ℝ) / 2 ^ (k + 1)) =
        fun k : ℕ ↦ ((ε : ℝ) / 2) * ((1 / 2 : ℝ) ^ k) := by
      ext k; rw [pow_succ', one_div, inv_pow]; ring
    have hsum_eq : ∑' k : ℕ, δ k = ENNReal.ofReal ε := by
      dsimp only [δ]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hcongr ▸ hgeom), hcongr,
        tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      congr 1; ring
    exact (sum_le_tsum (Finset.range (n + 1))).trans hsum_eq.le
  calc cap Q (⋃ n, A n)
      ≤ cap Q (⋃ n, U n) := cap_mono Q (iUnion_mono hAU)
    _ = ⨆ n, cap Q (U n) := cap_iUnion_eq_iSup_of_isOpen Q hU_mono hU_open
    _ ≤ (⨆ n, cap Q (A n)) + ENNReal.ofReal ε := by
        refine iSup_le fun n ↦ ?_
        rw [cap_eq_openCap Q (hU_open n)]
        exact (hU_bd n).trans (add_le_add (le_iSup (fun k ↦ cap Q (A k)) n) (hsum_le n))
    _ ≤ (⨆ n, cap Q (A n)) + (ε : ℝ≥0∞) :=
        add_le_add_right ENNReal.ofReal_coe_nnreal.le _

section Choquet

variable [TopologicalSpace X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [T2Space X] [BorelSpace X]

/-- **Choquet Inner Regularity (`[FOT11, Thm 2.1.1]`)**: on a locally compact second-countable
Hausdorff space, every Borel set `A` satisfies
`cap Q A = ⨆ (K : Set X) (_ : IsCompact K) (_ : K ⊆ A), cap Q K`. -/
theorem cap_eq_iSup_isCompact (Q : DirichletForm m) {A : Set X} (hA : MeasurableSet A) :
    cap Q A = ⨆ (K : Set X) (_ : IsCompact K) (_ : K ⊆ A), cap Q K := by
  refine le_antisymm ?_ (iSup_le fun K ↦ iSup_le fun _ ↦ iSup_le fun hKA ↦ cap_mono Q hKA)
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀A⟩
  · rw [cap_empty]; exact bot_le
  have _ : PolishSpace X := inferInstance
  obtain ⟨β, hβ_top, hβ_pol, f₀, hf₀_cont, hf₀_range⟩ :=
    analyticSet_iff_exists_polishSpace_range.mp hA.analyticSet
  have hβ_ne : Nonempty β := by
    rw [← hf₀_range] at hx₀A
    obtain ⟨b₀, _⟩ := hx₀A
    exact ⟨b₀⟩
  obtain ⟨g₀, hg₀_cont, hg₀_surj⟩ :=
    @PolishSpace.exists_nat_nat_continuous_surjective β hβ_top hβ_pol hβ_ne
  let f : (ℕ → ℕ) → X := f₀ ∘ g₀
  have hf_cont : Continuous f := hf₀_cont.comp hg₀_cont
  have hf_range : range f = A := by rw [range_comp, hg₀_surj.range_eq, image_univ, hf₀_range]
  refine le_of_forall_lt fun r₀ hr₀ ↦ ?_
  obtain ⟨r, hr₀r, hr⟩ := exists_between hr₀
  let L : CompactExhaustion X := CompactExhaustion.choice X
  have hA_union : A = ⋃ n : ℕ, A ∩ L n := by
    rw [← inter_iUnion, L.iUnion_eq, inter_univ]
  have hmono_AL : Monotone (fun n : ℕ ↦ A ∩ L n) := fun a b hab ↦
    inter_subset_inter_right A (L.subset hab)
  have hr_AL : r < ⨆ n : ℕ, cap Q (A ∩ L n) := by
    rw [← cap_iUnion_eq_iSup_of_monotone Q hmono_AL, ← hA_union]
    exact hr
  obtain ⟨m₀, hm₀⟩ := lt_iSup_iff.mp hr_AL
  let F₀ : Set (ℕ → ℕ) := f ⁻¹' L m₀
  have hF₀_closed : IsClosed F₀ := (L.isCompact m₀).isClosed.preimage hf_cont
  have hf_F₀ : f '' F₀ = A ∩ L m₀ := by
    rw [← hf_range, Set.image_preimage_eq_inter_range, inter_comm]
  let cyl : (ℕ → ℕ) → ℕ → Set (ℕ → ℕ) := fun k n ↦
    F₀ ∩ {α : ℕ → ℕ | ∀ i ≤ n, α i ≤ k i}
  have hex_k : ∃ k : ℕ → ℕ, ∀ n : ℕ, r < cap Q (f '' cyl k n) := by
    have hstep : ∀ (n : ℕ) (S : Set (ℕ → ℕ)), r < cap Q (f '' S) →
        ∃ m : ℕ, r < cap Q (f '' (S ∩ {α : ℕ → ℕ | α n ≤ m})) := by
      intro n S hrS
      have hS_union : f '' S = ⋃ m : ℕ, f '' (S ∩ {α : ℕ → ℕ | α n ≤ m}) := by
        ext x
        simp only [mem_image, mem_inter_iff, mem_ofPred_eq, mem_iUnion]
        exact ⟨fun ⟨α, hαS, hfx⟩ ↦ ⟨α n, α, ⟨hαS, le_rfl⟩, hfx⟩,
          fun ⟨_, α, ⟨hαS, _⟩, hfx⟩ ↦ ⟨α, hαS, hfx⟩⟩
      have hmono_S : Monotone (fun m : ℕ ↦ f '' (S ∩ {α : ℕ → ℕ | α n ≤ m})) := fun a b hab ↦
        image_mono (inter_subset_inter_right S fun α (h : α n ≤ a) ↦ h.trans hab)
      have hr' : r < ⨆ m : ℕ, cap Q (f '' (S ∩ {α : ℕ → ℕ | α n ≤ m})) := by
        rw [← cap_iUnion_eq_iSup_of_monotone Q hmono_S, ← hS_union]
        exact hrS
      exact lt_iSup_iff.mp hr'
    have hex0 : ∃ k₀ : ℕ, r < cap Q (f '' (F₀ ∩ {α : ℕ → ℕ | ∀ i ≤ 0, α i ≤ k₀})) := by
      obtain ⟨k₀, hk₀⟩ := hstep 0 F₀ (by rwa [hf_F₀])
      refine ⟨k₀, ?_⟩
      convert hk₀ using 3
      ext α; simp
    let build : (n : ℕ) →
        {g : ℕ → ℕ // r < cap Q (f '' (F₀ ∩ {α : ℕ → ℕ | ∀ i ≤ n, α i ≤ g i}))} :=
      Nat.rec
        (let k₀ := Classical.choose hex0
         ⟨fun _ ↦ k₀, Classical.choose_spec hex0⟩)
        (fun n ih ↦
          let S := F₀ ∩ {α : ℕ → ℕ | ∀ i ≤ n, α i ≤ ih.1 i}
          let hstep_n := hstep (n + 1) S ih.2
          let m := Classical.choose hstep_n
          ⟨Function.update ih.1 (n + 1) m, by
            convert Classical.choose_spec hstep_n using 3
            ext α
            simp only [S, mem_inter_iff, mem_ofPred_eq, Function.update_apply]
            refine ⟨fun ⟨hF, hall⟩ ↦ ⟨⟨hF, fun i hi ↦ ?_⟩, ?_⟩,
              fun ⟨⟨hF, hall⟩, hm'⟩ ↦ ⟨hF, fun i hi ↦ ?_⟩⟩
            · have h1 := hall i (hi.trans (Nat.le_succ n))
              rwa [ite_eq_right_iff.mpr fun h ↦
                absurd h (Nat.ne_of_lt (Nat.lt_succ_of_le hi))] at h1
            · have h1 := hall (n + 1) le_rfl
              rwa [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h1
            · rcases Nat.of_le_succ hi with hin | rfl
              · rw [ite_eq_right_iff.mpr fun h ↦
                  absurd h (Nat.ne_of_lt (Nat.lt_succ_of_le hin))]
                exact hall i hin
              · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
                exact hm'⟩)
    have hbuild_agree : ∀ (m i : ℕ), i ≤ m → (build m).1 i = (build i).1 i := by
      intro m i him
      induction m with
      | zero => obtain rfl := Nat.le_zero.mp him; rfl
      | succ m ih =>
        rcases Nat.of_le_succ him with him' | rfl
        · dsimp only [build]
          rw [Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_le him'))]
          exact ih him'
        · rfl
    refine ⟨fun n ↦ (build n).1 n, fun n ↦ ?_⟩
    convert (build n).2 using 3
    ext α
    simp only [cyl, mem_inter_iff, mem_ofPred_eq]
    exact and_congr_right fun _ ↦ forall₂_congr fun i hi ↦ by rw [hbuild_agree n i hi]
  obtain ⟨k, hk⟩ := hex_k
  let P : Set (ℕ → ℕ) := F₀ ∩ {α : ℕ → ℕ | ∀ n : ℕ, α n ≤ k n}
  have hpi_comp : IsCompact (Set.pi Set.univ fun n : ℕ ↦ Set.Iic (k n)) :=
    isCompact_univ_pi fun n ↦ (Set.finite_le_nat (k n)).isCompact
  have hP_comp : IsCompact P := by
    have heq_pi : P = F₀ ∩ Set.pi Set.univ fun n : ℕ ↦ Set.Iic (k n) := by
      ext α; simp [P, Pi.le_def]
    rw [heq_pi]
    exact hpi_comp.inter_left hF₀_closed
  let K : Set X := f '' P
  have hK_comp : IsCompact K := hP_comp.image hf_cont
  have hKA : K ⊆ A := by
    rintro _ ⟨α, _, rfl⟩
    rw [← hf_range]
    exact mem_range_self α
  let K_seq : ℕ → Set X := fun n ↦ closure (f '' cyl k n)
  have hK_seq_comp : ∀ n : ℕ, IsCompact (K_seq n) := fun n ↦
    (L.isCompact m₀).of_isClosed_subset isClosed_closure
      (closure_minimal (by rintro _ ⟨α, ⟨hαF, _⟩, rfl⟩; exact hαF) (L.isCompact m₀).isClosed)
  have hK_seq_anti : Antitone K_seq := fun a b hab ↦
    closure_mono (image_mono (inter_subset_inter_right F₀
      fun α (h : ∀ i ≤ b, α i ≤ k i) i hi ↦ h i (hi.trans hab)))
  have hK_eq_iInter : K = ⋂ n : ℕ, K_seq n := by
    refine Subset.antisymm (subset_iInter fun n ↦ ?_) fun x hx ↦ ?_
    · refine subset_closure.trans' (image_mono ?_)
      exact inter_subset_inter_right F₀ fun α (h : ∀ i, α i ≤ k i) i _ ↦ h i
    · rw [mem_iInter] at hx
      let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
      have hex_α : ∀ n : ℕ, ∃ α ∈ cyl k n, dist (f α) x < 1 / ((n : ℝ) + 1) := by
        intro n
        obtain ⟨y, ⟨α, hα, rfl⟩, hyx⟩ := Metric.mem_closure_iff.mp (hx n)
          (1 / ((n : ℝ) + 1)) (by positivity)
        rw [dist_comm] at hyx
        exact ⟨α, hα, hyx⟩
      choose α hα_cyl hα_dist using hex_α
      let β : ℕ → ℕ → ℕ := fun n i ↦ if i ≤ n then α n i else 0
      have hβ_mem_pi : ∀ n : ℕ, β n ∈ Set.pi Set.univ fun i : ℕ ↦ Set.Iic (k i) := by
        intro n i _
        dsimp only [β]
        split_ifs with hin
        · exact (hα_cyl n).2 i hin
        · exact Nat.zero_le _
      obtain ⟨γ, hγ_pi, φ, hφ_mono, hφ_lim⟩ := hpi_comp.tendsto_subseq hβ_mem_pi
      have hα_lim : Tendsto (fun m ↦ α (φ m)) atTop (𝓝 γ) := by
        rw [tendsto_pi_nhds] at hφ_lim ⊢
        intro i
        have h_ev : ∀ᶠ m in atTop, α (φ m) i = β (φ m) i := by
          filter_upwards [eventually_ge_atTop i] with m hm
          dsimp only [β]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (hm.trans (hφ_mono.id_le m)) h]
        exact (hφ_lim i).congr' (h_ev.mono fun _ h ↦ h.symm)
      have hγ_F₀ : γ ∈ F₀ := hF₀_closed.mem_of_tendsto hα_lim
        (Eventually.of_forall fun m ↦ (hα_cyl (φ m)).1)
      have hf_lim1 : Tendsto (fun m ↦ f (α (φ m))) atTop (𝓝 (f γ)) :=
        hf_cont.continuousAt.tendsto.comp hα_lim
      have hf_lim2 : Tendsto (fun m ↦ f (α (φ m))) atTop (𝓝 x) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun m hm ↦ ?_⟩
        have h1 : (1 : ℝ) / ((φ m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right (hm.trans (hφ_mono.id_le m)) 1)
        exact (hα_dist (φ m)).trans (h1.trans_lt hN)
      rw [tendsto_nhds_unique hf_lim2 hf_lim1]
      exact ⟨γ, ⟨hγ_F₀, fun i ↦ hγ_pi i trivial⟩, rfl⟩
  have hr_le_K : r ≤ cap Q K := by
    rw [hK_eq_iInter, cap_iInter_eq_iInf_of_isCompact Q hK_seq_anti hK_seq_comp]
    exact le_iInf fun n ↦ (hk n).le.trans (cap_mono Q subset_closure)
  exact lt_of_lt_of_le (hr₀r.trans_le hr_le_K)
    (le_iSup_of_le K (le_iSup_of_le hK_comp (le_iSup_of_le hKA le_rfl)))

end Choquet

section CompactCapacity

private def approxFormEnergy_qc (Q : DirichletForm m) {β : ℝ} (hβ : 0 < β) (f : Lp ℝ 2 m) : ℝ :=
  β * inner ℝ (f - β • Q.resolvent hβ f) f

private def approxResElement_qc (Q : DirichletForm m) {β : ℝ} (hβ : 0 < β) (f : Lp ℝ 2 m) :
    Q.domain :=
  ⟨β • Q.resolvent hβ f, Q.domain.smul_mem β (Q.resolvent_mem_domain hβ f)⟩

private lemma form_approxResElement_qc (Q : DirichletForm m) {β : ℝ} (hβ : 0 < β)
    (f : Lp ℝ 2 m) (v : Q.domain) :
    Q.form (approxResElement_qc Q hβ f) v =
      β * inner ℝ (f - β • Q.resolvent hβ f) (v : Lp ℝ 2 m) := by
  have hvar := Q.form_resolvent_add_smul_inner hβ f v
  change Q.form (β • ⟨Q.resolvent hβ f, Q.resolvent_mem_domain hβ f⟩) v = _
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, inner_sub_left, inner_smul_left,
    starRingEnd_apply, star_trivial]
  linear_combination β * hvar

private lemma approxFormEnergy_qc_eq (Q : DirichletForm m) {β : ℝ} (hβ : 0 < β)
    (f : Lp ℝ 2 m) :
    approxFormEnergy_qc Q hβ f =
      Q.form (approxResElement_qc Q hβ f) (approxResElement_qc Q hβ f) +
        β * ‖f - β • Q.resolvent hβ f‖ ^ 2 := by
  have hform := form_approxResElement_qc Q hβ f (approxResElement_qc Q hβ f)
  change Q.form (approxResElement_qc Q hβ f) (approxResElement_qc Q hβ f) =
    β * inner ℝ (f - β • Q.resolvent hβ f) (β • Q.resolvent hβ f) at hform
  rw [hform, ← real_inner_self_eq_norm_sq, approxFormEnergy_qc]
  have hid : inner ℝ (f - β • Q.resolvent hβ f) f =
      inner ℝ (f - β • Q.resolvent hβ f) (β • Q.resolvent hβ f) +
        inner ℝ (f - β • Q.resolvent hβ f) (f - β • Q.resolvent hβ f) := by
    rw [← inner_add_right, add_sub_cancel]
  rw [hid]; ring

private lemma approxFormEnergy_qc_le_form (Q : DirichletForm m) {β : ℝ} (hβ : 0 < β)
    (u : Q.domain) : approxFormEnergy_qc Q hβ (u : Lp ℝ 2 m) ≤ Q.form u u := by
  have h1 : approxFormEnergy_qc Q hβ u.1 = Q.form (approxResElement_qc Q hβ u.1) u :=
    (form_approxResElement_qc Q hβ u.1 u).symm
  have h2 : Q.form (approxResElement_qc Q hβ u.1) (approxResElement_qc Q hβ u.1) ≤
      approxFormEnergy_qc Q hβ u.1 := by
    linarith [approxFormEnergy_qc_eq Q hβ u.1,
      mul_nonneg hβ.le (sq_nonneg ‖u.1 - β • Q.resolvent hβ u.1‖)]
  have hnn : 0 ≤ approxFormEnergy_qc Q hβ u.1 := by
    rw [approxFormEnergy_qc_eq]; exact add_nonneg (Q.nonneg _) (mul_nonneg hβ.le (sq_nonneg _))
  have hle : approxFormEnergy_qc Q hβ u.1 ≤
      Real.sqrt (approxFormEnergy_qc Q hβ u.1) * Real.sqrt (Q.form u u) := by
    have h1' : approxFormEnergy_qc Q hβ u.1 ≤ |Q.form (approxResElement_qc Q hβ u.1) u| :=
      h1 ▸ le_abs_self _
    exact h1'.trans ((Q.abs_le_sqrt_mul_sqrt _ u).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _)))
  have hsq : approxFormEnergy_qc Q hβ u.1 ^ 2 ≤ approxFormEnergy_qc Q hβ u.1 * Q.form u u :=
    (pow_le_pow_left₀ hnn hle 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt hnn, Real.sq_sqrt (Q.nonneg u)])
  nlinarith [Q.nonneg u]

private lemma form_approxResElement_qc_sub_le (Q : DirichletForm m) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hαβ : α ≤ β) (f : Lp ℝ 2 m) :
    Q.form (approxResElement_qc Q hβ f - approxResElement_qc Q hα f)
        (approxResElement_qc Q hβ f - approxResElement_qc Q hα f) +
      α * ‖(approxResElement_qc Q hβ f : Lp ℝ 2 m) -
        (approxResElement_qc Q hα f : Lp ℝ 2 m)‖ ^ 2 ≤
      approxFormEnergy_qc Q hβ f - approxFormEnergy_qc Q hα f := by
  let wβ : Q.domain := approxResElement_qc Q hβ f
  let wα : Q.domain := approxResElement_qc Q hα f
  let a : Lp ℝ 2 m := f - (wβ : Lp ℝ 2 m)
  let b : Lp ℝ 2 m := f - (wα : Lp ℝ 2 m)
  have hQβ : Q.form wβ wβ = approxFormEnergy_qc Q hβ f - β * ‖a‖ ^ 2 := by
    have h := approxFormEnergy_qc_eq Q hβ f
    change approxFormEnergy_qc Q hβ f = Q.form wβ wβ + β * ‖a‖ ^ 2 at h; linarith
  have hQα : Q.form wα wα = approxFormEnergy_qc Q hα f - α * ‖b‖ ^ 2 := by
    have h := approxFormEnergy_qc_eq Q hα f
    change approxFormEnergy_qc Q hα f = Q.form wα wα + α * ‖b‖ ^ 2 at h; linarith
  have hQαβ : Q.form wβ wα = approxFormEnergy_qc Q hα f - α * inner ℝ b a := by
    rw [Q.symm wβ wα]
    have h := form_approxResElement_qc Q hα f wβ
    change Q.form wα wβ = α * inner ℝ b (wβ : Lp ℝ 2 m) at h
    have hwβ : (wβ : Lp ℝ 2 m) = f - a := by dsimp only [a]; abel
    rw [h, hwβ, inner_sub_right]
    change α * (inner ℝ b f - inner ℝ b a) = α * inner ℝ b f - α * inner ℝ b a; ring
  have hform_sub : Q.form (wβ - wα) (wβ - wα) =
      Q.form wβ wβ + Q.form wα wα - 2 * Q.form wβ wα := by
    simp only [map_sub, LinearMap.sub_apply, Q.symm wα wβ]; ring
  have hdiff_eq : (wβ : Lp ℝ 2 m) - (wα : Lp ℝ 2 m) = b - a := by dsimp only [a, b]; abel
  have hnorm_ba := norm_sub_sq_real b a
  have hα_le_β : α * ‖a‖ ^ 2 ≤ β * ‖a‖ ^ 2 := mul_le_mul_of_nonneg_right hαβ (sq_nonneg _)
  change Q.form (wβ - wα) (wβ - wα) + α * ‖(wβ : Lp ℝ 2 m) - (wα : Lp ℝ 2 m)‖ ^ 2 ≤ _
  rw [hdiff_eq, hform_sub, hQβ, hQα, hQαβ, hnorm_ba]
  linarith

private lemma tendsto_approxResElement_FormHilbert (Q : DirichletForm m) (u : Q.domain) :
    Tendsto (fun n : ℕ ↦ (⟨approxResElement_qc Q (Nat.cast_add_one_pos n) u.1⟩ :
      Q.FormHilbert)) atTop (𝓝 ⟨u⟩) := by
  let w : ℕ → Q.FormHilbert :=
    fun n ↦ ⟨approxResElement_qc Q (Nat.cast_add_one_pos n) u.1⟩
  have hmono : Monotone (fun n : ℕ ↦ approxFormEnergy_qc Q (Nat.cast_add_one_pos n) u.1) := by
    intro a b hab
    have h := form_approxResElement_qc_sub_le Q (Nat.cast_add_one_pos a) (Nat.cast_add_one_pos b)
      (by exact_mod_cast Nat.add_le_add_right hab 1) u.1
    have h1 := Q.nonneg (approxResElement_qc Q (Nat.cast_add_one_pos b) u.1 -
      approxResElement_qc Q (Nat.cast_add_one_pos a) u.1)
    have h2 := mul_nonneg (Nat.cast_add_one_pos a).le
      (sq_nonneg ‖(approxResElement_qc Q (Nat.cast_add_one_pos b) u.1 : Lp ℝ 2 m) -
        (approxResElement_qc Q (Nat.cast_add_one_pos a) u.1 : Lp ℝ 2 m)‖)
    linarith
  have hbd : ∀ n : ℕ, approxFormEnergy_qc Q (Nat.cast_add_one_pos n) u.1 ≤ Q.form u u :=
    fun n ↦ approxFormEnergy_qc_le_form Q (Nat.cast_add_one_pos n) u
  have htend_E : Tendsto (fun n : ℕ ↦ approxFormEnergy_qc Q (Nat.cast_add_one_pos n) u.1) atTop
      (𝓝 (⨆ n, approxFormEnergy_qc Q (Nat.cast_add_one_pos n) u.1)) :=
    tendsto_atTop_ciSup hmono ⟨Q.form u u, Set.forall_mem_range.mpr hbd⟩
  have hcauchy_w : CauchySeq w := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp htend_E).1
        ((⨆ n, approxFormEnergy_qc Q (Nat.cast_add_one_pos n) u.1) - ε ^ 2 / 2)
        (by linarith [sq_pos_of_pos hε]))
    refine ⟨N, fun a ha b hb ↦ ?_⟩
    wlog hab : a ≤ b generalizing a b
    · rw [dist_comm]; exact this b hb a ha (le_of_not_ge hab)
    have hsub := form_approxResElement_qc_sub_le Q (Nat.cast_add_one_pos a)
      (Nat.cast_add_one_pos b) (by exact_mod_cast Nat.add_le_add_right hab 1) u.1
    have ha1 : (1 : ℝ) ≤ (a : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) a]
    have hnorm_sq : ‖w b - w a‖ ^ 2 ≤
        approxFormEnergy_qc Q (Nat.cast_add_one_pos b) u.1 -
          approxFormEnergy_qc Q (Nat.cast_add_one_pos a) u.1 := by
      have hsub_val : (w b - w a).val =
          approxResElement_qc Q (Nat.cast_add_one_pos b) u.1 -
            approxResElement_qc Q (Nat.cast_add_one_pos a) u.1 := rfl
      rw [ClosedMarkovForm.FormHilbert.norm_sq_eq_formNormSq, ClosedMarkovForm.formNormSq_def,
        hsub_val]
      change Q.form (approxResElement_qc Q (Nat.cast_add_one_pos b) u.1 -
            approxResElement_qc Q (Nat.cast_add_one_pos a) u.1) _ +
          ‖(approxResElement_qc Q (Nat.cast_add_one_pos b) u.1 : Lp ℝ 2 m) -
            (approxResElement_qc Q (Nat.cast_add_one_pos a) u.1 : Lp ℝ 2 m)‖ ^ 2 ≤ _
      nlinarith [sq_nonneg ‖(approxResElement_qc Q (Nat.cast_add_one_pos b) u.1 : Lp ℝ 2 m) -
        (approxResElement_qc Q (Nat.cast_add_one_pos a) u.1 : Lp ℝ 2 m)‖]
    have hNa := hmono ha
    have hb_sup := le_ciSup ⟨Q.form u u, Set.forall_mem_range.mpr hbd⟩ b
    have hN_gt := hN N le_rfl
    rw [dist_eq_norm, norm_sub_rev]
    nlinarith [norm_nonneg (w b - w a)]
  obtain ⟨w_lim, hw_lim⟩ := cauchySeq_tendsto_of_complete hcauchy_w
  have hLp1 : Tendsto (fun n : ℕ ↦ (w n).val.1) atTop (𝓝 w_lim.val.1) :=
    (ClosedMarkovForm.FormHilbert.toLp Q.toClosedMarkovForm).continuous.continuousAt.tendsto.comp
      hw_lim
  have hLp2 : Tendsto (fun n : ℕ ↦ (w n).val.1) atTop (𝓝 u.1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (Q.form u u / ε ^ 2)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
    have h1 := approxFormEnergy_qc_eq Q hpos u.1
    have h2 := approxFormEnergy_qc_le_form Q hpos u
    have h3 := Q.nonneg (approxResElement_qc Q hpos u.1)
    have hwn : ((n : ℝ) + 1) • Q.resolvent hpos u.1 = (w n).val.1 := rfl
    rw [hwn] at h1
    have hN' : Q.form u u < (N : ℝ) * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hN
    have hn' : (N : ℝ) < (n : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hn
    have hmul_div : Q.form u u < ε ^ 2 * ((n : ℝ) + 1) := by nlinarith [sq_pos_of_pos hε]
    rw [dist_eq_norm, norm_sub_rev]
    by_contra hge
    rw [not_lt] at hge
    have hsq_le : ε ^ 2 ≤ ‖u.1 - (w n).val.1‖ ^ 2 := pow_le_pow_left₀ hε.le hge 2
    have hmul_le : ε ^ 2 * ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) * ‖u.1 - (w n).val.1‖ ^ 2 := by nlinarith
    linarith
  have hw_eq : w_lim = ⟨u⟩ :=
    ClosedMarkovForm.FormHilbert.ext (Subtype.ext (tendsto_nhds_unique hLp1 hLp2))
  rwa [← hw_eq]

private lemma tendsto_sup_FormHilbert_of_le (Q : DirichletForm m) {v : ℕ → Q.domain}
    {u g : Q.domain} (hv_lim : Tendsto (fun n ↦ (⟨v n⟩ : Q.FormHilbert)) atTop (𝓝 ⟨u⟩))
    (hgu : (g : Lp ℝ 2 m) ≤ (u : Lp ℝ 2 m)) :
    Tendsto (fun n ↦ (⟨⟨(v n : Lp ℝ 2 m) ⊔ (g : Lp ℝ 2 m), Q.sup_mem_domain (v n) g⟩⟩ :
      Q.FormHilbert)) atTop (𝓝 ⟨u⟩) := by
  let posPart : Q.domain → Q.domain := fun w ↦
    ⟨(w : Lp ℝ 2 m) ⊔ 0, by
      have h0 : (0 : Lp ℝ 2 m) = ((0 : Q.domain) : Lp ℝ 2 m) := rfl
      rw [h0]; exact Q.sup_mem_domain w 0⟩
  have hpos_norm : ∀ w : Q.domain, Q.formNormSq (posPart w) ≤ Q.formNormSq w := by
    intro w
    have hsub := Q.formNormSq_sup_add_inf_le w 0
    have h0 : Q.formNormSq (0 : Q.domain) = 0 := by simp [ClosedMarkovForm.formNormSq_def]
    have hnn : 0 ≤ Q.formNormSq (⟨(w : Lp ℝ 2 m) ⊓ ((0 : Q.domain) : Lp ℝ 2 m),
      Q.inf_mem_domain w 0⟩ : Q.domain) := Q.formNormSq_nonneg _
    change Q.formNormSq ⟨(w : Lp ℝ 2 m) ⊔ ((0 : Q.domain) : Lp ℝ 2 m), _⟩ ≤ _; linarith
  let d : ℕ → Q.domain := fun n ↦ v n - g
  let d₀ : Q.domain := u - g
  have hd_lim : Tendsto (fun n ↦ (⟨d n⟩ : Q.FormHilbert)) atTop (𝓝 ⟨d₀⟩) :=
    hv_lim.sub tendsto_const_nhds
  let z : ℕ → Q.FormHilbert := fun n ↦ ⟨posPart (d n)⟩
  have hz_Lp : Tendsto (fun n ↦ (z n).val.1) atTop (𝓝 d₀.1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
      ((ClosedMarkovForm.FormHilbert.toLp Q.toClosedMarkovForm).continuous.continuousAt.tendsto.comp
        hd_lim) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hpt : ‖(z n).val.1 - d₀.1‖ ≤ ‖(d n).1 - d₀.1‖ := by
      have hsq : ‖(z n).val.1 - d₀.1‖ ^ 2 ≤ ‖(d n).1 - d₀.1‖ ^ 2 := by
        rw [lp_norm_sq_eq_integral, lp_norm_sq_eq_integral]
        refine integral_mono_ae (Lp.memLp _).integrable_sq (Lp.memLp _).integrable_sq ?_
        filter_upwards [Lp.coeFn_sub (z n).val.1 d₀.1, Lp.coeFn_sub (d n).1 d₀.1,
          Lp.coeFn_sup (d n).1 0, Lp.coeFn_zero ℝ 2 m,
          (Lp.coeFn_nonneg (f := d₀.1)).mpr (sub_nonneg.mpr hgu)] with x hs1 hs2 hsup hz0 hd0
        rw [Pi.zero_apply] at hd0
        rw [hs1, Pi.sub_apply, hs2, Pi.sub_apply]
        have hzn : (z n).val.1 x = max ((d n).1 x) 0 := by
          change ((d n).1 ⊔ 0) x = max ((d n).1 x) 0
          rw [hsup, Pi.sup_apply, hz0, Pi.zero_apply]
        rw [hzn]
        rcases le_total ((d n).1 x) 0 with h | h
        · rw [max_eq_right h, zero_sub]; nlinarith
        · rw [max_eq_left h]
      nlinarith [norm_nonneg ((z n).val.1 - d₀.1), norm_nonneg ((d n).1 - d₀.1)]
    rw [dist_eq_norm]
    exact hpt.trans_lt (by simpa [dist_eq_norm] using hN n hn)
  obtain ⟨B, hB_pos, hB_raw⟩ := hd_lim.cauchySeq.isBounded_range.exists_pos_norm_le
  have hB : ∀ n : ℕ, ‖z n‖ ≤ B := fun n ↦ by
    have hsq : ‖z n‖ ^ 2 ≤ ‖(⟨d n⟩ : Q.FormHilbert)‖ ^ 2 := by
      rw [ClosedMarkovForm.FormHilbert.norm_sq_eq_formNormSq,
        ClosedMarkovForm.FormHilbert.norm_sq_eq_formNormSq]; exact hpos_norm (d n)
    have h1 : ‖z n‖ ≤ ‖(⟨d n⟩ : Q.FormHilbert)‖ := by
      nlinarith [norm_nonneg (z n), norm_nonneg (⟨d n⟩ : Q.FormHilbert)]
    exact h1.trans (hB_raw _ (mem_range_self n))
  have hz_inner_tend : Tendsto (fun n ↦ inner ℝ (z n) (⟨d₀⟩ : Q.FormHilbert))
      atTop (𝓝 (‖(⟨d₀⟩ : Q.FormHilbert)‖ ^ 2)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let w_app : ℕ → Q.FormHilbert :=
      fun k ↦ ⟨approxResElement_qc Q (Nat.cast_add_one_pos k) d₀.1⟩
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp (tendsto_approxResElement_FormHilbert Q d₀)
      (ε / (3 * (B + ‖(⟨d₀⟩ : Q.FormHilbert)‖ + 1))) (by positivity)
    let β : ℝ := (K₀ : ℝ) + 1
    let r : Lp ℝ 2 m := β • d₀.1 + (1 - β) • (w_app K₀).val.1
    have hinner_res : ∀ y : Q.FormHilbert, inner ℝ y (w_app K₀) = inner ℝ y.val.1 r := fun y ↦ by
      rw [ClosedMarkovForm.FormHilbert.inner_def, Q.symm y.val (w_app K₀).val,
        form_approxResElement_qc Q (Nat.cast_add_one_pos K₀) d₀.1 y.val]
      change β * inner ℝ (d₀.1 - (w_app K₀).val.1) y.val.1 + inner ℝ y.val.1 (w_app K₀).val.1 =
        inner ℝ y.val.1 (β • d₀.1 + (1 - β) • (w_app K₀).val.1)
      rw [real_inner_comm y.val.1, inner_sub_right, inner_add_right, inner_smul_right,
        inner_smul_right]; ring
    have hLp_inner : Tendsto (fun n ↦ inner ℝ (z n).val.1 r) atTop (𝓝 (inner ℝ d₀.1 r)) := by
      have hc : Tendsto (fun n ↦ inner ℝ r (z n).val.1) atTop (𝓝 (inner ℝ r d₀.1)) :=
        (innerSL ℝ r).continuous.continuousAt.tendsto.comp hz_Lp
      simpa only [real_inner_comm r] using hc
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hLp_inner (ε / 3) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hd_w : ‖w_app K₀ - ⟨d₀⟩‖ < ε / (3 * (B + ‖(⟨d₀⟩ : Q.FormHilbert)‖ + 1)) := by
      simpa [dist_eq_norm] using hK₀ K₀ le_rfl
    have h1 : |inner ℝ (z n) (⟨d₀⟩ : Q.FormHilbert) - inner ℝ (z n) (w_app K₀)| < ε / 3 := by
      rw [← inner_sub_right, real_inner_comm]
      calc |inner ℝ (⟨d₀⟩ - w_app K₀) (z n)|
          ≤ ‖(⟨d₀⟩ : Q.FormHilbert) - w_app K₀‖ * ‖z n‖ := abs_real_inner_le_norm _ _
        _ = ‖w_app K₀ - ⟨d₀⟩‖ * ‖z n‖ := by rw [norm_sub_rev]
        _ ≤ ‖w_app K₀ - ⟨d₀⟩‖ * B := mul_le_mul_of_nonneg_left (hB n) (norm_nonneg _)
        _ < (ε / (3 * (B + ‖(⟨d₀⟩ : Q.FormHilbert)‖ + 1))) * B :=
            mul_lt_mul_of_pos_right hd_w hB_pos
        _ ≤ ε / 3 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [norm_nonneg (⟨d₀⟩ : Q.FormHilbert)]
    have h2 : |inner ℝ (z n) (w_app K₀) - inner ℝ (⟨d₀⟩ : Q.FormHilbert) (w_app K₀)| < ε / 3 := by
      rw [hinner_res (z n), hinner_res ⟨d₀⟩]; simpa [Real.dist_eq] using hN n hn
    have h3 : |inner ℝ (⟨d₀⟩ : Q.FormHilbert) (w_app K₀) -
        inner ℝ (⟨d₀⟩ : Q.FormHilbert) (⟨d₀⟩ : Q.FormHilbert)| < ε / 3 := by
      rw [← inner_sub_right]
      calc |inner ℝ (⟨d₀⟩ : Q.FormHilbert) (w_app K₀ - ⟨d₀⟩)|
          ≤ ‖(⟨d₀⟩ : Q.FormHilbert)‖ * ‖w_app K₀ - ⟨d₀⟩‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖(⟨d₀⟩ : Q.FormHilbert)‖ + 1) * ‖w_app K₀ - ⟨d₀⟩‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (‖(⟨d₀⟩ : Q.FormHilbert)‖ + 1) * (ε / (3 * (B + ‖(⟨d₀⟩ : Q.FormHilbert)‖ + 1))) :=
            mul_lt_mul_of_pos_left hd_w (by positivity)
        _ ≤ ε / 3 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [norm_nonneg (⟨d₀⟩ : Q.FormHilbert), hε, hB_pos]
    rw [Real.dist_eq, ← real_inner_self_eq_norm_sq]
    have htri := abs_add_three
      (inner ℝ (z n) (⟨d₀⟩ : Q.FormHilbert) - inner ℝ (z n) (w_app K₀))
      (inner ℝ (z n) (w_app K₀) - inner ℝ (⟨d₀⟩ : Q.FormHilbert) (w_app K₀))
      (inner ℝ (⟨d₀⟩ : Q.FormHilbert) (w_app K₀) -
        inner ℝ (⟨d₀⟩ : Q.FormHilbert) (⟨d₀⟩ : Q.FormHilbert))
    have hid : inner ℝ (z n) (⟨d₀⟩ : Q.FormHilbert) -
        inner ℝ (⟨d₀⟩ : Q.FormHilbert) (⟨d₀⟩ : Q.FormHilbert) =
        (inner ℝ (z n) (⟨d₀⟩ : Q.FormHilbert) - inner ℝ (z n) (w_app K₀)) +
        (inner ℝ (z n) (w_app K₀) - inner ℝ (⟨d₀⟩ : Q.FormHilbert) (w_app K₀)) +
        (inner ℝ (⟨d₀⟩ : Q.FormHilbert) (w_app K₀) -
          inner ℝ (⟨d₀⟩ : Q.FormHilbert) (⟨d₀⟩ : Q.FormHilbert)) := by ring
    rw [hid]; linarith
  have hz_strong : Tendsto z atTop (𝓝 ⟨d₀⟩) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp
      ((continuous_norm.pow 2).continuousAt.tendsto.comp hd_lim) (ε ^ 2 / 3) (by positivity)
    obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hz_inner_tend (ε ^ 2 / 3) (by positivity)
    refine ⟨max N1 N2, fun n hn ↦ ?_⟩
    have h1 := hN1 n ((le_max_left _ _).trans hn)
    have h2 := hN2 n ((le_max_right _ _).trans hn)
    rw [Real.dist_eq] at h1 h2
    have hzn_le : ‖z n‖ ^ 2 ≤ ‖(⟨d n⟩ : Q.FormHilbert)‖ ^ 2 := by
      rw [ClosedMarkovForm.FormHilbert.norm_sq_eq_formNormSq,
        ClosedMarkovForm.FormHilbert.norm_sq_eq_formNormSq]; exact hpos_norm (d n)
    have hexp := norm_sub_sq_real (z n) (⟨d₀⟩ : Q.FormHilbert)
    have hlt1 : ‖(⟨d n⟩ : Q.FormHilbert)‖ ^ 2 - ‖(⟨d₀⟩ : Q.FormHilbert)‖ ^ 2 < ε ^ 2 / 3 :=
      (le_abs_self _).trans_lt h1
    have hlt2 : ‖(⟨d₀⟩ : Q.FormHilbert)‖ ^ 2 -
        inner ℝ (z n) (⟨d₀⟩ : Q.FormHilbert) < ε ^ 2 / 3 := by
      linarith [(neg_le_abs (inner ℝ (z n) (⟨d₀⟩ : Q.FormHilbert) -
        ‖(⟨d₀⟩ : Q.FormHilbert)‖ ^ 2)).trans_lt h2]
    rw [dist_eq_norm]; nlinarith [norm_nonneg (z n - (⟨d₀⟩ : Q.FormHilbert))]
  have hsup_eq : (fun n : ℕ ↦
      (⟨⟨(v n : Lp ℝ 2 m) ⊔ (g : Lp ℝ 2 m), Q.sup_mem_domain (v n) g⟩⟩ : Q.FormHilbert)) =
      fun n : ℕ ↦ (⟨g⟩ : Q.FormHilbert) + z n := by
    ext n
    change (((v n).1 ⊔ g.1 : Lp ℝ 2 m) : X → ℝ) =ᵐ[m]
      (((g.1 + (((v n).1 - g.1) ⊔ 0) : Lp ℝ 2 m) : X → ℝ))
    filter_upwards [Lp.coeFn_sup (v n).1 g.1,
      Lp.coeFn_add g.1 (((v n).1 - g.1) ⊔ 0),
      Lp.coeFn_sup ((v n).1 - g.1) 0, Lp.coeFn_sub (v n).1 g.1, Lp.coeFn_zero ℝ 2 m]
      with x hsp hadd hsp0 hsub hz0
    rw [hsp, Pi.sup_apply, hadd, Pi.add_apply, hsp0, Pi.sup_apply, hsub, Pi.sub_apply,
      hz0, Pi.zero_apply]
    rcases le_total ((v n).1 x) (g.1 x) with h | h
    · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h), add_zero]
    · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h), add_sub_cancel]
  have hu_eq : (⟨u⟩ : Q.FormHilbert) = (⟨g⟩ : Q.FormHilbert) + (⟨d₀⟩ : Q.FormHilbert) := by
    apply ClosedMarkovForm.FormHilbert.ext; apply Subtype.ext; change u.1 = g.1 + (u.1 - g.1); abel
  rw [hsup_eq, hu_eq]
  exact tendsto_const_nhds.add hz_strong

private lemma formNormSq_smul_domain (Q : DirichletForm m) (c : ℝ) (u : Q.domain) :
    Q.formNormSq (c • u) = c ^ 2 * Q.formNormSq u := by
  simp only [ClosedMarkovForm.formNormSq_def, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Submodule.coe_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma tendsto_formNormSq_FormHilbert (Q : DirichletForm m)
    {v : ℕ → Q.FormHilbert} {p : Q.FormHilbert} (hv : Tendsto v atTop (𝓝 p)) :
    Tendsto (fun n ↦ Q.formNormSq (v n).val) atTop (𝓝 (Q.formNormSq p.val)) := by
  have heq : (fun n ↦ Q.formNormSq (v n).val) = (fun n ↦ ‖v n‖ ^ 2) := by
    ext n; rw [ClosedMarkovForm.FormHilbert.norm_sq_eq_formNormSq]
  rw [heq, ← ClosedMarkovForm.FormHilbert.norm_sq_eq_formNormSq]
  exact (continuous_norm.pow 2).continuousAt.tendsto.comp hv

section RegularCompact

variable [TopologicalSpace X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [T2Space X] [BorelSpace X]
  [m.IsOpenPosMeasure] [m.Regular]

/-- **Compact Capacity (`[FOT11, Lem 2.2.7]`)**: for a regular Dirichlet form `Q` and a compact set
`K`, `cap Q K` equals the infimum of `ENNReal.ofReal (Q.formNormSq ⟨toLpOfCc m f, hf⟩)` over
`f : C_c(X, ℝ)` with `toLpOfCc m f ∈ Q.domain` and `f ≥ 1` on `K`. -/
theorem cap_isCompact_eq_iInf_cc (Q : DirichletForm m) (hreg : IsRegularDirichletForm Q)
    {K : Set X} (hK : IsCompact K) :
    cap Q K =
      ⨅ (f : C_c(X, ℝ)) (_ : toLpOfCc m f ∈ Q.domain) (_ : ∀ x ∈ K, 1 ≤ f x),
        ENNReal.ofReal (Q.formNormSq ⟨toLpOfCc m f, ‹toLpOfCc m f ∈ Q.domain›⟩) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun f ↦ le_iInf fun hf ↦ le_iInf fun hfK ↦ ?_
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let δ : ℝ := min (1 / 2) ((ε : ℝ) / (16 * (Q.formNormSq ⟨toLpOfCc m f, hf⟩ + 1)))
    have hδ_pos : 0 < δ := by
      have := Q.formNormSq_nonneg ⟨toLpOfCc m f, hf⟩; positivity
    have h1δ_pos : 0 < 1 - δ := sub_pos.mpr ((min_le_left _ _).trans_lt (by norm_num))
    let O : Set X := {x : X | 1 - δ < f x}
    have hO : IsOpen O := isOpen_lt continuous_const f.continuous
    have hKO : K ⊆ O := fun x hx ↦ (sub_lt_self 1 hδ_pos).trans_le (hfK x hx)
    let v : Q.domain := (1 - δ)⁻¹ • ⟨toLpOfCc m f, hf⟩
    have hv_ae : ∀ᵐ x ∂m.restrict O, 1 ≤ (v : Lp ℝ 2 m) x := by
      rw [ae_restrict_iff' hO.measurableSet]
      filter_upwards [toLpOfCc_coeFn m f, Lp.coeFn_smul (1 - δ)⁻¹ (toLpOfCc m f)]
        with x hfc hsm hxO
      change ((1 - δ)⁻¹ • toLpOfCc m f) x ≥ 1
      rw [hsm, Pi.smul_apply, smul_eq_mul, hfc]
      have h1 : (1 - δ)⁻¹ * (1 - δ) ≤ (1 - δ)⁻¹ * f x :=
        mul_le_mul_of_nonneg_left (le_of_lt hxO) (inv_nonneg.mpr h1δ_pos.le)
      rwa [inv_mul_cancel₀ h1δ_pos.ne'] at h1
    have hscale_le : (1 - δ)⁻¹ ^ 2 * Q.formNormSq ⟨toLpOfCc m f, hf⟩ ≤
        Q.formNormSq ⟨toLpOfCc m f, hf⟩ + (ε : ℝ) := by
      have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
      have hinv_le : (1 - δ)⁻¹ ^ 2 ≤ 1 + 8 * δ := by
        rw [inv_pow, ← one_div, div_le_iff₀ (sq_pos_of_pos h1δ_pos)]
        nlinarith [sq_nonneg δ, mul_nonneg hδ_pos.le (sq_nonneg δ)]
      have hq_nn := Q.formNormSq_nonneg ⟨toLpOfCc m f, hf⟩
      have hδ_bd : δ ≤ (ε : ℝ) / (16 * (Q.formNormSq ⟨toLpOfCc m f, hf⟩ + 1)) := min_le_right _ _
      have hεR : (0 : ℝ) < (ε : ℝ) := hε
      have h8δ : 8 * δ * Q.formNormSq ⟨toLpOfCc m f, hf⟩ ≤ (ε : ℝ) := by
        have h1 : 8 * δ * Q.formNormSq ⟨toLpOfCc m f, hf⟩ ≤
            8 * ((ε : ℝ) / (16 * (Q.formNormSq ⟨toLpOfCc m f, hf⟩ + 1))) *
              (Q.formNormSq ⟨toLpOfCc m f, hf⟩ + 1) := by gcongr; linarith
        have h2 : 8 * ((ε : ℝ) / (16 * (Q.formNormSq ⟨toLpOfCc m f, hf⟩ + 1))) *
              (Q.formNormSq ⟨toLpOfCc m f, hf⟩ + 1) = (ε : ℝ) / 2 := by field_simp; ring
        linarith
      nlinarith
    calc cap Q K
        ≤ cap Q O := cap_mono Q hKO
      _ = openCap Q O := cap_eq_openCap Q hO
      _ ≤ ENNReal.ofReal (Q.formNormSq v) := openCap_le_of_ae hv_ae
      _ = ENNReal.ofReal ((1 - δ)⁻¹ ^ 2 * Q.formNormSq ⟨toLpOfCc m f, hf⟩) := by
          rw [formNormSq_smul_domain]
      _ ≤ ENNReal.ofReal (Q.formNormSq ⟨toLpOfCc m f, hf⟩ + (ε : ℝ)) :=
          ENNReal.ofReal_le_ofReal hscale_le
      _ = ENNReal.ofReal (Q.formNormSq ⟨toLpOfCc m f, hf⟩) + ENNReal.ofReal (ε : ℝ) :=
          ENNReal.ofReal_add (Q.formNormSq_nonneg _) (by positivity)
      _ ≤ ENNReal.ofReal (Q.formNormSq ⟨toLpOfCc m f, hf⟩) + (ε : ℝ≥0∞) :=
          add_le_add_right ENNReal.ofReal_coe_nnreal.le _
  · by_cases htop : cap Q K = ⊤
    · rw [htop]; exact le_top
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hcap_lt : cap Q K < cap Q K + ENNReal.ofReal ((ε : ℝ) / 2) :=
      ENNReal.lt_add_right htop (by positivity)
    rw [cap_def] at hcap_lt
    obtain ⟨O, h1⟩ := iInf_lt_iff.mp hcap_lt
    obtain ⟨hO, h2⟩ := iInf_lt_iff.mp h1
    obtain ⟨hKO, h3⟩ := iInf_lt_iff.mp h2
    rw [openCap_def] at h3
    obtain ⟨u, h4⟩ := iInf_lt_iff.mp h3
    obtain ⟨huO, hu_bd⟩ := iInf_lt_iff.mp h4
    obtain ⟨u₀, hu₀_nonneg, _, hu₀O, hu₀_form⟩ := exists_unitCutoff_admissible_qc Q O huO
    have hu₀_real : Q.formNormSq u₀ < (cap Q K).toReal + (ε : ℝ) / 2 := by
      have hlt : ENNReal.ofReal (Q.formNormSq u₀) <
          ENNReal.ofReal ((cap Q K).toReal + (ε : ℝ) / 2) := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal htop]
        exact (ENNReal.ofReal_le_ofReal hu₀_form).trans_lt hu_bd
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt
    let η : ℝ := min (1 / 16) ((ε : ℝ) / (64 * (Q.formNormSq u₀ + 1)))
    have hη_pos : 0 < η := by have := Q.formNormSq_nonneg u₀; positivity
    have hη_le_sixteen : η ≤ 1 / 16 := min_le_left _ _
    obtain ⟨φ₀, hφ₀K, hφ₀_comp, hφ₀O, hφ₀_Icc⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK hO hKO
    let φ : C_c(X, ℝ) := ⟨φ₀, hφ₀_comp⟩
    obtain ⟨g, hgD, hg_sup⟩ := (isRegularDirichletForm_iff_forall_lt.mp hreg).1 φ hη_pos
    obtain ⟨ψ₀, hψ₀K, hψ₀_comp, -, hψ₀_Icc⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen g.hasCompactSupport isOpen_univ
        (subset_univ _)
    let ψ : C_c(X, ℝ) := ⟨ψ₀, hψ₀_comp⟩
    obtain ⟨θ, hθD, hθ_sup⟩ := (isRegularDirichletForm_iff_forall_lt.mp hreg).1 ψ hη_pos
    let θ_pos : C_c(X, ℝ) := θ ⊔ 0
    let h₀ : C_c(X, ℝ) := g - (2 * η : ℝ) • θ_pos
    let h : C_c(X, ℝ) := h₀ ⊔ 0
    have hh_D : h ∈ Q.ccSubmodule := (Q.isSublattice_ccSubmodule).posPart_mem
      (Q.ccSubmodule.sub_mem hgD (Q.ccSubmodule.smul_mem _
        ((Q.isSublattice_ccSubmodule).posPart_mem hθD)))
    have hθ_nonneg : ∀ x : X, 0 ≤ θ_pos x := fun x ↦ le_max_right _ _
    have hθ_lt : ∀ x : X, |θ x - ψ₀ x| < η := fun x ↦
      (CompactlySupportedContinuousMap.abs_apply_le_supNorm (θ - ψ) x).trans_lt hθ_sup
    have hg_lt : ∀ x : X, |g x - φ₀ x| < η := fun x ↦
      (CompactlySupportedContinuousMap.abs_apply_le_supNorm (g - φ) x).trans_lt hg_sup
    have hθ_on_Kg : ∀ x ∈ tsupport (g : X → ℝ), 1 - η ≤ θ_pos x := fun x hx ↦ by
      have hlt := hθ_lt x; rw [hψ₀K hx, Pi.one_apply] at hlt
      exact le_trans (by linarith [(abs_lt.mp hlt).1]) (le_max_left (θ x) 0)
    have hθ_le : ∀ x : X, θ_pos x ≤ 1 + η := fun x ↦
      max_le (by linarith [(abs_lt.mp (hθ_lt x)).2, (hψ₀_Icc x).2]) (by simp; linarith)
    have hh_zero_off_O : ∀ x : X, x ∉ O → h x = 0 := fun x hxO ↦ by
      have hφx : φ₀ x = 0 :=
        Function.notMem_support.mp fun hsup ↦ hxO (hφ₀O (subset_tsupport _ hsup))
      have hlt := hg_lt x; rw [hφx, sub_zero] at hlt
      have hgx_lt : g x < η := (abs_lt.mp hlt).2
      refine max_eq_right ?_
      change g x - (2 * η) * θ_pos x ≤ 0
      by_cases hxKg : x ∈ tsupport (g : X → ℝ)
      · have hθ1 := hθ_on_Kg x hxKg
        have hmul : η < 2 * η * θ_pos x := by nlinarith [show 1 - η ≥ 15 / 16 by linarith]
        linarith
      · rw [image_eq_zero_of_notMem_tsupport hxKg, zero_sub]
        exact neg_nonpos.mpr (mul_nonneg (by positivity) (hθ_nonneg x))
    have hh_le_top : ∀ x : X, h x ≤ 1 + η := fun x ↦ by
      have hgx_ub : g x ≤ 1 + η := by linarith [(abs_lt.mp (hg_lt x)).2, (hφ₀_Icc x).2]
      have hh₀_ub : h₀ x ≤ 1 + η := by
        change g x - (2 * η) * θ_pos x ≤ 1 + η; nlinarith [hθ_nonneg x]
      exact max_le hh₀_ub (by simp; linarith)
    have hh_ge_K : ∀ x ∈ K, 1 - 4 * η ≤ h x := fun x hxK ↦ by
      have hlt := hg_lt x; rw [hφ₀K hxK, Pi.one_apply] at hlt
      have hgx_lb : 1 - η ≤ g x := by linarith [(abs_lt.mp hlt).1]
      have hθ_ub := hθ_le x
      have hh₀_lb : 1 - 4 * η ≤ h₀ x := by
        change 1 - 4 * η ≤ g x - (2 * η) * θ_pos x; nlinarith [hη_le_sixteen]
      exact hh₀_lb.trans (le_max_left _ _)
    let c₀ : ℝ := (1 + η)⁻¹
    have hc₀_pos : 0 < c₀ := by positivity
    let w : C_c(X, ℝ) := c₀ • h
    let w_dom : Q.domain := ⟨toLpOfCc m w, Q.ccSubmodule.smul_mem c₀ hh_D⟩
    have hw_le_u₀ : (w_dom : Lp ℝ 2 m) ≤ (u₀ : Lp ℝ 2 m) := by
      rw [← Lp.coeFn_le]
      have h_on_O := hu₀O; rw [ae_restrict_iff' hO.measurableSet] at h_on_O
      filter_upwards [toLpOfCc_coeFn m w, h_on_O, (Lp.coeFn_nonneg (f := u₀.1)).mpr hu₀_nonneg]
        with x hwc huO hu0
      rw [Pi.zero_apply] at hu0; change toLpOfCc m w x ≤ u₀.1 x; rw [hwc]; change c₀ * h x ≤ u₀.1 x
      by_cases hxO : x ∈ O
      · calc c₀ * h x ≤ c₀ * (1 + η) := mul_le_mul_of_nonneg_left (hh_le_top x) hc₀_pos.le
          _ = 1 := inv_mul_cancel₀ (by positivity)
          _ ≤ u₀.1 x := huO hxO
      · rw [hh_zero_off_O x hxO, mul_zero]; exact hu0
    let a : ℝ := (1 - 4 * η) / (1 + η)
    have ha_pos : 0 < a := div_pos (by linarith [hη_le_sixteen]) (by positivity)
    have hw_ge_K : ∀ x ∈ K, a ≤ w x := fun x hxK ↦ by
      change c₀ * h x ≥ (1 - 4 * η) / (1 + η)
      rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left (hh_ge_K x hxK) hc₀_pos.le
    have ha_inv_sq : a⁻¹ ^ 2 ≤ 1 + 32 * η := by
      dsimp only [a]; have h14 : 0 < 1 - 4 * η := by linarith [hη_le_sixteen]
      rw [inv_div, div_pow, div_le_iff₀ (sq_pos_of_pos h14)]; nlinarith [hη_le_sixteen, sq_nonneg η]
    have ha_inv_sq_mul : a⁻¹ ^ 2 * Q.formNormSq u₀ < (cap Q K).toReal + (ε : ℝ) := by
      have hq_nn := Q.formNormSq_nonneg u₀
      have hη_bd : η ≤ (ε : ℝ) / (64 * (Q.formNormSq u₀ + 1)) := min_le_right _ _
      have h32 : 32 * η * Q.formNormSq u₀ ≤ (ε : ℝ) / 2 := by
        calc 32 * η * Q.formNormSq u₀
            ≤ 32 * ((ε : ℝ) / (64 * (Q.formNormSq u₀ + 1))) * (Q.formNormSq u₀ + 1) := by
              gcongr; linarith
          _ = (ε : ℝ) / 2 := by field_simp; ring
      nlinarith
    choose v_cc hv_D hv_norm using fun n : ℕ ↦
      (isRegularDirichletForm_iff_forall_lt.mp hreg).2 u₀
        (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
    let v_dom : ℕ → Q.domain := fun n ↦ ⟨toLpOfCc m (v_cc n), hv_D n⟩
    have hv_lim : Tendsto (fun n ↦ (⟨v_dom n⟩ : Q.FormHilbert)) atTop (𝓝 ⟨u₀⟩) := by
      rw [Metric.tendsto_atTop]; intro δ₀ hδ₀
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ₀
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm, ClosedMarkovForm.FormHilbert.norm_eq_formNorm]
      have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      exact (hv_norm n).trans (h1.trans_lt hN)
    have hscaled_tend := tendsto_const_nhds (x := a⁻¹ ^ 2).mul
      (tendsto_formNormSq_FormHilbert Q (tendsto_sup_FormHilbert_of_le Q hv_lim hw_le_u₀))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp hscaled_tend).2 ((cap Q K).toReal + (ε : ℝ)) ha_inv_sq_mul)
    let f_N : C_c(X, ℝ) := a⁻¹ • (v_cc N ⊔ w)
    have hf_N_mem : toLpOfCc m f_N ∈ Q.domain := by
      rw [toLpOfCc_smul, toLpOfCc_sup]; exact Q.domain.smul_mem _ (Q.sup_mem_domain (v_dom N) w_dom)
    have hf_N_ge : ∀ x ∈ K, 1 ≤ f_N x := fun x hxK ↦ by
      change a⁻¹ * max (v_cc N x) (w x) ≥ 1
      calc (1 : ℝ) = a⁻¹ * a := (inv_mul_cancel₀ ha_pos.ne').symm
        _ ≤ a⁻¹ * w x := mul_le_mul_of_nonneg_left (hw_ge_K x hxK) (inv_nonneg.mpr ha_pos.le)
        _ ≤ a⁻¹ * max (v_cc N x) (w x) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (inv_nonneg.mpr ha_pos.le)
    have hf_N_eq : (⟨toLpOfCc m f_N, hf_N_mem⟩ : Q.domain) =
        a⁻¹ • ⟨(v_dom N : Lp ℝ 2 m) ⊔ (w_dom : Lp ℝ 2 m), Q.sup_mem_domain (v_dom N) w_dom⟩ := by
      apply Subtype.ext
      change toLpOfCc m (a⁻¹ • (v_cc N ⊔ w)) = a⁻¹ • ((toLpOfCc m (v_cc N)) ⊔ toLpOfCc m w)
      rw [toLpOfCc_smul, toLpOfCc_sup]
    have hf_N_sq : Q.formNormSq ⟨toLpOfCc m f_N, hf_N_mem⟩ < (cap Q K).toReal + (ε : ℝ) := by
      rw [hf_N_eq, formNormSq_smul_domain]; exact hN N le_rfl
    have hinf_le : (⨅ (f : C_c(X, ℝ)) (_ : toLpOfCc m f ∈ Q.domain) (_ : ∀ x ∈ K, 1 ≤ f x),
          ENNReal.ofReal (Q.formNormSq ⟨toLpOfCc m f, ‹toLpOfCc m f ∈ Q.domain›⟩)) ≤
        ENNReal.ofReal (Q.formNormSq ⟨toLpOfCc m f_N, hf_N_mem⟩) :=
      iInf_le_of_le f_N (iInf_le_of_le hf_N_mem (iInf_le_of_le hf_N_ge le_rfl))
    calc (⨅ (f : C_c(X, ℝ)) (_ : toLpOfCc m f ∈ Q.domain) (_ : ∀ x ∈ K, 1 ≤ f x),
            ENNReal.ofReal (Q.formNormSq ⟨toLpOfCc m f, ‹toLpOfCc m f ∈ Q.domain›⟩))
        ≤ ENNReal.ofReal (Q.formNormSq ⟨toLpOfCc m f_N, hf_N_mem⟩) := hinf_le
      _ ≤ ENNReal.ofReal ((cap Q K).toReal + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hf_N_sq.le
      _ = cap Q K + ENNReal.ofReal (ε : ℝ) := by
          rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal htop]
      _ ≤ cap Q K + (ε : ℝ≥0∞) := add_le_add_right ENNReal.ofReal_coe_nnreal.le _

end RegularCompact

end CompactCapacity

end ChoquetAndCompact

/-! ### Section 2: Equilibrium Potentials, Quasi-Continuity, and `Bool` Witness -/

section EquilibriumPotentialAndQuasiContinuity

section BasicQuasiTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {m : Measure X}

/-- A set `A : Set X` is `Q`-polar if `cap Q A = 0`. -/
@[expose] def IsPolar (Q : DirichletForm m) (A : Set X) : Prop := cap Q A = 0

lemma isPolar_def (Q : DirichletForm m) (A : Set X) : IsPolar Q A = (cap Q A = 0) := rfl

@[simp, grind =]
lemma isPolar_iff (Q : DirichletForm m) {A : Set X} : IsPolar Q A ↔ cap Q A = 0 := Iff.rfl

lemma IsPolar.empty (Q : DirichletForm m) : IsPolar Q ∅ := cap_empty Q

lemma IsPolar.subset {Q : DirichletForm m} {A B : Set X} (hB : IsPolar Q B) (hAB : A ⊆ B) :
    IsPolar Q A := le_antisymm ((cap_mono Q hAB).trans hB.le) bot_le

lemma IsPolar.iUnion {Q : DirichletForm m} {A : ℕ → Set X} (hA : ∀ n, IsPolar Q (A n)) :
    IsPolar Q (⋃ n, A n) :=
  le_antisymm ((cap_iUnion_le Q A).trans (by simp [show ∀ n, cap Q (A n) = 0 from hA])) bot_le

lemma IsPolar.measure_eq_zero [BorelSpace X] {Q : DirichletForm m} {A : Set X}
    (hA : IsPolar Q A) : m A = 0 := measure_eq_zero_of_cap_eq_zero Q hA

/-- A predicate `P : X → Prop` holds `Q`-quasi-everywhere if `{x | ¬ P x}` is `Q`-polar. -/
@[expose] def QuasiEverywhere (Q : DirichletForm m) (P : X → Prop) : Prop :=
  IsPolar Q {x | ¬ P x}

lemma quasiEverywhere_def (Q : DirichletForm m) (P : X → Prop) :
    QuasiEverywhere Q P = IsPolar Q {x | ¬ P x} := rfl

@[simp, grind =]
lemma quasiEverywhere_iff (Q : DirichletForm m) {P : X → Prop} :
    QuasiEverywhere Q P ↔ IsPolar Q {x | ¬ P x} := Iff.rfl

lemma QuasiEverywhere.ae [BorelSpace X] {Q : DirichletForm m} {P : X → Prop}
    (hP : QuasiEverywhere Q P) : ∀ᵐ x ∂m, P x := hP.measure_eq_zero

/-- A Borel-measurable function `f : X → ℝ` is `Q`-quasi-continuous if for every `ε > 0` in
`ℝ≥0∞`, there is an open set `O` with `cap Q O < ε` such that `f` is continuous on `Oᶜ`. -/
@[expose] def IsQuasiContinuous (Q : DirichletForm m) (f : X → ℝ) : Prop :=
  Measurable f ∧
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ O : Set X, IsOpen O ∧ cap Q O < ε ∧ ContinuousOn f Oᶜ

lemma isQuasiContinuous_def (Q : DirichletForm m) (f : X → ℝ) :
    IsQuasiContinuous Q f =
      (Measurable f ∧
        ∀ ε : ℝ≥0∞, 0 < ε → ∃ O : Set X, IsOpen O ∧ cap Q O < ε ∧ ContinuousOn f Oᶜ) := rfl

@[simp, grind =]
lemma isQuasiContinuous_iff (Q : DirichletForm m) {f : X → ℝ} :
    IsQuasiContinuous Q f ↔
      Measurable f ∧
        ∀ ε : ℝ≥0∞, 0 < ε → ∃ O : Set X, IsOpen O ∧ cap Q O < ε ∧ ContinuousOn f Oᶜ := Iff.rfl

lemma IsQuasiContinuous.of_continuous [BorelSpace X] (Q : DirichletForm m) {f : X → ℝ}
    (hf : Continuous f) : IsQuasiContinuous Q f :=
  ⟨hf.measurable, fun _ hε ↦ ⟨∅, isOpen_empty, (cap_empty Q).symm ▸ hε, hf.continuousOn⟩⟩

/-- **Equilibrium Potential (`[FOT11, Thm 2.1.5]`)**: for any set `K` of finite capacity
(`cap Q K < ⊤`), there exists an equilibrium potential `e : Q.domain` satisfying `0 ≤ e ≤ 1`
`m`-a.e., `ENNReal.ofReal (Q.formNormSq e) = cap Q K`, and `e = 1` `m.restrict K`-a.e. -/
theorem exists_equilibriumPotential (Q : DirichletForm m) {K : Set X}
    (hcap : cap Q K < ⊤) :
    ∃ e : Q.domain, 0 ≤ (e : Lp ℝ 2 m) ∧ (e : Lp ℝ 2 m) ≤ᵐ[m] (1 : X → ℝ) ∧
      ENNReal.ofReal (Q.formNormSq e) = cap Q K ∧
      (∀ᵐ x ∂m.restrict K, (e : Lp ℝ 2 m) x = 1) := by
  let L₀ : Set Q.FormHilbert :=
    {u : Q.FormHilbert | ∃ O : Set X, IsOpen O ∧ K ⊆ O ∧
      ∀ᵐ x ∂m.restrict O, 1 ≤ (u.val : Lp ℝ 2 m) x}
  have hL₀_nonempty : L₀.Nonempty := by
    rw [cap_def] at hcap
    obtain ⟨O, h1⟩ := iInf_lt_iff.mp hcap
    obtain ⟨hO, h2⟩ := iInf_lt_iff.mp h1
    obtain ⟨hKO, h3⟩ := iInf_lt_iff.mp h2
    rw [openCap_def] at h3
    obtain ⟨u, h4⟩ := iInf_lt_iff.mp h3
    obtain ⟨hu, _⟩ := iInf_lt_iff.mp h4
    exact ⟨⟨u⟩, O, hO, hKO, hu⟩
  have hL₀_convex : Convex ℝ L₀ := by
    rintro u ⟨O₁, hO₁, hKO₁, hu₁⟩ v ⟨O₂, hO₂, hKO₂, hu₂⟩ a b ha hb hab
    exact ⟨O₁ ∩ O₂, hO₁.inter hO₂, subset_inter hKO₁ hKO₂,
      convex_ae_one_le_set_qc Q (O₁ ∩ O₂)
        (ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hu₁)
        (ae_mono (Measure.restrict_mono inter_subset_right le_rfl) hu₂) ha hb hab⟩
  let L : Set Q.FormHilbert := closure L₀
  obtain ⟨p, hpL, hpmin⟩ := exists_norm_eq_iInf_of_complete_convex
    hL₀_nonempty.closure isClosed_closure.isComplete hL₀_convex.closure 0
  simp only [zero_sub, norm_neg] at hpmin
  have hp_le_L : ∀ u ∈ L, ‖p‖ ≤ ‖u‖ := fun u hu ↦ by
    rw [hpmin]; exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ (⟨u, hu⟩ : L)
  have hcap_le_L₀ : ∀ u ∈ L₀, cap Q K ≤ ENNReal.ofReal (Q.formNormSq u.val) := by
    rintro u ⟨O, hO, hKO, hu⟩
    exact (cap_mono Q hKO).trans ((cap_eq_openCap Q hO).trans_le (openCap_le_of_ae hu))
  have hnorm_eq_cap : ENNReal.ofReal (Q.formNormSq p.val) = cap Q K := by
    refine le_antisymm ?_ ?_
    · rw [← ClosedMarkovForm.FormHilbert.norm_sq_eq_formNormSq, cap_def]
      refine le_iInf fun O ↦ le_iInf fun hO ↦ le_iInf fun hKO ↦ ?_
      rw [openCap_def]
      refine le_iInf fun u ↦ le_iInf fun hu ↦ ENNReal.ofReal_le_ofReal ?_
      rw [← ClosedMarkovForm.FormHilbert.norm_sq_eq_formNormSq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hp_le_L ⟨u⟩ (subset_closure ⟨O, hO, hKO, hu⟩)) 2
    · obtain ⟨u, huL₀, hu_lim⟩ := mem_closure_iff_seq_limit.mp hpL
      have hnorm_tend := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_formNormSq_FormHilbert Q hu_lim)
      exact ge_of_tendsto hnorm_tend (Eventually.of_forall fun n ↦ hcap_le_L₀ (u n) (huL₀ n))
  obtain ⟨u, huL₀, hu_lim⟩ := mem_closure_iff_seq_limit.mp hpL
  choose O hO hKO huO using huL₀
  choose v hv0 hv1 hvO hv_form using fun n ↦ exists_unitCutoff_admissible_qc Q (O n) (huO n)
  have hv_lim : Tendsto (fun n ↦ (⟨v n⟩ : Q.FormHilbert)) atTop (𝓝 p) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hv_mem_L : ∀ n : ℕ, (⟨v n⟩ : Q.FormHilbert) ∈ L := fun n ↦
      subset_closure ⟨O n, hO n, hKO n, hvO n⟩
    have hnorm_v_le : ∀ n : ℕ, ‖(⟨v n⟩ : Q.FormHilbert)‖ ^ 2 ≤ ‖u n‖ ^ 2 := fun n ↦ by
      rw [ClosedMarkovForm.FormHilbert.norm_sq_eq_formNormSq,
        ClosedMarkovForm.FormHilbert.norm_sq_eq_formNormSq]; exact hv_form n
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
      ((continuous_norm.pow 2).continuousAt.tendsto.comp hu_lim) (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hinner_nn : 0 ≤ inner ℝ p ((⟨v n⟩ : Q.FormHilbert) - p) := by
      by_contra hlt; rw [not_le] at hlt
      let w : Q.FormHilbert := (⟨v n⟩ : Q.FormHilbert) - p
      have hw_ne : w ≠ 0 := fun hw0 ↦ by
        have hw0' : (⟨v n⟩ : Q.FormHilbert) - p = 0 := hw0
        rw [hw0', inner_zero_right] at hlt; exact lt_irrefl 0 hlt
      have hw_sq : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
      let t : ℝ := min 1 (-inner ℝ p w / ‖w‖ ^ 2)
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hlt) hw_sq)
      have hcomb_eq : (1 - t) • p + t • (⟨v n⟩ : Q.FormHilbert) = p + t • w := by
        dsimp only [w]; rw [sub_smul, one_smul, smul_sub]; abel
      have hle_norm : ‖p‖ ^ 2 ≤ ‖p + t • w‖ ^ 2 := by
        rw [← hcomb_eq]
        exact pow_le_pow_left₀ (norm_nonneg _) (hp_le_L _
          (hL₀_convex.closure hpL (hv_mem_L n) (sub_nonneg.mpr (min_le_left _ _))
            ht_pos.le (sub_add_cancel 1 t))) 2
      have h_exp := norm_add_smul_sq_real p w t
      have ht_le : t * ‖w‖ ^ 2 ≤ -inner ℝ p w :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hw_sq.le).trans_eq
          (div_mul_cancel₀ _ hw_sq.ne')
      nlinarith
    have hdiff_sq : ‖(⟨v n⟩ : Q.FormHilbert) - p‖ ^ 2 ≤
        ‖(⟨v n⟩ : Q.FormHilbert)‖ ^ 2 - ‖p‖ ^ 2 := by
      have hexp := norm_add_smul_sq_real p ((⟨v n⟩ : Q.FormHilbert) - p) 1
      rw [one_smul, add_sub_cancel, mul_one, one_pow, one_mul] at hexp; linarith
    have hhd := hN n hn; rw [Real.dist_eq] at hhd
    have hlt_eps : ‖u n‖ ^ 2 - ‖p‖ ^ 2 < ε ^ 2 := (le_abs_self _).trans_lt hhd
    have hv_le_u := hnorm_v_le n
    rw [dist_eq_norm]; nlinarith [norm_nonneg ((⟨v n⟩ : Q.FormHilbert) - p)]
  have hv_Lp : Tendsto (fun n ↦ (v n : Lp ℝ 2 m)) atTop (𝓝 p.val.1) :=
    (ClosedMarkovForm.FormHilbert.toLp Q.toClosedMarkovForm).continuous.continuousAt.tendsto.comp
      hv_lim
  have hp0 : 0 ≤ (p.val : Lp ℝ 2 m) :=
    (isClosed_le (continuous_const : Continuous fun _ : Lp ℝ 2 m ↦ (0 : Lp ℝ 2 m))
      continuous_id).mem_of_tendsto hv_Lp (Eventually.of_forall hv0)
  obtain ⟨φ, -, hae_v⟩ := (tendstoInMeasure_of_tendsto_Lp hv_Lp).exists_seq_tendsto_ae
  have hp1 : (p.val : Lp ℝ 2 m) ≤ᵐ[m] (1 : X → ℝ) := by
    filter_upwards [hae_v, ae_all_iff.mpr fun n ↦ hv1 (φ n)] with x hlimx hlex
    exact le_of_tendsto hlimx (Eventually.of_forall hlex)
  have hp_eq_one_K : ∀ᵐ x ∂m.restrict K, (p.val : Lp ℝ 2 m) x = 1 := by
    have hall_K : ∀ᵐ x ∂m.restrict K, ∀ n : ℕ, 1 ≤ (v (φ n) : Lp ℝ 2 m) x :=
      ae_all_iff.mpr fun n ↦ ae_mono (Measure.restrict_mono (hKO (φ n)) le_rfl) (hvO (φ n))
    filter_upwards [ae_restrict_of_ae hae_v, hall_K, ae_restrict_of_ae hp1] with x hlimx hge hle
    exact le_antisymm hle (ge_of_tendsto hlimx (Eventually.of_forall hge))
  exact ⟨p.val, hp0, hp1, hnorm_eq_cap, hp_eq_one_K⟩

/-- **Uniqueness of Quasi-Continuous Representatives (`[FOT11, Lem 2.1.4]`)**:
if `f` and `g` are `Q`-quasi-continuous and `f =ᵐ[m] g`, then `f = g` `Q`-quasi-everywhere. -/
theorem quasiEverywhere_eq_of_isQuasiContinuous (Q : DirichletForm m)
    {f g : X → ℝ} (hf : IsQuasiContinuous Q f) (hg : IsQuasiContinuous Q g)
    (hfg : f =ᵐ[m] g) : QuasiEverywhere Q (fun x ↦ f x = g x) := by
  rw [quasiEverywhere_iff, isPolar_iff]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
  rw [zero_add]
  have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal ((ε : ℝ) / 2) := by positivity
  obtain ⟨O₁, hO₁, hcap₁, hfO₁⟩ := hf.2 _ hε2
  obtain ⟨O₂, hO₂, hcap₂, hgO₂⟩ := hg.2 _ hε2
  let O : Set X := O₁ ∪ O₂
  have hO : IsOpen O := hO₁.union hO₂
  have hcapO : cap Q O ≤ (ε : ℝ≥0∞) := by
    have hsum_le : cap Q O ≤ cap Q O₁ + cap Q O₂ := by
      dsimp only [O]
      rw [cap_eq_openCap Q (hO₁.union hO₂), cap_eq_openCap Q hO₁, cap_eq_openCap Q hO₂]
      exact (le_self_add).trans (openCap_union_add_inter_le Q O₁ O₂)
    calc cap Q O ≤ cap Q O₁ + cap Q O₂ := hsum_le
      _ ≤ ENNReal.ofReal ((ε : ℝ) / 2) + ENNReal.ofReal ((ε : ℝ) / 2) :=
          add_le_add hcap₁.le hcap₂.le
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
      _ ≤ (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal.le
  have hopen_ne : IsOpen ({x : ↥(Oᶜ) | f x = g x}ᶜ) :=
    (isClosed_eq
      (continuousOn_iff_continuous_domRestrict.mp
        (hfO₁.mono (compl_subset_compl.mpr subset_union_left)))
      (continuousOn_iff_continuous_domRestrict.mp
        (hgO₂.mono (compl_subset_compl.mpr subset_union_right)))).isOpen_compl
  rw [isOpen_induced_iff] at hopen_ne
  obtain ⟨V, hV, hV_eq⟩ := hopen_ne
  have hsubW : {x : X | f x ≠ g x} ⊆ O ∪ V := fun x hx ↦ by
    by_cases hxO : x ∈ O
    · exact Or.inl hxO
    · have hx_mem : (⟨x, hxO⟩ : ↥(Oᶜ)) ∈ ({x : ↥(Oᶜ) | f x = g x}ᶜ) := hx
      rw [← hV_eq] at hx_mem; exact Or.inr hx_mem
  have hOV_ae : (O ∪ V : Set X) =ᵐ[m] O := by
    have hdiff_sub : (O ∪ V) \ O ⊆ {x : X | f x ≠ g x} := by
      rintro x ⟨hxOV, hxO⟩
      rcases hxOV with h | hxV
      · exact absurd h hxO
      · have hx_mem : (⟨x, hxO⟩ : ↥(Oᶜ)) ∈ Subtype.val ⁻¹' V := hxV
        rw [hV_eq] at hx_mem; exact hx_mem
    exact ae_eq_set.mpr ⟨le_antisymm ((measure_mono hdiff_sub).trans (ae_iff.mp hfg).le) bot_le,
      by rw [Set.sdiff_eq_empty.mpr subset_union_left, measure_empty]⟩
  have hopenCap_W : openCap Q (O ∪ V) = openCap Q O := by
    rw [openCap_def, openCap_def]
    have hres := Measure.restrict_congr_set hOV_ae; simp_rw [hres]
  calc cap Q {x : X | f x ≠ g x}
      ≤ cap Q (O ∪ V) := cap_mono Q hsubW
    _ = openCap Q (O ∪ V) := cap_eq_openCap Q (hO.union hV)
    _ = openCap Q O := hopenCap_W
    _ = cap Q O := (cap_eq_openCap Q hO).symm
    _ ≤ (ε : ℝ≥0∞) := hcapO

private lemma cap_setOf_gt_abs_le [BorelSpace X] [IsFiniteMeasureOnCompacts m]
    (Q : DirichletForm m) (f : C_c(X, ℝ))
    (hf : toLpOfCc m f ∈ Q.domain) {r : ℝ} (hr : 0 < r) :
    cap Q {x : X | r < |f x|} ≤ ENNReal.ofReal (Q.formNormSq ⟨toLpOfCc m f, hf⟩ / r ^ 2) := by
  let O : Set X := {x : X | r < |f x|}
  have hO : IsOpen O := isOpen_lt continuous_const f.continuous.abs
  rw [cap_eq_openCap Q hO]
  let u : Q.domain := r⁻¹ • ⟨|toLpOfCc m f|, Q.abs_mem_domain ⟨toLpOfCc m f, hf⟩⟩
  have hu_ae : ∀ᵐ x ∂m.restrict O, 1 ≤ (u : Lp ℝ 2 m) x := by
    rw [ae_restrict_iff' hO.measurableSet]
    filter_upwards [toLpOfCc_coeFn m f, Lp.coeFn_abs (toLpOfCc m f),
      Lp.coeFn_smul r⁻¹ |toLpOfCc m f|] with x hfc hab hsm hxO
    change (r⁻¹ • |toLpOfCc m f|) x ≥ 1; rw [hsm, Pi.smul_apply, smul_eq_mul, hab, hfc]
    have h1 : r⁻¹ * r ≤ r⁻¹ * |f x| :=
      mul_le_mul_of_nonneg_left (le_of_lt hxO) (inv_nonneg.mpr hr.le)
    rwa [inv_mul_cancel₀ hr.ne'] at h1
  have hu_norm : Q.formNormSq u ≤ Q.formNormSq ⟨toLpOfCc m f, hf⟩ / r ^ 2 := by
    have habs_norm : Q.formNormSq ⟨|toLpOfCc m f|, Q.abs_mem_domain ⟨toLpOfCc m f, hf⟩⟩ ≤
        Q.formNormSq ⟨toLpOfCc m f, hf⟩ := by
      have h1 := Q.form_abs_le ⟨toLpOfCc m f, hf⟩
      have h2 : ‖|toLpOfCc m f|‖ ^ 2 = ‖toLpOfCc m f‖ ^ 2 := by
        rw [lp_norm_sq_eq_integral, lp_norm_sq_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_abs (toLpOfCc m f)] with x hx; rw [hx, sq_abs]
      simp only [ClosedMarkovForm.formNormSq_def]; linarith
    rw [formNormSq_smul_domain Q r⁻¹ _, inv_pow, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right habs_norm (sq_nonneg r)
  exact (openCap_le_of_ae hu_ae).trans (ENNReal.ofReal_le_ofReal hu_norm)

end BasicQuasiTheory

section QuasiContinuousRepresentative

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  {m : Measure X} [m.IsOpenPosMeasure] [m.Regular]

private lemma nat_add_one_le_two_pow_two_mul (k : ℕ) : (k : ℝ) + 1 ≤ (2 : ℝ) ^ (2 * k) := by
  have h1 : k + 1 ≤ 2 ^ (2 * k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc k + 1 + 1 ≤ 2 ^ (2 * k) + 1 := Nat.add_le_add_right ih 1
        _ ≤ 2 ^ (2 * k) + 2 ^ (2 * k) :=
            Nat.add_le_add_left (Nat.one_le_pow _ _ (by norm_num)) _
        _ ≤ 2 ^ (2 * (k + 1)) := by
            rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]; omega
  exact_mod_cast h1

/-- **Existence of Quasi-Continuous Representatives (`[ChenFuku, Thm 2.3.4]`,
`[FOT11, Thm 2.1.3]`)**: for a regular Dirichlet form `Q`, every `u : Q.domain` admits a
`Q`-quasi-continuous representative `f : X → ℝ` with `(u : Lp ℝ 2 m) =ᵐ[m] f`. -/
theorem exists_quasiContinuous_rep (Q : DirichletForm m) (hreg : IsRegularDirichletForm Q)
    (u : Q.domain) : ∃ f : X → ℝ, IsQuasiContinuous Q f ∧ (u : Lp ℝ 2 m) =ᵐ[m] f := by
  choose g hgD hg_norm using fun n : ℕ ↦ (isRegularDirichletForm_iff_forall_lt.mp hreg).2 u
    (by positivity : (0 : ℝ) < 1 / (8 : ℝ) ^ (n + 1))
  let w : ℕ → Q.domain := fun n ↦ ⟨toLpOfCc m (g n), hgD n⟩
  have hdiff_norm : ∀ n : ℕ, Q.formNorm (w (n + 1) - w n) < 2 / (8 : ℝ) ^ (n + 1) := fun n ↦ by
    have htri : Q.formNorm (w (n + 1) - w n) ≤
        Q.formNorm (w (n + 1) - u) + Q.formNorm (w n - u) := by
      have heq : (⟨w (n + 1) - w n⟩ : Q.FormHilbert) =
          (⟨w (n + 1) - u⟩ : Q.FormHilbert) - (⟨w n - u⟩ : Q.FormHilbert) := by
        apply ClosedMarkovForm.FormHilbert.ext; apply Subtype.ext
        change (w (n + 1)).1 - (w n).1 = (w (n + 1)).1 - u.1 - ((w n).1 - u.1); abel
      rw [← ClosedMarkovForm.FormHilbert.norm_eq_formNorm,
        ← ClosedMarkovForm.FormHilbert.norm_eq_formNorm,
        ← ClosedMarkovForm.FormHilbert.norm_eq_formNorm, heq]; exact norm_sub_le _ _
    have h1 := hg_norm (n + 1); have h2 := hg_norm n
    have h3 : (1 : ℝ) / (8 : ℝ) ^ (n + 2) ≤ 1 / (8 : ℝ) ^ (n + 1) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
    linarith [show (1 : ℝ) / (8 : ℝ) ^ (n + 1) + 1 / (8 : ℝ) ^ (n + 1) =
      2 / (8 : ℝ) ^ (n + 1) by ring]
  let E : ℕ → Set X := fun n ↦ {x : X | 1 / (2 : ℝ) ^ (n + 1) < |g (n + 1) x - g n x|}
  have hE_open : ∀ n : ℕ, IsOpen (E n) := fun n ↦
    isOpen_lt continuous_const ((g (n + 1)).continuous.sub (g n).continuous).abs
  have hE_cap : ∀ n : ℕ, cap Q (E n) ≤ ENNReal.ofReal (4 / (2 : ℝ) ^ (2 * n + 2)) := fun n ↦ by
    have hdiff_mem : toLpOfCc m (g (n + 1) - g n) ∈ Q.domain := by
      rw [toLpOfCc_sub]; exact Q.domain.sub_mem (hgD (n + 1)) (hgD n)
    have h_eq_w : (⟨toLpOfCc m (g (n + 1) - g n), hdiff_mem⟩ : Q.domain) = w (n + 1) - w n := by
      apply Subtype.ext; exact toLpOfCc_sub m _ _
    refine (cap_setOf_gt_abs_le Q (g (n + 1) - g n) hdiff_mem
      (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ (n + 1))).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [h_eq_w, ← Q.formNorm_sq]
    have hsq : Q.formNorm (w (n + 1) - w n) ^ 2 ≤ (2 / (8 : ℝ) ^ (n + 1)) ^ 2 :=
      pow_le_pow_left₀ (Q.formNorm_nonneg _) (hdiff_norm n).le 2
    have hcalc : (2 / (8 : ℝ) ^ (n + 1)) ^ 2 / (1 / (2 : ℝ) ^ (n + 1)) ^ 2 =
        4 / (2 : ℝ) ^ (4 * n + 4) := by
      have h8 : (8 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (3 * (n + 1)) := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]
      rw [div_pow, div_pow, one_pow, h8, div_eq_div_iff (by positivity) (by positivity),
        div_mul_eq_mul_div, mul_one_div, div_eq_div_iff (by positivity) (by positivity),
        ← pow_mul, ← pow_mul]
      have h1 : (2 : ℝ) ^ (3 * (n + 1) * 2) = (2 : ℝ) ^ (2 * n + 2) * (2 : ℝ) ^ (4 * n + 4) := by
        rw [← pow_add]; congr 1; ring
      rw [h1]; ring
    exact ((div_le_div_of_nonneg_right hsq (sq_nonneg _)).trans_eq hcalc).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega)))
  let F : ℕ → Set X := fun k ↦ ⋃ n ≥ k, E n
  have hF_open : ∀ k : ℕ, IsOpen (F k) := fun k ↦
    isOpen_iUnion fun n ↦ isOpen_iUnion fun _ ↦ hE_open n
  have hF_cap : ∀ k : ℕ, cap Q (F k) ≤ ENNReal.ofReal (4 / (2 : ℝ) ^ (2 * k)) := fun k ↦ by
    have hF_eq : F k = ⋃ m : ℕ, E (k + m) := by
      ext x; simp only [F, mem_iUnion, exists_prop]
      exact ⟨fun ⟨n, hnk, hxn⟩ ↦ ⟨n - k, by rwa [Nat.add_sub_cancel' hnk]⟩,
        fun ⟨m, hxm⟩ ↦ ⟨k + m, Nat.le_add_right k m, hxm⟩⟩
    rw [hF_eq]
    have heq : (fun m : ℕ ↦ 4 / (2 : ℝ) ^ (2 * (k + m) + 2)) =
        fun m : ℕ ↦ (1 / (2 : ℝ) ^ (2 * k)) * ((1 / 4 : ℝ) ^ m) := by
      ext m
      have h1 : (2 : ℝ) ^ (2 * (k + m) + 2) = 4 * (2 : ℝ) ^ (2 * k) * (4 : ℝ) ^ m := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
      rw [h1, one_div, one_div, inv_pow]; field_simp
    have hsum_b : Summable (fun m : ℕ ↦ 4 / (2 : ℝ) ^ (2 * (k + m) + 2)) := by
      rw [heq]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hsum_le : ∑' m : ℕ, cap Q (E (k + m)) ≤ ENNReal.ofReal (4 / (2 : ℝ) ^ (2 * k)) := by
      calc ∑' m : ℕ, cap Q (E (k + m))
          ≤ ∑' m : ℕ, ENNReal.ofReal (4 / (2 : ℝ) ^ (2 * (k + m) + 2)) :=
            tsum_le_tsum fun m ↦ hE_cap (k + m)
        _ = ENNReal.ofReal (∑' m : ℕ, 4 / (2 : ℝ) ^ (2 * (k + m) + 2)) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_b).symm
        _ = ENNReal.ofReal ((4 / (2 : ℝ) ^ (2 * k)) * (1 / 3)) := by
            rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
            congr 1; ring
        _ ≤ ENNReal.ofReal (4 / (2 : ℝ) ^ (2 * k)) := ENNReal.ofReal_le_ofReal
            (by nlinarith [show (0 : ℝ) ≤ 4 / (2 : ℝ) ^ (2 * k) by positivity])
    exact (cap_iUnion_le Q _).trans hsum_le
  let f : X → ℝ := fun x ↦ liminf (fun n ↦ g n x) atTop
  have h_unif_F : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x ∈ (F k)ᶜ,
      |g m x - g n x| < ε := by
    intro k ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨max k M, fun m hm n hn x hxF ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [abs_sub_comm]; exact this n hn m hm (not_le.mp hmn).le
    have hle_sum : |g m x - g n x| ≤ ∑ i ∈ Finset.Ico m n, |g (i + 1) x - g i x| := by
      rw [abs_sub_comm, ← Finset.sum_Ico_sub (fun i ↦ g i x) hmn]
      exact Finset.abs_sum_le_sum_abs _ _
    have h_each : ∀ i ∈ Finset.Ico m n, |g (i + 1) x - g i x| ≤ 1 / (2 : ℝ) ^ (i + 1) := fun i hi ↦
      le_of_not_gt fun hxE ↦ hxF (mem_iUnion₂.mpr
        ⟨i, (le_max_left k M).trans (hm.trans (Finset.mem_Ico.mp hi).1), hxE⟩)
    have hsum_geom : ∑ i ∈ Finset.Ico m n, (1 / (2 : ℝ) ^ (i + 1)) ≤ 1 / (2 : ℝ) ^ m := by
      have h1 : ∀ N₀ : ℕ, ∑ i ∈ Finset.range N₀, (1 / (2 : ℝ) ^ (i + 1)) ≤ 1 := fun N₀ ↦ by
        have hs : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ i) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
        have heq : (fun i : ℕ ↦ (1 / (2 : ℝ) ^ (i + 1))) =
            fun i : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ i := by
          ext i; rw [pow_succ', one_div, one_div, inv_pow]; ring
        rw [heq]; refine (hs.sum_le_tsum (Finset.range N₀) (fun _ _ ↦ by positivity)).trans_eq ?_
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
      have hsub_eq : Finset.Ico m n =
          (Finset.range (n - m)).map ⟨fun j ↦ m + j, add_right_injective m⟩ := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨hmi, hin⟩ ↦ ⟨i - m, by omega, by omega⟩, fun ⟨j, hj, hji⟩ ↦ by omega⟩
      rw [hsub_eq, Finset.sum_map]; simp only [Function.Embedding.coeFn_mk]
      have h2 : ∑ j ∈ Finset.range (n - m), 1 / (2 : ℝ) ^ (m + j + 1) =
          (1 / (2 : ℝ) ^ m) * ∑ j ∈ Finset.range (n - m), 1 / (2 : ℝ) ^ (j + 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show m + j + 1 = m + (j + 1) by ring, pow_add]; field_simp
      rw [h2]; exact (mul_le_mul_of_nonneg_left (h1 (n - m)) (by positivity)).trans_eq (mul_one _)
    have hpow_lt : 1 / (2 : ℝ) ^ m < ε := by
      have hmM : M ≤ m := (le_max_right k M).trans hm
      have h2m : (M : ℝ) + 1 ≤ (2 : ℝ) ^ m := by
        calc (M : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmM 1
          _ ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.succ_le_of_lt (@Nat.lt_two_pow_self m)
      exact (one_div_le_one_div_of_le (by positivity) h2m).trans_lt (hM.trans (half_lt_self hε))
    exact (hle_sum.trans (Finset.sum_le_sum h_each)).trans_lt (hsum_geom.trans_lt hpow_lt)
  have hconv_on : ∀ (k : ℕ) (x : X), x ∈ (F k)ᶜ → Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) := by
    intro k x hx
    have hcauchy : CauchySeq (fun n ↦ g n x) := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨N, hN⟩ := h_unif_F k ε hε
      exact ⟨N, fun m hm n hn ↦ by rw [Real.dist_eq]; exact hN m hm n hn x hx⟩
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hfy : f x = y := hy.liminf_eq; rwa [hfy]
  have hf_cont_F : ∀ k : ℕ, ContinuousOn f (F k)ᶜ := by
    intro k x hx; rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨N, hN⟩ := h_unif_F k (ε / 4) (by positivity)
    have hgx : |g N x - f x| ≤ ε / 4 :=
      le_of_tendsto ((continuous_const.sub continuous_id).abs.continuousAt.tendsto.comp
        (hconv_on k x hx)) (eventually_atTop.mpr ⟨N, fun n hn ↦ (hN N le_rfl n hn x hx).le⟩)
    have hcontN : ∀ᶠ y in 𝓝[(F k)ᶜ] x, dist (g N y) (g N x) < ε / 4 :=
      nhdsWithin_le_nhds (Metric.tendsto_nhds.mp (g N).continuous.continuousAt (ε / 4)
        (by positivity))
    filter_upwards [self_mem_nhdsWithin, hcontN] with y hy hgn
    have hgy : |g N y - f y| ≤ ε / 4 :=
      le_of_tendsto ((continuous_const.sub continuous_id).abs.continuousAt.tendsto.comp
        (hconv_on k y hy)) (eventually_atTop.mpr ⟨N, fun n hn ↦ (hN N le_rfl n hn y hy).le⟩)
    rw [Real.dist_eq] at hgn ⊢
    linarith [abs_sub_le (f y) (g N y) (f x), abs_sub_le (g N y) (g N x) (f x),
      abs_sub_comm (g N y) (f y)]
  have hf_qc : IsQuasiContinuous Q f := by
    refine ⟨Measurable.liminf fun n ↦ (g n).continuous.measurable, fun ε hε ↦ ?_⟩
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact ⟨F 0, hF_open 0, (hF_cap 0).trans_lt ENNReal.ofReal_lt_top, hf_cont_F 0⟩
    · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε.toReal / 4 by positivity)
      refine ⟨F k, hF_open k, (hF_cap k).trans_lt ?_, hf_cont_F k⟩
      rw [← ENNReal.ofReal_toReal hε_top, ENNReal.ofReal_lt_ofReal_iff hε_pos]
      have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) (by positivity)
        (nat_add_one_le_two_pow_two_mul k)
      linarith [show (4 : ℝ) / ((k : ℝ) + 1) = 4 * (1 / ((k : ℝ) + 1)) by ring]
  have hu_ae_f : (u : Lp ℝ 2 m) =ᵐ[m] f := by
    have hLp_tend : Tendsto (fun n ↦ (w n : Lp ℝ 2 m)) atTop (𝓝 (u : Lp ℝ 2 m)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have h3 : (1 : ℝ) / (8 : ℝ) ^ (n + 1) ≤ 1 / ((N : ℝ) + 1) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have hnat : N + 1 ≤ 8 ^ (n + 1) :=
          (Nat.add_le_add_right hn 1).trans ((Nat.le_of_lt (@Nat.lt_two_pow_self (n + 1))).trans
            (Nat.pow_le_pow_left (by norm_num) _))
        exact_mod_cast hnat
      exact (Q.norm_le_formNorm (w n - u)).trans_lt (lt_trans (lt_of_lt_of_le (hg_norm n) h3) hN)
    obtain ⟨φ, hφ_mono, hae_w⟩ := (tendstoInMeasure_of_tendsto_Lp hLp_tend).exists_seq_tendsto_ae
    have hcap_inter : cap Q (⋂ k : ℕ, F k) = 0 := by
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
      rw [zero_add]
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < (ε : ℝ) / 4 by positivity)
      have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) (by positivity)
        (nat_add_one_le_two_pow_two_mul k)
      have h4 : (4 : ℝ) / ((k : ℝ) + 1) = 4 * (1 / ((k : ℝ) + 1)) := by ring
      exact (cap_mono Q (iInter_subset F k)).trans ((hF_cap k).trans
        ((ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_coe_nnreal.le))
    have hae_not_inter : ∀ᵐ x ∂m, x ∉ (⋂ k : ℕ, F k) :=
      ae_iff.mpr (by
        have hset : {a | ¬ a ∉ (⋂ k : ℕ, F k)} = ⋂ k : ℕ, F k := by
          ext a; simp only [mem_ofPred_eq, not_not]
        rw [hset]; exact measure_eq_zero_of_cap_eq_zero Q hcap_inter)
    filter_upwards [hae_w, ae_all_iff.mpr fun n ↦ toLpOfCc_coeFn m (g n), hae_not_inter]
      with x hx_w hx_g hx_nF
    have hex_k : ∃ k : ℕ, x ∉ F k := by
      by_contra hall; push Not at hall; exact hx_nF (mem_iInter.mpr hall)
    obtain ⟨k, hxk⟩ := hex_k
    exact tendsto_nhds_unique
      (hx_w.congr' (Eventually.of_forall fun m ↦ hx_g (φ m)))
      ((hconv_on k x hxk).comp hφ_mono.tendsto_atTop)
  exact ⟨f, hf_qc, hu_ae_f⟩

end QuasiContinuousRepresentative

end EquilibriumPotentialAndQuasiContinuity

end DirichletForm

section BoolWitness

local instance instBoolCountIsOpenPosMeasure :
    (Measure.count : Measure Bool).IsOpenPosMeasure :=
  ⟨fun U _ hU ↦ by simp [hU.ne_empty]⟩

/-- Concrete witness: `DirichletForm.boolTwoPoint` is a regular Dirichlet form on `Bool`. -/
theorem isRegularDirichletForm_boolTwoPoint :
    IsRegularDirichletForm DirichletForm.boolTwoPoint := by
  rw [isRegularDirichletForm_iff_forall_lt]
  refine ⟨fun f ε hε ↦ ?_, fun u ε hε ↦ ?_⟩
  · refine ⟨f, Submodule.mem_top, ?_⟩
    simpa [CompactlySupportedContinuousMap.supNorm_zero] using hε
  · let f : C_c(Bool, ℝ) :=
      ⟨⟨fun b ↦ (u : Lp ℝ 2 Measure.count) b, continuous_of_discreteTopology⟩,
        HasCompactSupport.of_compactSpace _⟩
    refine ⟨f, Submodule.mem_top, ?_⟩
    have heq : (⟨DirichletForm.toLpOfCc Measure.count f, Submodule.mem_top⟩ :
        DirichletForm.boolTwoPoint.domain) = u := by
      apply Subtype.ext
      apply Lp.ext
      filter_upwards [DirichletForm.toLpOfCc_coeFn Measure.count f] with b hb
      exact hb
    rw [heq, sub_self]
    simpa [ClosedMarkovForm.formNorm_def, ClosedMarkovForm.formNormSq_def] using hε

/-- Concrete non-degenerate capacity witness: both `{true}` and `{false}` have strictly positive
`DirichletForm.boolTwoPoint`-capacity (`1`). -/
theorem boolTwoPoint_cap_singleton_pos :
    0 < DirichletForm.boolTwoPoint.cap ({true} : Set Bool) ∧
      0 < DirichletForm.boolTwoPoint.cap ({false} : Set Bool) := by
  have h1 : (1 : ℝ≥0∞) ≤ DirichletForm.boolTwoPoint.cap ({true} : Set Bool) := by
    calc (1 : ℝ≥0∞) = (Measure.count : Measure Bool) {true} := by simp
      _ ≤ DirichletForm.boolTwoPoint.cap {true} := DirichletForm.boolTwoPoint.measure_le_cap _
  have h2 : (1 : ℝ≥0∞) ≤ DirichletForm.boolTwoPoint.cap ({false} : Set Bool) := by
    calc (1 : ℝ≥0∞) = (Measure.count : Measure Bool) {false} := by simp
      _ ≤ DirichletForm.boolTwoPoint.cap {false} := DirichletForm.boolTwoPoint.measure_le_cap _
  exact ⟨lt_of_lt_of_le zero_lt_one h1, lt_of_lt_of_le zero_lt_one h2⟩

end BoolWitness

end Analysis
