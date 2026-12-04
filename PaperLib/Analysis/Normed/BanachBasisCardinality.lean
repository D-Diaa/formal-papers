module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.SetTheory.Cardinal.Continuum

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.SetTheory.Cardinal.Finsupp

/-!
# Cardinality of Infinite-Dimensional Banach Spaces and Hamel Bases

This module establishes classical cardinality and algebraic-isomorphism theorems for
infinite-dimensional normed and Banach spaces over `ℝ` or `ℂ` (`RCLike 𝕜`), using standard Lean
axioms:

- `NormedSpace.card_eq_continuum_of_separable_of_nontrivial` and
  `NormedSpace.card_eq_continuum_of_separable`: every nontrivial (in particular,
  infinite-dimensional) separable normed space over `𝕜` has cardinality `𝔠`.
- `NormedSpace.continuum_le_rank_of_complete` and
  `NormedSpace.continuum_le_card_basis_of_complete`: every infinite-dimensional Banach space
  over `𝕜` has algebraic dimension (`Module.rank`) and every Hamel basis of cardinality at least
  `𝔠` (via a biorthogonal sequence and Vandermonde independence of geometric power vectors).
- `NormedSpace.card_basis_eq_card_of_complete`: every Hamel basis of an infinite-dimensional
  Banach space over `𝕜` has the same cardinality as the space itself (Halbeisen–Hungerbühler).
- `NormedSpace.linearEquivOfCardEqOfComplete`: any two infinite-dimensional Banach spaces
  over `𝕜` of equal cardinality are linearly isomorphic (`E ≃ₗ[𝕜] F`).
- `lp.not_separableSpace_top`, `lp.card_top_eq_continuum`, `lp.not_finiteDimensional_top`: the
  bounded sequence space `ℓ^∞(ℕ, 𝕜)` is non-separable, has cardinality `𝔠`, and is
  infinite-dimensional.
-/

public section

open scoped Topology NNReal ENNReal

universe u v w

private theorem nontrivial_of_not_finiteDimensional {𝕜 : Type*} [DivisionRing 𝕜] {E : Type*}
    [AddCommGroup E] [Module 𝕜 E] (hinf : ¬ FiniteDimensional 𝕜 E) : Nontrivial E := by
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  exact hinf inferInstance

private noncomputable def cantorReal (S : Set ℕ) : ℝ :=
  ∑' n : ℕ, (@ite _ (n ∈ S) (Classical.propDecidable _) (1 : ℝ) 0) * (1 / 3 : ℝ) ^ (n + 1)

private theorem cantorReal_mem_Icc (S : Set ℕ) : cantorReal S ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  have hgeom : Summable (fun n : ℕ ↦ (1 / 3 : ℝ) ^ (n + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective (add_left_injective 1)
  have hsum : Summable (fun n : ℕ ↦
      (@ite _ (n ∈ S) (Classical.propDecidable _) (1 : ℝ) 0) * (1 / 3 : ℝ) ^ (n + 1)) :=
    Summable.of_nonneg_of_le (fun n ↦ by by_cases hn : n ∈ S <;> simp [hn])
      (fun n ↦ by by_cases hn : n ∈ S <;> simp [hn]) hgeom
  refine ⟨tsum_nonneg fun n ↦ by by_cases hn : n ∈ S <;> simp [hn], ?_⟩
  calc cantorReal S
    _ ≤ ∑' n : ℕ, (1 / 3 : ℝ) ^ (n + 1) :=
      hsum.tsum_le_tsum (fun n ↦ by by_cases hn : n ∈ S <;> simp [hn]) hgeom
    _ = ∑' n : ℕ, (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ n := by
      congr 1; ext n; rw [pow_succ', mul_comm]
    _ = (1 / 3 : ℝ) * ∑' n : ℕ, (1 / 3 : ℝ) ^ n := tsum_mul_left
    _ = (1 / 3 : ℝ) * (1 - (1 / 3 : ℝ))⁻¹ := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = 1 / 2 := by norm_num

private theorem cantorReal_injective : Function.Injective cantorReal := by
  classical
  have hsep : ∀ {S T : Set ℕ} {k : ℕ},
      (∀ m < k, (m ∈ S ↔ m ∈ T)) → k ∈ S → k ∉ T → cantorReal T < cantorReal S := by
    intro S T k hlt hkS hkT
    let a : Set ℕ → ℕ → ℝ := fun U n ↦ (if n ∈ U then (1 : ℝ) else 0) * (1 / 3 : ℝ) ^ (n + 1)
    have hsumU : ∀ U : Set ℕ, Summable (a U) := fun U ↦ by
      have hgeom : Summable (fun n : ℕ ↦ (1 / 3 : ℝ) ^ (n + 1)) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
          (add_left_injective 1)
      exact Summable.of_nonneg_of_le (fun n ↦ by dsimp only [a]; split_ifs <;> positivity)
        (fun n ↦ by dsimp only [a]; split_ifs <;> simp) hgeom
    have hsplit : ∀ U : Set ℕ,
        cantorReal U = (∑ n ∈ Finset.range k, a U n) + a U k + ∑' m : ℕ, a U (m + (k + 1)) := by
      intro U
      have h1 : ∑' i : ℕ, a U i =
          (∑ x ∈ Finset.range (k + 1), a U x) + ∑' i : ℕ, a U (i + (k + 1)) :=
        ((hsumU U).sum_add_tsum_nat_add (k + 1)).symm
      rw [Finset.sum_range_succ] at h1; exact h1
    have heq_init : (∑ n ∈ Finset.range k, a T n) = ∑ n ∈ Finset.range k, a S n :=
      Finset.sum_congr rfl fun n hn ↦ by simp [a, hlt n (Finset.mem_range.mp hn)]
    have htail_nonneg : 0 ≤ ∑' m : ℕ, a S (m + (k + 1)) :=
      tsum_nonneg fun m ↦ by dsimp only [a]; split_ifs <;> positivity
    have htail_le : (∑' m : ℕ, a T (m + (k + 1))) < (1 / 3 : ℝ) ^ (k + 1) := by
      have hgeom_tail : Summable (fun m : ℕ ↦ (1 / 3 : ℝ) ^ (m + (k + 1) + 1)) :=
        ((hsumU Set.univ).comp_injective (add_left_injective (k + 1))).congr fun m ↦ by simp [a]
      have hsum_tail : Summable (fun m : ℕ ↦ a T (m + (k + 1))) :=
        (hsumU T).comp_injective (add_left_injective (k + 1))
      calc (∑' m : ℕ, a T (m + (k + 1)))
        _ ≤ ∑' m : ℕ, (1 / 3 : ℝ) ^ (m + (k + 1) + 1) :=
          hsum_tail.tsum_le_tsum (fun m ↦ by dsimp only [a]; split_ifs <;> simp) hgeom_tail
        _ = ∑' m : ℕ, ((1 / 3 : ℝ) ^ (k + 2)) * (1 / 3 : ℝ) ^ m := by
          congr 1; ext m; rw [show m + (k + 1) + 1 = (k + 2) + m by omega, pow_add]
        _ = ((1 / 3 : ℝ) ^ (k + 2)) * ∑' m : ℕ, (1 / 3 : ℝ) ^ m := tsum_mul_left
        _ = ((1 / 3 : ℝ) ^ (k + 2)) * (1 - (1 / 3 : ℝ))⁻¹ := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        _ = (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ (k + 1) := by rw [pow_succ']; ring
        _ < (1 / 3 : ℝ) ^ (k + 1) := by
          have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ (k + 1) := by positivity
          linarith
    have haTk : a T k = 0 := by simp [a, hkT]
    have haSk : a S k = (1 / 3 : ℝ) ^ (k + 1) := by simp [a, hkS]
    rw [hsplit T, hsplit S, heq_init, haTk, haSk]; linarith
  intro S T hST; by_contra hne
  have hex : ∃ n : ℕ, ¬ (n ∈ S ↔ n ∈ T) := by
    by_contra hall; push Not at hall; exact hne (Set.ext hall)
  let k := Nat.find hex
  have hk : ¬ (k ∈ S ↔ k ∈ T) := Nat.find_spec hex
  have hmin : ∀ m < k, (m ∈ S ↔ m ∈ T) := fun m hm ↦ not_not.mp (Nat.find_min hex hm)
  by_cases hkS : k ∈ S
  · exact (hsep hmin hkS fun ht ↦ hk ⟨fun _ ↦ ht, fun _ ↦ hkS⟩).ne' hST
  · have hkT : k ∈ T := by
      by_contra hnt; exact hk ⟨fun hs ↦ False.elim (hkS hs), fun ht ↦ False.elim (hnt ht)⟩
    exact (hsep (fun m hm ↦ (hmin m hm).symm) hkT hkS).ne' hST.symm

private theorem continuum_le_card_Ioo_zero_one :
    Cardinal.continuum.{0} ≤ Cardinal.mk (Set.Ioo (0 : ℝ) 1) := by
  let f : Set ℕ → Set.Ioo (0 : ℝ) 1 := fun S ↦
    ⟨(1 / 4 : ℝ) + cantorReal S, ⟨by linarith [(cantorReal_mem_Icc S).1],
      by linarith [(cantorReal_mem_Icc S).2]⟩⟩
  have hinj : Function.Injective f := fun S T hST ↦
    cantorReal_injective (add_left_cancel (congr_arg Subtype.val hST))
  have hle := Cardinal.mk_le_of_injective hinj
  rwa [Cardinal.mk_set, @Cardinal.mk_denumerable ℕ _, Cardinal.two_power_aleph0] at hle

private theorem card_real_eq_continuum : Cardinal.mk ℝ = Cardinal.continuum.{0} := by
  apply le_antisymm
  · let cut : ℝ → Set (ℤ × ℕ) := fun r ↦ {p : ℤ × ℕ | (p.1 : ℝ) < r * ((p.2 + 1 : ℕ) : ℝ)}
    have hinj : Function.Injective cut := by
      have hlt_cut : ∀ {r₁ r₂ : ℝ}, r₁ < r₂ → cut r₁ ≠ cut r₂ := by
        intro r₁ r₂ hlt heq
        obtain ⟨b, hb⟩ := exists_nat_gt ((r₂ - r₁)⁻¹)
        have hgap : 1 < (r₂ - r₁) * ((b + 1 : ℕ) : ℝ) := by
          have hb' : (r₂ - r₁)⁻¹ < ((b + 1 : ℕ) : ℝ) := by push_cast; linarith
          have hmul := mul_lt_mul_of_pos_left hb' (sub_pos.mpr hlt)
          rwa [mul_inv_cancel₀ (sub_ne_zero.mpr hlt.ne')] at hmul
        let a : ℤ := ⌊r₁ * ((b + 1 : ℕ) : ℝ)⌋ + 1
        have ha : r₁ * ((b + 1 : ℕ) : ℝ) < (a : ℝ) := by
          dsimp only [a]; push_cast; exact Int.lt_floor_add_one _
        have ha_le : (a : ℝ) ≤ r₁ * ((b + 1 : ℕ) : ℝ) + 1 := by
          have hfl := Int.floor_le (r₁ * ((b + 1 : ℕ) : ℝ))
          dsimp only [a]; push_cast at hfl ⊢; linarith
        have ha2 : (a : ℝ) < r₂ * ((b + 1 : ℕ) : ℝ) := by linarith
        have hmem2 : (a, b) ∈ cut r₂ := ha2
        rw [← heq] at hmem2
        exact lt_asymm ha hmem2
      intro r₁ r₂ heq
      rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
      · exact False.elim (hlt_cut hlt heq)
      · rfl
      · exact False.elim (hlt_cut hgt heq.symm)
    have hle := Cardinal.mk_le_of_injective hinj
    rw [Cardinal.mk_set, Cardinal.mk_prod, @Cardinal.mk_denumerable ℤ _,
      @Cardinal.mk_denumerable ℕ _, Cardinal.lift_id, Cardinal.aleph0_mul_aleph0,
      Cardinal.two_power_aleph0] at hle
    exact hle
  · exact continuum_le_card_Ioo_zero_one.trans (Cardinal.mk_subtype_le _)

private theorem card_rclike_eq_continuum (𝕜 : Type u) [RCLike 𝕜] :
    Cardinal.mk 𝕜 = Cardinal.continuum.{u} := by
  apply le_antisymm
  · have hinj : Function.Injective (fun z : 𝕜 ↦ (RCLike.re z, RCLike.im z)) := by
      intro z w h
      exact RCLike.ext (congr_arg Prod.fst h) (congr_arg Prod.snd h)
    have hle := Cardinal.lift_mk_le'.mpr ⟨⟨fun z : 𝕜 ↦ (RCLike.re z, RCLike.im z), hinj⟩⟩
    simpa only [Cardinal.mk_prod, card_real_eq_continuum, Cardinal.lift_id,
      Cardinal.continuum_mul_self, Cardinal.lift_continuum, Cardinal.lift_uzero] using hle
  · have hinj : Function.Injective (fun r : ℝ ↦ (r : 𝕜)) := RCLike.ofReal_injective
    have hle := Cardinal.lift_mk_le'.mpr ⟨⟨fun r : ℝ ↦ (r : 𝕜), hinj⟩⟩
    simpa only [card_real_eq_continuum, Cardinal.lift_continuum, Cardinal.lift_uzero] using hle

namespace NormedSpace

/-- Every nontrivial separable normed space over `𝕜` (`ℝ` or `ℂ`) has the cardinality of the
continuum `𝔠`. -/
theorem card_eq_continuum_of_separable_of_nontrivial {𝕜 : Type*} [RCLike 𝕜] {E : Type u}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace.SeparableSpace E] [Nontrivial E] :
    Cardinal.mk E = Cardinal.continuum.{u} := by
  apply le_antisymm
  · obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
    have hcountD : Countable D := hD_count.to_subtype
    let Seq := {f : ℕ → D // ∃ x : E, Filter.Tendsto (fun n ↦ (f n : E)) Filter.atTop (𝓝 x)}
    have hsurj : Function.Surjective (fun s : Seq ↦ Classical.choose s.2) := by
      intro x
      obtain ⟨u, huD, hutend⟩ := mem_closure_iff_seq_limit.mp (hD_dense x)
      let f : ℕ → D := fun n ↦ ⟨u n, huD n⟩
      have hex : ∃ y : E, Filter.Tendsto (fun n ↦ (f n : E)) Filter.atTop (𝓝 y) := ⟨x, hutend⟩
      refine ⟨⟨f, hex⟩, tendsto_nhds_unique (Classical.choose_spec hex) hutend⟩
    have hle1 : Cardinal.mk E ≤ Cardinal.mk Seq := Cardinal.mk_le_of_surjective hsurj
    have hle2 : Cardinal.mk Seq ≤ Cardinal.mk (ℕ → D) := Cardinal.mk_subtype_le _
    have hle3 : Cardinal.mk (ℕ → D) ≤ Cardinal.continuum.{u} := by
      rw [Cardinal.mk_pi, Cardinal.prod_const, @Cardinal.mk_denumerable ℕ _,
        Cardinal.lift_uzero, Cardinal.lift_aleph0]
      calc Cardinal.mk D ^ Cardinal.aleph0.{u}
        _ ≤ Cardinal.aleph0.{u} ^ Cardinal.aleph0.{u} :=
          Cardinal.power_le_power_right Cardinal.mk_le_aleph0
        _ = Cardinal.continuum.{u} := Cardinal.aleph0_power_aleph0
    exact (hle1.trans hle2).trans hle3
  · obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
    have hinj : Function.Injective (fun r : ℝ ↦ (r : 𝕜) • x₀) := by
      intro r₁ r₂ hr
      have hsub : ((r₁ - r₂ : ℝ) : 𝕜) • x₀ = 0 := by
        rw [RCLike.ofReal_sub, sub_smul, sub_eq_zero]
        exact hr
      have hc : ((r₁ - r₂ : ℝ) : 𝕜) = 0 := (smul_eq_zero.mp hsub).resolve_right hx₀
      exact sub_eq_zero.mp (RCLike.ofReal_eq_zero.mp hc)
    have hle := Cardinal.lift_mk_le'.mpr ⟨⟨fun r : ℝ ↦ (r : 𝕜) • x₀, hinj⟩⟩
    rw [card_real_eq_continuum, Cardinal.lift_continuum, Cardinal.lift_uzero] at hle
    exact hle

/-- Every separable infinite-dimensional normed space over `𝕜` (`ℝ` or `ℂ`) has the cardinality of
the continuum `𝔠`. -/
theorem card_eq_continuum_of_separable {𝕜 : Type*} [RCLike 𝕜] {E : Type u}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace.SeparableSpace E]
    (hinf : ¬ FiniteDimensional 𝕜 E) :
    Cardinal.mk E = Cardinal.continuum.{u} := by
  have : Nontrivial E := nontrivial_of_not_finiteDimensional hinf
  exact card_eq_continuum_of_separable_of_nontrivial (𝕜 := 𝕜)

private theorem exists_ne_zero_forall_apply_eq_zero {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (hinf : ¬ FiniteDimensional 𝕜 E) {n : ℕ}
    (f : Fin n → StrongDual 𝕜 E) :
    ∃ x : E, x ≠ 0 ∧ ∀ i : Fin n, f i x = 0 := by
  let Φ : E →ₗ[𝕜] (Fin n → 𝕜) :=
    { toFun := fun x i ↦ f i x
      map_add' := fun x y ↦ by ext i; exact map_add (f i) x y
      map_smul' := fun c x ↦ by ext i; exact map_smul (f i) c x }
  by_contra hall
  push Not at hall
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    by_contra hx0
    obtain ⟨i, hi⟩ := hall x hx0
    exact hi (congr_fun hx i)
  exact hinf (FiniteDimensional.of_injective Φ hinj)

private theorem exists_dual_last_one {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {n : ℕ}
    (e : Fin (n + 1) → E) (f_prev : Fin n → StrongDual 𝕜 E)
    (hnorm : ∀ i : Fin (n + 1), ‖e i‖ = 1)
    (hbiorth : ∀ (k : Fin n) (j : Fin (n + 1)),
      k.1 ≤ j.1 → f_prev k (e j) = if k.1 = j.1 then 1 else 0) :
    ∃ fn : StrongDual 𝕜 E, ∀ j : Fin (n + 1), fn (e j) = if n = j.1 then 1 else 0 := by
  have hindep : LinearIndependent 𝕜 e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    induction hj : j.1 using Nat.strong_induction_on generalizing j with
    | ind m ih =>
      by_cases hm : m < n
      · let k : Fin n := ⟨m, hm⟩
        have h0 : f_prev k (∑ i : Fin (n + 1), c i • e i) = 0 := by rw [hc, map_zero]
        rw [map_sum] at h0
        have hsum : ∑ i : Fin (n + 1), f_prev k (c i • e i) = c j := by
          rw [Finset.sum_eq_single j]
          · have hkj : k.1 ≤ j.1 := le_of_eq hj.symm
            rw [map_smul, smul_eq_mul, hbiorth k j hkj,
              ite_eq_left_iff.mpr (fun hne ↦ False.elim (hne hj.symm)), mul_one]
          · intro i _ hij
            by_cases him : i.1 < m
            · rw [map_smul, smul_eq_mul, ih i.1 him i rfl, zero_mul]
            · have hle : k.1 ≤ i.1 := not_lt.mp him
              have hne : k.1 ≠ i.1 := fun heq ↦ hij (Fin.ext (heq.symm.trans hj.symm))
              rw [map_smul, smul_eq_mul, hbiorth k i hle,
                ite_eq_right_iff.mpr (fun heq ↦ False.elim (hne heq)), mul_zero]
          · intro hj_mem
            exact False.elim (hj_mem (Finset.mem_univ j))
        exact hsum.symm.trans h0
      · have hmn : m = n := Nat.eq_of_lt_succ_of_not_lt (hj ▸ j.2) hm
        have hsum : ∑ i : Fin (n + 1), c i • e i = c j • e j := by
          rw [Finset.sum_eq_single j]
          · intro i _ hij
            have hle_n : i.1 ≤ n := Nat.lt_succ_iff.mp i.2
            have hne : i.1 ≠ m := fun heq ↦ hij (Fin.ext (heq.trans hj.symm))
            have hilt : i.1 < m := lt_of_le_of_ne (hmn ▸ hle_n) hne
            rw [ih i.1 hilt i rfl, zero_smul]
          · intro hj_mem
            exact False.elim (hj_mem (Finset.mem_univ j))
        rw [hsum] at hc
        have hej0 : e j ≠ 0 := by
          intro he0
          have h1 := hnorm j
          rw [he0, norm_zero] at h1
          exact zero_ne_one h1
        exact (smul_eq_zero.mp hc).resolve_right hej0
  let p : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range e)
  have hfinp : FiniteDimensional 𝕜 p := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range e)
  let b : Module.Basis (Fin (n + 1)) 𝕜 p := Module.Basis.span hindep
  let φ : p →ₗ[𝕜] 𝕜 := b.constr 𝕜 (fun j : Fin (n + 1) ↦ if n = j.1 then (1 : 𝕜) else 0)
  obtain ⟨fn, hfn, _⟩ := exists_extension_norm_eq p φ.toContinuousLinearMap
  refine ⟨fn, fun j ↦ ?_⟩
  have hbj : (b j : E) = e j := congr_arg Subtype.val (Module.Basis.span_apply hindep j)
  have hval : fn (b j) = φ (b j) := hfn (b j)
  rw [hbj] at hval
  exact hval.trans (b.constr_basis 𝕜 (fun j : Fin (n + 1) ↦ if n = j.1 then (1 : 𝕜) else 0) j)

private abbrev BiorthogonalPrefix (𝕜 : Type*) [RCLike 𝕜] (E : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (n : ℕ) :=
  { p : (Fin n → E) × (Fin n → StrongDual 𝕜 E) //
    (∀ i : Fin n, ‖p.1 i‖ = 1) ∧
    (∀ i j : Fin n, p.2 i (p.1 j) = if i = j then 1 else 0) }

private noncomputable def biorthogonalPrefixStep {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (hinf : ¬ FiniteDimensional 𝕜 E) {n : ℕ}
    (P : BiorthogonalPrefix 𝕜 E n) : BiorthogonalPrefix 𝕜 E (n + 1) := by
  let hx := exists_ne_zero_forall_apply_eq_zero hinf P.1.2
  let x : E := Classical.choose hx
  have hx0 : x ≠ 0 := (Classical.choose_spec hx).1
  have hfx : ∀ i : Fin n, P.1.2 i x = 0 := (Classical.choose_spec hx).2
  let en : E := ((‖x‖ : 𝕜)⁻¹) • x
  have hnorm_en : ‖en‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos (norm_pos_iff.mpr hx0),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
  have hfen : ∀ i : Fin n, P.1.2 i en = 0 := fun i ↦ by
    simp only [en, map_smul, hfx i, smul_zero]
  let e' : Fin (n + 1) → E := Fin.snoc P.1.1 en
  have hnorm_e' : ∀ j : Fin (n + 1), ‖e' j‖ = 1 := fun j ↦ by
    refine Fin.lastCases ?_ ?_ j
    · simpa only [e', Fin.snoc_last] using hnorm_en
    · intro k
      simpa only [e', Fin.snoc_castSucc] using P.2.1 k
  have hbiorth_prev : ∀ (k : Fin n) (j : Fin (n + 1)),
      k.1 ≤ j.1 → P.1.2 k (e' j) = if k.1 = j.1 then 1 else 0 := by
    intro k j hkj
    refine Fin.lastCases ?_ ?_ j
    · simp only [e', Fin.snoc_last, hfen k, Fin.val_last, ne_of_lt k.2, ite_false]
    · intro j₀
      simp only [e', Fin.snoc_castSucc, P.2.2 k j₀, Fin.val_castSucc, Fin.ext_iff]
  let hfn := exists_dual_last_one e' P.1.2 hnorm_e' hbiorth_prev
  let fn : StrongDual 𝕜 E := Classical.choose hfn
  have hfn_spec : ∀ j : Fin (n + 1), fn (e' j) = if n = j.1 then 1 else 0 :=
    Classical.choose_spec hfn
  let f' : Fin (n + 1) → StrongDual 𝕜 E := Fin.snoc P.1.2 fn
  refine ⟨(e', f'), hnorm_e', fun i j ↦ ?_⟩
  refine Fin.lastCases ?_ ?_ i
  · simp only [f', Fin.snoc_last, hfn_spec j, Fin.ext_iff, Fin.val_last, eq_comm]
  · intro i₀
    refine Fin.lastCases ?_ ?_ j
    · simp only [f', e', Fin.snoc_castSucc, Fin.snoc_last, hfen i₀, Fin.ext_iff,
        Fin.val_castSucc, Fin.val_last, ne_of_lt i₀.2, ite_false]
    · intro j₀
      simp only [f', e', Fin.snoc_castSucc, P.2.2 i₀ j₀, Fin.ext_iff, Fin.val_castSucc]

private noncomputable def biorthogonalPrefix {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (hinf : ¬ FiniteDimensional 𝕜 E) :
    (n : ℕ) → BiorthogonalPrefix 𝕜 E n
  | 0 => ⟨(Fin.elim0, Fin.elim0), fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | n + 1 => biorthogonalPrefixStep hinf (biorthogonalPrefix hinf n)

private theorem biorthogonalPrefix_e_le {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (hinf : ¬ FiniteDimensional 𝕜 E)
    {m n : ℕ} (hmn : m ≤ n) (i : Fin m) :
    (biorthogonalPrefix hinf n).1.1 ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ =
      (biorthogonalPrefix hinf m).1.1 i := by
  induction hmn with
  | refl => rfl
  | @step k hmk ih =>
    have hstep :
        (biorthogonalPrefix hinf (k + 1)).1.1 ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_succ_of_le hmk)⟩ =
        (biorthogonalPrefix hinf k).1.1 ⟨i.1, lt_of_lt_of_le i.2 hmk⟩ := by
      dsimp [biorthogonalPrefix, biorthogonalPrefixStep, Fin.snoc]
      exact dite_eq_left_of_eq_true (eq_true (lt_of_lt_of_le i.2 hmk))
    exact hstep.trans ih

private theorem biorthogonalPrefix_f_le {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (hinf : ¬ FiniteDimensional 𝕜 E)
    {m n : ℕ} (hmn : m ≤ n) (i : Fin m) :
    (biorthogonalPrefix hinf n).1.2 ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ =
      (biorthogonalPrefix hinf m).1.2 i := by
  induction hmn with
  | refl => rfl
  | @step k hmk ih =>
    have hstep :
        (biorthogonalPrefix hinf (k + 1)).1.2 ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_succ_of_le hmk)⟩ =
        (biorthogonalPrefix hinf k).1.2 ⟨i.1, lt_of_lt_of_le i.2 hmk⟩ := by
      dsimp [biorthogonalPrefix, biorthogonalPrefixStep, Fin.snoc]
      exact dite_eq_left_of_eq_true (eq_true (lt_of_lt_of_le i.2 hmk))
    exact hstep.trans ih

private theorem exists_biorthogonal_seq {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ (e : ℕ → E) (f : ℕ → StrongDual 𝕜 E),
      (∀ n : ℕ, ‖e n‖ = 1) ∧
      (∀ k n : ℕ, f k (e n) = if k = n then 1 else 0) := by
  refine ⟨fun n ↦ (biorthogonalPrefix hinf (n + 1)).1.1 (Fin.last n),
    fun k ↦ (biorthogonalPrefix hinf (k + 1)).1.2 (Fin.last k),
    fun n ↦ (biorthogonalPrefix hinf (n + 1)).2.1 (Fin.last n),
    fun k n ↦ ?_⟩
  dsimp only
  let m := max k n + 1
  have hkm : k + 1 ≤ m := Nat.add_le_add_right (le_max_left k n) 1
  have hnm : n + 1 ≤ m := Nat.add_le_add_right (le_max_right k n) 1
  have hf := biorthogonalPrefix_f_le hinf hkm (Fin.last k)
  have he := biorthogonalPrefix_e_le hinf hnm (Fin.last n)
  rw [← hf, ← he, (biorthogonalPrefix hinf m).2.2]
  simp [Fin.ext_iff]

/-- Every infinite-dimensional Banach space over `𝕜` (`ℝ` or `ℂ`) has algebraic dimension
(`Module.rank`) at least the continuum `𝔠`. -/
theorem continuum_le_rank_of_complete {𝕜 : Type*} [RCLike 𝕜] {E : Type u}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (hinf : ¬ FiniteDimensional 𝕜 E) :
    Cardinal.continuum.{u} ≤ Module.rank 𝕜 E := by
  obtain ⟨e, f, hnorm_e, hbiorth⟩ := exists_biorthogonal_seq hinf
  let I01 := Set.Ioo (0 : ℝ) 1
  let v : I01 → E := fun r ↦ ∑' n : ℕ, ((r.1 ^ n : ℝ) : 𝕜) • e n
  have hv_summable : ∀ r : I01, Summable (fun n : ℕ ↦ ((r.1 ^ n : ℝ) : 𝕜) • e n) := by
    intro r
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one r.2.1.le r.2.2) (fun n ↦ ?_)
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (pow_nonneg r.2.1.le n), hnorm_e n, mul_one]
  have hfv : ∀ (k : ℕ) (r : I01), f k (v r) = ((r.1 : 𝕜) ^ k) := by
    intro k r
    dsimp only [v]
    rw [(f k).map_tsum (hv_summable r), tsum_eq_single k]
    · simp [hbiorth k k]
    · intro n hnk
      simp [hbiorth k n, Ne.symm hnk]
  have hindep : LinearIndependent 𝕜 v := by
    rw [linearIndependent_iff']
    intro s c hc r hr
    let e_s : Fin s.card ≃ s := s.equivFin.symm
    let w : Fin s.card → 𝕜 := fun i ↦ ((e_s i).1.1 : 𝕜)
    let M : Matrix (Fin s.card) (Fin s.card) 𝕜 := (Matrix.vandermonde w).transpose
    have hmul : Matrix.mulVec M (fun i ↦ c (e_s i)) = 0 := by
      ext k
      have hk : f k.1 (∑ u ∈ s, c u • v u) = 0 := by rw [hc, map_zero]
      rw [map_sum] at hk
      have hsort : (∑ u ∈ s, f k.1 (c u • v u)) =
          ∑ i : Fin s.card, f k.1 (c (e_s i).1 • v (e_s i).1) := by
        refine Finset.sum_bij (fun (u : I01) (hu : u ∈ s) ↦ e_s.symm ⟨u, hu⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun u₁ hu₁ u₂ hu₂ h ↦ Subtype.ext_iff.mp (e_s.symm.injective h))
          (fun i _ ↦ ⟨(e_s i).1, (e_s i).2, by simp⟩)
          (fun u hu ↦ by simp)
      rw [hsort] at hk
      have hterm : ∀ i : Fin s.card,
          f k.1 (c (e_s i).1 • v (e_s i).1) = M k i * c (e_s i).1 := by
        intro i
        rw [map_smul, smul_eq_mul, hfv k.1 (e_s i).1, mul_comm]
        rfl
      simp only [hterm] at hk
      exact hk
    have hw_inj : Function.Injective w := by
      intro i j hij
      exact e_s.injective (Subtype.ext (Subtype.ext (RCLike.ofReal_injective hij)))
    have hdet : M.det ≠ 0 := by
      rw [Matrix.det_transpose]
      exact (Matrix.det_vandermonde_ne_zero_iff).mpr hw_inj
    have hvec0 : (fun i ↦ c (e_s i)) = 0 := by
      calc (fun i ↦ c (e_s i))
        _ = (M⁻¹ * M).mulVec (fun i ↦ c (e_s i)) := by
          rw [Matrix.nonsing_inv_mul M (Ne.isUnit hdet), Matrix.one_mulVec]
        _ = M⁻¹.mulVec (Matrix.mulVec M (fun i ↦ c (e_s i))) :=
          (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hmul, Matrix.mulVec_zero]
    simpa using congr_fun hvec0 (e_s.symm ⟨r, hr⟩)
  have h1 : Cardinal.mk (ULift.{u} I01) ≤ Module.rank 𝕜 E :=
    (hindep.comp ULift.down ULift.down_injective).cardinal_le_rank
  have h2 : Cardinal.continuum.{u} ≤ Cardinal.mk (ULift.{u} I01) := by
    simpa only [Cardinal.mk_uLift, Cardinal.lift_continuum] using
      Cardinal.lift_le.{u, 0}.mpr continuum_le_card_Ioo_zero_one
  exact h2.trans h1

/-- Every Hamel basis of an infinite-dimensional Banach space over `𝕜` (`ℝ` or `ℂ`) has cardinality
at least the continuum `𝔠`. -/
theorem continuum_le_card_basis_of_complete {𝕜 : Type*} [RCLike 𝕜] {E : Type u}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (hinf : ¬ FiniteDimensional 𝕜 E) {ι : Type v} (b : Module.Basis ι 𝕜 E) :
    Cardinal.continuum.{v} ≤ Cardinal.mk ι := by
  have hlift := Cardinal.lift_le.{v, u}.mpr (continuum_le_rank_of_complete hinf)
  rw [← b.mk_eq_rank, Cardinal.lift_continuum, ← Cardinal.lift_continuum.{u, v}] at hlift
  exact Cardinal.lift_le.mp hlift

/-- Every Hamel basis of an infinite-dimensional Banach space over `𝕜` (`ℝ` or `ℂ`) has the same
cardinality as the space itself (Halbeisen–Hungerbühler). -/
theorem card_basis_eq_card_of_complete {𝕜 : Type w} [RCLike 𝕜] {E : Type u}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (hinf : ¬ FiniteDimensional 𝕜 E) {ι : Type v} (b : Module.Basis ι 𝕜 E) :
    Cardinal.lift.{u} (Cardinal.mk ι) = Cardinal.lift.{v} (Cardinal.mk E) := by
  have hcont : Cardinal.continuum.{v} ≤ Cardinal.mk ι := continuum_le_card_basis_of_complete hinf b
  have hinfι : Infinite ι := by
    rw [← Cardinal.aleph0_le_mk_iff]
    exact Cardinal.aleph0_lt_continuum.le.trans hcont
  have hrepr : Cardinal.lift.{max v w} (Cardinal.mk E) = Cardinal.lift.{u} (Cardinal.mk (ι →₀ 𝕜)) :=
    Cardinal.lift_mk_eq'.mpr ⟨b.repr.toEquiv⟩
  have hfinsupp : Cardinal.mk (ι →₀ 𝕜) =
      max (Cardinal.lift.{w} (Cardinal.mk ι)) (Cardinal.lift.{v} (Cardinal.mk 𝕜)) :=
    Cardinal.mk_finsupp_lift_of_infinite ι 𝕜
  have h𝕜 : Cardinal.lift.{v} (Cardinal.mk 𝕜) ≤ Cardinal.lift.{w} (Cardinal.mk ι) := by
    rw [card_rclike_eq_continuum 𝕜, Cardinal.lift_continuum]
    have hlift := Cardinal.lift_le.{w}.mpr hcont
    simpa only [Cardinal.lift_continuum] using hlift
  rw [max_eq_left h𝕜] at hfinsupp
  rw [hfinsupp, Cardinal.lift_lift] at hrepr
  have hlift_w : Cardinal.lift.{w} (Cardinal.lift.{u} (Cardinal.mk ι)) =
      Cardinal.lift.{w} (Cardinal.lift.{v} (Cardinal.mk E)) := by
    rw [Cardinal.lift_lift, ← hrepr, Cardinal.lift_lift]
  exact Cardinal.lift_inj.mp hlift_w

/-- Any two infinite-dimensional Banach spaces `E` and `F` over `𝕜` (`ℝ` or `ℂ`) with the same
cardinality admit a linear bijection `E ≃ₗ[𝕜] F`. -/
noncomputable def linearEquivOfCardEqOfComplete {𝕜 : Type*} [RCLike 𝕜]
    {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (hE : ¬ FiniteDimensional 𝕜 E) (hF : ¬ FiniteDimensional 𝕜 F)
    (hcard : Cardinal.lift.{v} (Cardinal.mk E) = Cardinal.lift.{u} (Cardinal.mk F)) :
    E ≃ₗ[𝕜] F := by
  let bE := Module.Basis.ofVectorSpace 𝕜 E
  let bF := Module.Basis.ofVectorSpace 𝕜 F
  have hE_card : Cardinal.mk (Module.Basis.ofVectorSpaceIndex 𝕜 E) = Cardinal.mk E := by
    simpa only [Cardinal.lift_id] using card_basis_eq_card_of_complete hE bE
  have hF_card : Cardinal.mk (Module.Basis.ofVectorSpaceIndex 𝕜 F) = Cardinal.mk F := by
    simpa only [Cardinal.lift_id] using card_basis_eq_card_of_complete hF bF
  have hidx_card : Cardinal.lift.{v} (Cardinal.mk (Module.Basis.ofVectorSpaceIndex 𝕜 E)) =
      Cardinal.lift.{u} (Cardinal.mk (Module.Basis.ofVectorSpaceIndex 𝕜 F)) := by
    rw [hE_card, hF_card, hcard]
  exact bE.equiv bF (Classical.choice (Cardinal.lift_mk_eq'.mp hidx_card))

end NormedSpace

namespace lp

private noncomputable def inftyIndicator {𝕜 : Type*} [RCLike 𝕜] (S : Set ℕ) :
    lp (fun _ : ℕ ↦ 𝕜) ⊤ :=
  ⟨fun n ↦ @ite _ (n ∈ S) (Classical.propDecidable _) (1 : 𝕜) 0,
    memℓp_infty_iff.mpr ⟨1, by
      rintro _ ⟨n, rfl⟩
      by_cases hn : n ∈ S <;> simp [hn]⟩⟩

private theorem inftyIndicator_apply {𝕜 : Type*} [RCLike 𝕜] (S : Set ℕ) (n : ℕ) :
    inftyIndicator (𝕜 := 𝕜) S n = @ite _ (n ∈ S) (Classical.propDecidable _) (1 : 𝕜) 0 :=
  rfl

private theorem inftyIndicator_dist_eq_one {𝕜 : Type*} [RCLike 𝕜] {S T : Set ℕ} (hST : S ≠ T) :
    dist (inftyIndicator (𝕜 := 𝕜) S) (inftyIndicator (𝕜 := 𝕜) T) = 1 := by
  classical
  apply le_antisymm
  · rw [dist_eq_norm, lp.norm_eq_ciSup]
    refine ciSup_le fun n ↦ ?_
    simp only [lp.coeFn_sub, Pi.sub_apply, inftyIndicator_apply]
    by_cases hS : n ∈ S <;> by_cases hT : n ∈ T <;> simp [hS, hT]
  · have hex : ∃ n : ℕ, (n ∈ S ↔ n ∉ T) := by
      by_contra hall
      push Not at hall
      refine hST (Set.ext fun n ↦ ?_)
      have := hall n
      by_cases hS : n ∈ S <;> by_cases hT : n ∈ T <;> simp_all
    obtain ⟨n, hn⟩ := hex
    rw [dist_eq_norm]
    have hle := lp.norm_apply_le_norm (p := (⊤ : ℝ≥0∞)) ENNReal.top_ne_zero
      (inftyIndicator (𝕜 := 𝕜) S - inftyIndicator (𝕜 := 𝕜) T) n
    have hval : ‖(inftyIndicator (𝕜 := 𝕜) S - inftyIndicator (𝕜 := 𝕜) T) n‖ = 1 := by
      simp only [lp.coeFn_sub, Pi.sub_apply, inftyIndicator_apply]
      by_cases hS : n ∈ S
      · have hT : n ∉ T := hn.mp hS
        simp [hS, hT]
      · have hT : n ∈ T := by by_contra hnt; exact hS (hn.mpr hnt)
        simp [hS, hT]
    rwa [hval] at hle

/-- The bounded sequence space `ℓ^∞(ℕ, 𝕜)` over `𝕜` (`ℝ` or `ℂ`) is not separable. -/
theorem not_separableSpace_top (𝕜 : Type u) [RCLike 𝕜] :
    ¬ TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ 𝕜) ⊤) := by
  intro hsep
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (lp (fun _ : ℕ ↦ 𝕜) ⊤)
  have hcountD : Countable D := hD_count.to_subtype
  have hex : ∀ S : Set ℕ, ∃ d : D,
      dist (inftyIndicator (𝕜 := 𝕜) S) (d : lp (fun _ : ℕ ↦ 𝕜) ⊤) < 1 / 2 := by
    intro S
    obtain ⟨d, hdist, hdD⟩ := Metric.dense_iff.mp hD_dense (inftyIndicator (𝕜 := 𝕜) S) (1 / 2)
      (by norm_num)
    exact ⟨⟨d, hdD⟩, by simpa only [Metric.mem_ball, dist_comm] using hdist⟩
  let φ : Set ℕ → D := fun S ↦ Classical.choose (hex S)
  have hinj : Function.Injective φ := by
    intro S T hST
    by_contra hne
    have h1 := inftyIndicator_dist_eq_one (𝕜 := 𝕜) hne
    have hS := Classical.choose_spec (hex S)
    have hT := Classical.choose_spec (hex T)
    rw [show (φ S : lp (fun _ : ℕ ↦ 𝕜) ⊤) = (φ T : lp (fun _ : ℕ ↦ 𝕜) ⊤) from
      congr_arg Subtype.val hST] at hS
    have htri := dist_triangle (inftyIndicator (𝕜 := 𝕜) S)
      (φ T : lp (fun _ : ℕ ↦ 𝕜) ⊤) (inftyIndicator (𝕜 := 𝕜) T)
    rw [dist_comm (φ T : lp (fun _ : ℕ ↦ 𝕜) ⊤)] at htri
    linarith
  have hle1 : Cardinal.lift.{u, 0} (Cardinal.mk (Set ℕ)) ≤ Cardinal.mk D := by
    simpa only [Cardinal.lift_uzero] using Cardinal.lift_mk_le'.mpr ⟨⟨φ, hinj⟩⟩
  have hle2 : Cardinal.lift.{u, 0} (Cardinal.mk (Set ℕ)) ≤
      Cardinal.lift.{u, 0} Cardinal.aleph0.{0} :=
    hle1.trans (Cardinal.mk_le_aleph0.trans_eq Cardinal.lift_aleph0.symm)
  have hle3 : Cardinal.mk (Set ℕ) ≤ Cardinal.aleph0.{0} := Cardinal.lift_le.mp hle2
  exact not_le_of_gt (Cardinal.cantor Cardinal.aleph0)
    (by simpa only [Cardinal.mk_set, @Cardinal.mk_denumerable ℕ _] using hle3)

/-- The bounded sequence space `ℓ^∞(ℕ, 𝕜)` over `𝕜` (`ℝ` or `ℂ`) has the cardinality of the
continuum `𝔠`. -/
theorem card_top_eq_continuum (𝕜 : Type u) [RCLike 𝕜] :
    Cardinal.mk (lp (fun _ : ℕ ↦ 𝕜) ⊤) = Cardinal.continuum.{u} := by
  apply le_antisymm
  · have hinj : Function.Injective (Subtype.val : lp (fun _ : ℕ ↦ 𝕜) ⊤ → (ℕ → 𝕜)) :=
      Subtype.val_injective
    have hle : Cardinal.mk (lp (fun _ : ℕ ↦ 𝕜) ⊤) ≤ Cardinal.mk (ℕ → 𝕜) :=
      Cardinal.mk_le_of_injective hinj
    simpa only [Cardinal.mk_pi, Cardinal.prod_const, @Cardinal.mk_denumerable ℕ _,
      Cardinal.lift_uzero, Cardinal.lift_aleph0, card_rclike_eq_continuum 𝕜,
      Cardinal.continuum_power_aleph0] using hle
  · have hinj : Function.Injective (inftyIndicator (𝕜 := 𝕜)) := by
      intro S T hST
      by_contra hne
      have h1 := inftyIndicator_dist_eq_one (𝕜 := 𝕜) hne
      rw [hST, dist_self] at h1
      exact zero_ne_one h1
    have hle := Cardinal.lift_mk_le'.mpr ⟨⟨inftyIndicator (𝕜 := 𝕜), hinj⟩⟩
    rw [Cardinal.mk_set, @Cardinal.mk_denumerable ℕ _, Cardinal.two_power_aleph0,
      Cardinal.lift_continuum, Cardinal.lift_uzero] at hle
    exact hle

/-- The bounded sequence space `ℓ^∞(ℕ, 𝕜)` over `𝕜` (`ℝ` or `ℂ`) is infinite-dimensional. -/
theorem not_finiteDimensional_top (𝕜 : Type*) [RCLike 𝕜] :
    ¬ FiniteDimensional 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ⊤) := by
  intro hfin
  let _ := FiniteDimensional.proper 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ⊤)
  exact not_separableSpace_top 𝕜 inferInstance

end lp
