module

public import PaperLib.Topology.Hyperspace.ChabautyOrbit.Zariski
public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Topology.Algebra.Group.Perm

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Topology.Algebra.Group.Connected

/-!
# Chabauty Orbit Examples on `Circle` and `Equiv.Perm (Fin 3)`

This module provides concrete examples and counterexamples for the Chabauty orbit space,
cotoral partial order, Zariski topology, and dominated block decompositions developed in
`PaperLib.Topology.Hyperspace.ChabautyOrbit.Zariski`:

- On the compact connected abelian circle group `Circle`: finite cyclic subgroups
  `circleOrderNChabauty n`, convergence `circleOrderNChabauty (n + 1) → ⊤`, exact identification of
  `finiteWeylLocus Circle = {mk ⊤}`, separation of $h$-closedness, cotoral downward-closure,
  Zariski closedness, and Zariski clopenness, and the $1$-block dominated partition
  `admitsBlockPartition_circle`.
- On the finite nonabelian symmetric group `Equiv.Perm (Fin 3)`: non-injectivity of the orbit
  projection `mk` via conjugate transposition subgroups, coincidence of `IsCotoralClass` with
  equality, discreteness of `zariskiTopology`, and a finite dominated block partition.

## Main declarations

- `TopologicalGroup.ChabautyOrbitSpace.circleOrderNChabauty`,
  `TopologicalGroup.ChabautyOrbitSpace.tendsto_mk_circleOrderNChabauty_top`,
  `TopologicalGroup.ChabautyOrbitSpace.finiteWeylLocus_circle`,
  `TopologicalGroup.ChabautyOrbitSpace.not_isZariskiClosed_singleton_mk_top_circle`,
  `TopologicalGroup.ChabautyOrbitSpace.not_isClosed_range_circleOrderNChabauty`,
  `TopologicalGroup.ChabautyOrbitSpace.not_isZariskiClopen_singleton_mk_bot_circle`,
  `TopologicalGroup.ChabautyOrbitSpace.admitsBlockPartition_circle`.
- `TopologicalGroup.ChabautyOrbitSpace.not_injective_mk_perm_fin3`,
  `TopologicalGroup.ChabautyOrbitSpace.isCotoralClass_perm_fin3_iff`,
  `TopologicalGroup.ChabautyOrbitSpace.zariskiTopology_perm_fin3_eq_bot`,
  `TopologicalGroup.ChabautyOrbitSpace.admitsBlockPartition_perm_fin3`.
-/

public section

open Filter Function Set Topology

namespace TopologicalGroup.ChabautyOrbitSpace

section CircleExamples

private lemma nontrivial_circle : Nontrivial Circle :=
  ⟨⟨Circle.exp Real.pi, 1, Circle.exp_pi_ne_one⟩⟩

/-- The closed subgroup of $n$-th roots of unity $\{z \in \mathrm{Circle} \mid z^n = 1\}$ in
`ChabautySubgroups Circle`. -/
@[expose] noncomputable def circleOrderNChabauty (n : ℕ) : ChabautySubgroups Circle :=
  ⟨{ toSubgroup := (powMonoidHom n : Circle →* Circle).ker
     isClosed' := isClosed_singleton.preimage (continuous_pow n) }⟩

/-- Definitional unfolding of `circleOrderNChabauty`. -/
theorem circleOrderNChabauty_def (n : ℕ) :
    (circleOrderNChabauty n).toSubgroup = (powMonoidHom n : Circle →* Circle).ker := rfl

@[simp, grind =] theorem mem_circleOrderNChabauty_iff {n : ℕ} {z : Circle} :
    z ∈ circleOrderNChabauty n ↔ z ^ n = 1 := Iff.rfl

@[simp] theorem circleOrderNChabauty_one : circleOrderNChabauty 1 = ⊥ := by
  apply ChabautySubgroups.toSubgroup_injective
  ext z
  simp [circleOrderNChabauty_def]

@[simp] theorem circleOrderNChabauty_zero : circleOrderNChabauty 0 = ⊤ := by
  apply ChabautySubgroups.toSubgroup_injective
  ext z
  simp [circleOrderNChabauty_def]

/-- For every nonzero `n : ℕ`, `(circleOrderNChabauty n).toSubgroup` is finite. -/
theorem finite_circleOrderNChabauty {n : ℕ} (hn : n ≠ 0) :
    Finite (circleOrderNChabauty n).toSubgroup := by
  let f : (circleOrderNChabauty n).toSubgroup → ℂ := fun z ↦ (z.1 : ℂ)
  have hinj : Injective f := fun _ _ h ↦ Subtype.ext (Circle.coe_injective h)
  have hp : (Polynomial.X ^ n - Polynomial.C (1 : ℂ)) ≠ 0 :=
    Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hn) 1
  have hsub : Set.range f ⊆
      ((Polynomial.X ^ n - Polynomial.C (1 : ℂ)).roots.toFinset : Set ℂ) := by
    rintro _ ⟨z, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]
    have hz : (z.1 : Circle) ^ n = 1 := z.2
    have hzc : ((z.1 : Circle) : ℂ) ^ n = 1 := by
      simpa [Circle.coe_pow] using congrArg (fun w : Circle ↦ (w : ℂ)) hz
    simpa [f, sub_eq_zero] using hzc
  have _ : Finite (Set.range f) := ((Finset.finite_toSet _).subset hsub).to_subtype
  exact Finite.of_injective (Set.rangeFactorization f) fun _ _ h ↦
    hinj (congrArg (Subtype.val : Set.range f → ℂ) h)

/-- For every nonzero `n : ℕ`, `circleOrderNChabauty n ≠ ⊤`. -/
theorem circleOrderNChabauty_ne_top {n : ℕ} (hn : n ≠ 0) :
    circleOrderNChabauty n ≠ ⊤ := by
  intro hEq
  have _ : Finite (circleOrderNChabauty n).toSubgroup := finite_circleOrderNChabauty hn
  have _ : Finite Circle :=
    Finite.of_injective
      (fun z : Circle ↦ (⟨z, by rw [ChabautySubgroups.mem_toSubgroup, hEq]; trivial⟩ :
        (circleOrderNChabauty n).toSubgroup))
      fun _ _ h ↦ congrArg Subtype.val h
  have hinj : Injective (fun k : ℕ ↦ Circle.exp (1 / ((k : ℝ) + 1))) := fun a b h ↦ by
    have ha_pos : (0 : ℝ) < 1 / ((a : ℝ) + 1) := by positivity
    have hb_pos : (0 : ℝ) < 1 / ((b : ℝ) + 1) := by positivity
    have ha_le1 : 1 / ((a : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hb_le1 : 1 / ((b : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have ha_lo : -Real.pi < 1 / ((a : ℝ) + 1) := (neg_lt_zero.mpr Real.pi_pos).trans ha_pos
    have hb_lo : -Real.pi < 1 / ((b : ℝ) + 1) := (neg_lt_zero.mpr Real.pi_pos).trans hb_pos
    have ha_hi : 1 / ((a : ℝ) + 1) ≤ Real.pi := ha_le1.trans (by linarith [Real.two_le_pi])
    have hb_hi : 1 / ((b : ℝ) + 1) ≤ Real.pi := hb_le1.trans (by linarith [Real.two_le_pi])
    have harg := congrArg (fun z : Circle ↦ Complex.arg (z : ℂ)) h
    rw [Circle.arg_exp ha_lo ha_hi, Circle.arg_exp hb_lo hb_hi, one_div, one_div, inv_inj] at harg
    have hnat : (a : ℝ) = b := by linarith
    exact_mod_cast hnat
  have _ : Infinite Circle := Infinite.of_injective _ hinj
  exact not_finite Circle

theorem nontrivial_chabautyOrbitSpace_circle : Nontrivial (ChabautyOrbitSpace Circle) := by
  have _ := nontrivial_circle
  infer_instance

theorem compactSpace_chabautyOrbitSpace_circle : CompactSpace (ChabautyOrbitSpace Circle) :=
  inferInstance

theorem t2Space_chabautyOrbitSpace_circle : T2Space (ChabautyOrbitSpace Circle) :=
  inferInstance

theorem secondCountableTopology_chabautyOrbitSpace_circle :
    SecondCountableTopology (ChabautyOrbitSpace Circle) :=
  inferInstance

theorem metrizableSpace_chabautyOrbitSpace_circle :
    TopologicalSpace.MetrizableSpace (ChabautyOrbitSpace Circle) :=
  inferInstance

theorem polishSpace_chabautyOrbitSpace_circle :
    PolishSpace (ChabautyOrbitSpace Circle) :=
  inferInstance

/-- Homeomorphism `ChabautyOrbitSpace Circle ≃ₜ ChabautySubgroups Circle`. -/
@[expose] noncomputable def homeomorphChabautySubgroupsCircle :
    ChabautyOrbitSpace Circle ≃ₜ ChabautySubgroups Circle :=
  homeomorphChabautySubgroupsOfIsMulCommutative

private lemma homeomorphChabautySubgroupsCircle_mk (K : ChabautySubgroups Circle) :
    homeomorphChabautySubgroupsCircle (mk K) = K := rfl

/-- Every closed subgroup of `Circle` is cotoral in `⊤`. -/
theorem isCotoral_top_circle (K : ChabautySubgroups Circle) :
    K.IsCotoral ⊤ := by
  rw [ChabautySubgroups.isCotoral_def, ChabautySubgroups.toSubgroup_top]
  have hnorm : (K.toSubgroup.subgroupOf (⊤ : Subgroup Circle)).Normal := inferInstance
  have _ : CompactSpace (⊤ : Subgroup Circle) :=
    isCompact_iff_compactSpace.mp (by
      change IsCompact ((⊤ : ChabautySubgroups Circle).toSubgroup : Set Circle)
      exact (⊤ : ChabautySubgroups Circle).isClosed.isCompact)
  have hq : Function.Surjective (fun z : Circle ↦
        (QuotientGroup.mk ⟨z, trivial⟩ :
          (⊤ : Subgroup Circle) ⧸ K.toSubgroup.subgroupOf ⊤)) := fun q ↦ by
    induction q using QuotientGroup.induction_on with | H z => exact ⟨z.1, rfl⟩
  have hcont : Continuous (fun z : Circle ↦
      (QuotientGroup.mk ⟨z, trivial⟩ :
        (⊤ : Subgroup Circle) ⧸ K.toSubgroup.subgroupOf ⊤)) :=
    QuotientGroup.continuous_mk.comp (continuous_id.subtype_mk _)
  exact ⟨le_top, hnorm, K.isClosed.preimage continuous_subtype_val,
    Quotient.compactSpace, connectedSpace_iff_univ.mpr (hq.range_eq ▸ isConnected_range hcont),
    inferInstance⟩

/-- `⊥` is cotoral in `⊤` in `ChabautySubgroups Circle`. -/
theorem isCotoral_bot_top_circle : (⊥ : ChabautySubgroups Circle).IsCotoral ⊤ :=
  isCotoral_top_circle ⊥

theorem isCotoral_circleOrderTwo_top : (circleOrderNChabauty 2).IsCotoral ⊤ :=
  isCotoral_top_circle (circleOrderNChabauty 2)

/-- `⊥` is not cotoral in `circleOrderNChabauty 2` (despite the finite quotient being normal,
compact, and commutative). -/
theorem not_isCotoral_bot_circleOrderTwo :
    ¬ (⊥ : ChabautySubgroups Circle).IsCotoral (circleOrderNChabauty 2) := by
  intro hcot
  have _ : Finite (circleOrderNChabauty 2).toSubgroup := finite_circleOrderNChabauty (by decide)
  have hEq : (⊥ : ChabautySubgroups Circle).toSubgroup = (circleOrderNChabauty 2).toSubgroup :=
    Subgroup.isCotoral_iff_eq_of_finite.mp hcot
  have hmem : (-1 : Circle) ∈ (circleOrderNChabauty 2).toSubgroup := by
    change (-1 : Circle) ^ 2 = 1
    exact Circle.ext (by simp)
  rw [← hEq, ChabautySubgroups.toSubgroup_bot] at hmem
  have h1 : (-1 : Circle) = 1 := Subgroup.mem_bot.mp hmem
  have hc := congrArg (fun z : Circle ↦ (z : ℂ)) h1
  simp only [Circle.coe_neg, Circle.coe_one] at hc
  norm_num at hc

theorem isCotoralClass_mk_bot_mk_top_circle :
    IsCotoralClass (mk (⊥ : ChabautySubgroups Circle)) (mk ⊤) :=
  IsCotoralClass.of_isCotoral isCotoral_bot_top_circle

theorem not_isCotoralClass_mk_top_mk_bot_circle :
    ¬ IsCotoralClass (mk (⊤ : ChabautySubgroups Circle)) (mk ⊥) := fun h ↦ by
  have _ := nontrivial_circle
  have hbot : mk (⊥ : ChabautySubgroups Circle) = mk ⊤ :=
    IsCotoralClass.antisymm isCotoralClass_mk_bot_mk_top_circle h
  exact Subgroup.not_isConjugate_bot_top (mk_eq_mk_iff.mp hbot)

/-- The finite cyclic subgroups `circleOrderNChabauty (n + 1)` converge to `⊤` in
`ChabautyOrbitSpace Circle`. -/
theorem tendsto_mk_circleOrderNChabauty_top :
    Tendsto (fun n : ℕ ↦ mk (circleOrderNChabauty (n + 1))) Filter.atTop (𝓝 (mk ⊤)) := by
  refine continuous_mk.continuousAt.tendsto.comp ?_
  rw [ChabautySubgroups.isInducing_toChabautyCloseds.tendsto_nhds_iff,
    TopologicalSpace.ChabautyCloseds.tendsto_nhds_iff]
  refine ⟨fun K _ hK ↦ ?_, fun U hU ⟨z, _, hzU⟩ ↦ ?_⟩
  · have hK_empty : K = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hzK ↦
      Set.disjoint_left.mp hK (mem_univ z) hzK
    subst hK_empty
    exact Filter.Eventually.of_forall fun _ ↦ disjoint_empty _
  · obtain ⟨θ, rfl⟩ : ∃ θ : ℝ, Circle.exp θ = z := Circle.exp_surjective z
    have hpre_open : IsOpen (Circle.exp ⁻¹' U) := hU.preimage Circle.exp.continuous
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hpre_open θ hzU
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.pi / δ)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    let k : ℤ := Int.floor (θ * ((n + 1 : ℕ) : ℝ) / (2 * Real.pi))
    let α : ℝ := 2 * Real.pi * (k : ℝ) / ((n + 1 : ℕ) : ℝ)
    have hk_le : (k : ℝ) ≤ θ * ((n + 1 : ℕ) : ℝ) / (2 * Real.pi) := Int.floor_le _
    have hk_lt : θ * ((n + 1 : ℕ) : ℝ) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hstep_lt : 2 * Real.pi / ((n + 1 : ℕ) : ℝ) < δ := by
      have hN_lt : 2 * Real.pi / δ < ((n + 1 : ℕ) : ℝ) := by
        have hn_real : (N : ℝ) ≤ n := by exact_mod_cast hn
        push_cast
        linarith
      exact (div_lt_iff₀ hn_pos).mpr (by
        have := (div_lt_iff₀ hδ_pos).mp hN_lt
        linarith)
    have hdist : dist α θ < δ := by
      rw [Real.dist_eq, abs_lt]
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      have hα_le : α ≤ θ := by
        dsimp [α]
        rw [div_le_iff₀ hn_pos]
        have := mul_le_mul_of_nonneg_right hk_le h2pi_pos.le
        rw [div_mul_cancel₀ _ h2pi_pos.ne'] at this
        linarith
      have hθ_lt : θ < α + 2 * Real.pi / ((n + 1 : ℕ) : ℝ) := by
        dsimp [α]
        have := mul_lt_mul_of_pos_right hk_lt h2pi_pos
        rw [div_mul_cancel₀ _ h2pi_pos.ne'] at this
        have hdiv := (div_lt_div_iff_of_pos_right hn_pos).mpr this
        rw [mul_div_cancel_right₀ _ hn_pos.ne'] at hdiv
        linarith [show ((k : ℝ) + 1) * (2 * Real.pi) / ((n + 1 : ℕ) : ℝ) =
          2 * Real.pi * (k : ℝ) / ((n + 1 : ℕ) : ℝ) + 2 * Real.pi / ((n + 1 : ℕ) : ℝ) by ring]
      constructor <;> linarith
    refine ⟨Circle.exp α, ?_, hδ_sub hdist⟩
    change (Circle.exp α) ^ (n + 1) = 1
    rw [← Circle.exp_natCast_mul]
    have hmul : ((n + 1 : ℕ) : ℝ) * α = (k : ℤ) * (2 * Real.pi) := by
      dsimp [α]
      field_simp [hn_pos.ne']
    rw [hmul, Circle.exp_int_mul_two_pi]

/-- The finite-Weyl locus of `Circle` is the singleton `{mk ⊤}`. -/
theorem finiteWeylLocus_circle :
    finiteWeylLocus Circle = {mk (⊤ : ChabautySubgroups Circle)} := by
  ext x
  rw [mem_finiteWeylLocus_iff, mem_singleton_iff]
  induction x using ChabautyOrbitSpace.ind with | h K =>
  rw [hasFiniteWeylGroup_mk_iff]
  refine ⟨fun hfin ↦ ?_, fun hEq ↦ ?_⟩
  · let f : Circle → K.toSubgroup.normalizerQuotient := fun z ↦
      QuotientGroup.mk ⟨z, Subgroup.mem_normalizer_iff.mpr fun g ↦ by simp⟩
    have hf_inj : Injective (Quotient.lift f fun a b hab ↦ by
        rw [QuotientGroup.eq]
        change (a⁻¹ * b) ∈ K.toSubgroup
        exact QuotientGroup.leftRel_apply.mp hab) := by
      intro q₁ q₂ hq
      induction q₁ using QuotientGroup.induction_on with | H z₁ =>
      induction q₂ using QuotientGroup.induction_on with | H z₂ =>
      change f z₁ = f z₂ at hq
      dsimp only [f] at hq
      exact Quotient.sound
        (QuotientGroup.leftRel_apply.mpr (Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hq)))
    have _ : Finite (Circle ⧸ K.toSubgroup) := Finite.of_injective _ hf_inj
    have _ : T1Space (Circle ⧸ K.toSubgroup) := QuotientGroup.t1Space_iff.mpr K.isClosed
    have _ : DiscreteTopology (Circle ⧸ K.toSubgroup) := Finite.instDiscreteTopology
    have _ : PreconnectedSpace (Circle ⧸ K.toSubgroup) :=
      ⟨(QuotientGroup.mk_surjective (s := K.toSubgroup)).range_eq ▸
        isPreconnected_range (QuotientGroup.continuous_mk (N := K.toSubgroup))⟩
    have hsub : Subsingleton (Circle ⧸ K.toSubgroup) := ⟨fun a b ↦ by
      rcases isClopen_iff.mp ⟨isClosed_discrete ({a} : Set (Circle ⧸ K.toSubgroup)),
          isOpen_discrete ({a} : Set (Circle ⧸ K.toSubgroup))⟩ with h0 | h1
      · exact False.elim ((h0 ▸ mem_singleton a : a ∈ (∅ : Set (Circle ⧸ K.toSubgroup))))
      · exact ((h1 ▸ mem_univ b : b ∈ ({a} : Set (Circle ⧸ K.toSubgroup))) : b = a).symm⟩
    have hK_top : K = ⊤ := ChabautySubgroups.toSubgroup_injective (eq_top_iff.mpr fun z _ ↦ by
      have hz1 : (QuotientGroup.mk z : Circle ⧸ K.toSubgroup) = 1 := Subsingleton.elim _ _
      rwa [QuotientGroup.eq_one_iff] at hz1)
    rw [hK_top]
  · have hK_top : K = ⊤ :=
      (homeomorphChabautySubgroupsCircle_mk K).symm.trans
        ((congrArg homeomorphChabautySubgroupsCircle hEq).trans
          (homeomorphChabautySubgroupsCircle_mk ⊤))
    rw [hK_top, ChabautySubgroups.toSubgroup_top]
    infer_instance

/-- `{mk ⊤}` is $h$-closed in `ChabautyOrbitSpace Circle`, yet not Zariski-closed. -/
theorem not_isZariskiClosed_singleton_mk_top_circle :
    ¬ IsZariskiClosed ({mk (⊤ : ChabautySubgroups Circle)} : Set (ChabautyOrbitSpace Circle)) := by
  intro hZ
  have _ := nontrivial_circle
  have hmem := hZ.2 (mk ⊥) (mk ⊤) isCotoralClass_mk_bot_mk_top_circle rfl
  rw [mem_singleton_iff] at hmem
  exact Subgroup.not_isConjugate_bot_top (mk_eq_mk_iff.mp hmem)

/-- The range of finite cyclic subgroups `circleOrderNChabauty (n + 1)` in
`ChabautyOrbitSpace Circle` is cotoral-downward closed. -/
theorem cotoralClosure_range_circleOrderNChabauty :
    cotoralClosure (Set.range fun n : ℕ ↦ mk (circleOrderNChabauty (n + 1))) =
      Set.range fun n : ℕ ↦ mk (circleOrderNChabauty (n + 1)) := by
  refine cotoralClosure_eq_self_iff.mpr ?_
  rintro x y hxy ⟨n, rfl⟩
  induction x using ChabautyOrbitSpace.ind with | h K =>
  obtain ⟨g, hg⟩ := isCotoralClass_mk_iff.mp hxy
  have _ : Finite (circleOrderNChabauty (n + 1)).toSubgroup :=
    finite_circleOrderNChabauty (Nat.succ_ne_zero n)
  have hEq : (g • K).toSubgroup = (circleOrderNChabauty (n + 1)).toSubgroup :=
    Subgroup.isCotoral_iff_eq_of_finite.mp hg
  have hmk : mk K = mk (circleOrderNChabauty (n + 1)) := by
    rw [← mk_smul g K]
    exact congr_arg mk (ChabautySubgroups.toSubgroup_injective hEq)
  exact ⟨n, hmk.symm⟩

/-- The range of finite cyclic subgroups `circleOrderNChabauty (n + 1)` in
`ChabautyOrbitSpace Circle` is not $h$-closed (hence not Zariski-closed). -/
theorem not_isClosed_range_circleOrderNChabauty :
    ¬ IsClosed (Set.range fun n : ℕ ↦ mk (circleOrderNChabauty (n + 1))) := by
  intro hcl
  have hlim : mk (⊤ : ChabautySubgroups Circle) ∈
      Set.range fun n : ℕ ↦ mk (circleOrderNChabauty (n + 1)) :=
    hcl.mem_of_tendsto tendsto_mk_circleOrderNChabauty_top
      (Filter.Eventually.of_forall fun n ↦ ⟨n, rfl⟩)
  obtain ⟨n, hn⟩ := hlim
  have hEq : circleOrderNChabauty (n + 1) = ⊤ :=
    (homeomorphChabautySubgroupsCircle_mk _).symm.trans
      ((congrArg homeomorphChabautySubgroupsCircle hn).trans
        (homeomorphChabautySubgroupsCircle_mk ⊤))
  exact circleOrderNChabauty_ne_top (Nat.succ_ne_zero n) hEq

/-- `{mk ⊥}` is Zariski-closed in `ChabautyOrbitSpace Circle`. -/
theorem isZariskiClosed_singleton_mk_bot_circle :
    IsZariskiClosed ({mk (⊥ : ChabautySubgroups Circle)} : Set (ChabautyOrbitSpace Circle)) := by
  refine ⟨isClosed_singleton, fun x y hxy hy ↦ ?_⟩
  rw [mem_singleton_iff] at hy ⊢
  subst hy
  induction x using ChabautyOrbitSpace.ind with | h K =>
  obtain ⟨g, hg⟩ := isCotoralClass_mk_iff.mp hxy
  have hK_bot : g • K = ⊥ :=
    ChabautySubgroups.toSubgroup_injective (le_antisymm hg.le bot_le)
  rw [← mk_smul g K, hK_bot]

/-- `{mk ⊥}` is not Zariski-clopen in `ChabautyOrbitSpace Circle`. -/
theorem not_isZariskiClopen_singleton_mk_bot_circle :
    ¬ IsZariskiClopen ({mk (⊥ : ChabautySubgroups Circle)} : Set (ChabautyOrbitSpace Circle)) := by
  intro hcl
  have _ := nontrivial_circle
  have hmem := (isZariskiClopen_iff.mp hcl).2 _ _ isCotoralClass_mk_bot_mk_top_circle |>.mp rfl
  rw [mem_singleton_iff] at hmem
  exact Subgroup.not_isConjugate_bot_top (mk_eq_mk_iff.mp hmem.symm)

/-- The entire orbit space `ChabautyOrbitSpace Circle` is a single block dominated by `⊤`. -/
theorem isBlockDominatedBy_univ_top_circle :
    IsBlockDominatedBy (Set.univ : Set (ChabautyOrbitSpace Circle)) ⊤ := by
  refine isBlockDominatedBy_iff_nhds_inter.mpr ⟨?_, isZariskiClopen_univ, ?_, fun x _ ↦ ?_⟩
  · rw [ChabautySubgroups.toSubgroup_top]; infer_instance
  · refine ⟨Set.univ, Filter.univ_mem, ?_⟩
    rw [Set.univ_inter, finiteWeylLocus_circle]
    ext x
    simp only [mem_univ, mem_cotoralClosure_iff, mem_singleton_iff, exists_eq_left, true_iff]
    induction x using ChabautyOrbitSpace.ind with | h K =>
    exact IsCotoralClass.of_isCotoral (isCotoral_top_circle K)
  · induction x using ChabautyOrbitSpace.ind with | h K =>
    exact ⟨K, rfl, le_top⟩

/-- Explicit $1$-block partition of `ChabautyOrbitSpace Circle`. -/
theorem isBlockPartition_circle :
    IsBlockPartition (fun _ : Fin 1 ↦ (Set.univ : Set (ChabautyOrbitSpace Circle)))
      (fun _ ↦ ⊤) :=
  ⟨fun i j hij ↦ absurd (Subsingleton.elim i j) hij, by rw [iUnion_const],
    fun _ ↦ isBlockDominatedBy_univ_top_circle⟩

/-- `ChabautyOrbitSpace Circle` admits a finite dominated block partition. -/
theorem admitsBlockPartition_circle : AdmitsBlockPartition Circle :=
  ⟨1, _, _, isBlockPartition_circle⟩

end CircleExamples

section PermFin3Examples

theorem nontrivial_chabautyOrbitSpace_perm_fin3 :
    Nontrivial (ChabautyOrbitSpace (Equiv.Perm (Fin 3))) :=
  inferInstance

/-- On the nonabelian finite group `Equiv.Perm (Fin 3)`, the orbit quotient projection
`ChabautySubgroups → ChabautyOrbitSpace` is not injective. -/
theorem not_injective_mk_perm_fin3 :
    ¬ Function.Injective (mk : ChabautySubgroups (Equiv.Perm (Fin 3)) →
      ChabautyOrbitSpace (Equiv.Perm (Fin 3))) := by
  intro hinj
  let τ₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let K₁ : ChabautySubgroups (Equiv.Perm (Fin 3)) :=
    ⟨{ toSubgroup := Subgroup.zpowers τ₁, isClosed' := isClosed_discrete _ }⟩
  let K₂ : ChabautySubgroups (Equiv.Perm (Fin 3)) :=
    ⟨{ toSubgroup := Subgroup.zpowers τ₂, isClosed' := isClosed_discrete _ }⟩
  have hconj : Equiv.swap (1 : Fin 3) 2 • K₁ = K₂ := by
    have hswap : Equiv.swap (1 : Fin 3) 2 * τ₁ * (Equiv.swap (1 : Fin 3) 2)⁻¹ = τ₂ := by
      decide
    ext σ
    change (∃ k : ℤ, τ₁ ^ k = (Equiv.swap 1 2)⁻¹ * σ * Equiv.swap 1 2) ↔ ∃ k : ℤ, τ₂ ^ k = σ
    have hpow : ∀ k : ℤ,
        Equiv.swap (1 : Fin 3) 2 * τ₁ ^ k * (Equiv.swap (1 : Fin 3) 2)⁻¹ = τ₂ ^ k := fun k ↦ by
      rw [← conj_zpow]
      exact congrArg (· ^ k) hswap
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [← hpow k, hk]
      group
    · rintro ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      rw [← hpow k]
      group
  have hmk : mk K₁ = mk K₂ := by rw [← hconj, mk_smul]
  have hK_eq : K₁ = K₂ := hinj hmk
  have hτ₁_mem : τ₁ ∈ K₂ := hK_eq ▸ Subgroup.mem_zpowers τ₁
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hτ₁_mem
  have hτ₂_sq : τ₂ ^ (2 : ℤ) = 1 := by decide
  have hk_cases : τ₂ ^ k = 1 ∨ τ₂ ^ k = τ₂ := by
    have hmod : k = 2 * (k / 2) + k % 2 := by omega
    rw [hmod, zpow_add, zpow_mul, hτ₂_sq, one_zpow, one_mul]
    have hrem : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hrem with h0 | h1
    · left; simp [h0]
    · right; simp [h1]
  rw [hk] at hk_cases
  rcases hk_cases with h1 | h2
  · exact absurd h1 (by decide)
  · exact absurd h2 (by decide)

/-- On `Equiv.Perm (Fin 3)`, `IsCotoralClass` coincides with equality. -/
theorem isCotoralClass_perm_fin3_iff (x y : ChabautyOrbitSpace (Equiv.Perm (Fin 3))) :
    IsCotoralClass x y ↔ x = y :=
  isCotoralClass_iff_eq_of_finite x y

/-- On `Equiv.Perm (Fin 3)`, `zariskiTopology` is discrete. -/
theorem zariskiTopology_perm_fin3_eq_bot :
    zariskiTopology (Equiv.Perm (Fin 3)) = ⊥ :=
  zariskiTopology_eq_bot_of_finite

/-- `ChabautyOrbitSpace (Equiv.Perm (Fin 3))` admits a finite dominated block partition. -/
theorem admitsBlockPartition_perm_fin3 :
    AdmitsBlockPartition (Equiv.Perm (Fin 3)) :=
  admitsBlockPartition_of_finite

end PermFin3Examples

end TopologicalGroup.ChabautyOrbitSpace
